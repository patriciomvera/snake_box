import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x33c0ce03340cc032c0c803180c503100b302c80b102bc0ae02b00ab029c0a502880a1027c09502500930248091024008e022c08a022408801ec06d019c064018c062018405f017805d01700570154052013c048011404300f803d00f003b00b802c00ac024006c01a00640180058014 else 0x590162058415f0578157054414c0514144050c142050414004fc13e04f413b04e813904e013704d813504d013304c813104c012f04b812d04b012a04a412704901230488119043410b0428109042010404040ff03ac0e8039c0e603740dc036c0da03640d803580d503500d203440d0) else (if page < 3 then 0x8bc21c086c2180854211083c20d082c20507f41fb07e81f207c41f007bc1ee07b41ec07ac1ea07941e207801d907581cb07281c907201c707181c5070c1c207041c006fc1be06dc1b206c01a706941a0065819506501930648191063418c062c184060c17f05f017705cc16e05b016b else (if page < 4 then 0xb342cc0b2c2ca0b242c80b1c2c60b142b60ad02b30ac42b00ab42ab0aa82a70a902a20a842a00a7c29e0a742970a582950a5027909dc27609c427009bc26e09b026a09a4268099c2660994264098c262098425e097425909602550924247091823e08ec23a08e423808d023308c8230 else 0xec83b10ebc3ae0eb43ac0eac3aa0e7839d0e643940e243880e1c3860de43760dd43690d8c3620d843600d783400cf83360cd43340ca03250c903140c4c3060c143040c0c3020c043000bf82fd0bf02f90bc42f00bb82ed0bac2ea0ba42e50b8c2de0b702d70b542d40b482d10b3c2ce))) else (if page < 7 then (if page < 6 then 0x1258494124c48e122048311f045a11644581154454114c451114044f11384461110443110844010d843010bc42d10ac41e107041b103040b102840910203fc0fec3fa0fe43f80fdc3f60fd43f40fcc3f20fc43ef0fa83e90fa03e60f8c3cf0f303cb0f283c90f203c70f183c00ee03b5 else 0x14f053b14e853914e0537148851f147051b1464513144850f143450c142c50a1424506141450414004fb13b84ed13b04eb13a84e913a04e613884e013784db13644d613504d313484cb13244be12f44bc12ec4ba12e44b812dc4b612d44b312c84b012bc4ae12b04a8128849b1260497) else (if page < 8 then 0x18546121834608180460017fc5fe17f45fc17ec5fa17e45f817c85ef17b85eb17a85d517445c817145c317085bf16ec5b616d45b416cc5b216c45aa16a45a81660596164058a161c58516105831608581160057f15f857d15f056b15a0566158055d153454c1518541150053f14f853d else (if page < 9 then 0x1c3070b1c247081c147001bf86fa1be06f51b306c01afc6be1af46b11ab06aa1a986a41a7c69e1a586951a506891a0c68119d066e19b0668199c66519906631988661197c65e197465c1968659196065719586551950653192c64a1920645190463c18c863118c062f18b86271868618 else 0x1fac7ea1f987e21f747d81f547d41f487cf1f387cb1f247c71f147c41f0c7be1ef07bb1ecc7b21e547941e4078f1e3878d1e207871e187851e0c7821e047771dd87741d8875f1d647541d4074c1d287481d0c7421cfc73d1ce07341ccc72a1ca47281c8071f1c747151c507131c4470f)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x22a88a922a088f22348882218885220c882220487421c887121c086f21508532144850213c849211c84620d883520d082b20a882920a082720988252090823208481f206c8142048811203c80e2030807200c8011ff47fc1fec7fa1fe47f81fdc7f61fd47f31fc87f01fbc7ee1fb47ec else 0x26a89a926949a0267899d267099b2668998265c9962654993263898a260c98125f097325bc96e25b496c25ac96a25689552548950253c94e253494224f492f24b892d24b092b24a891d246891624488fa23c48f023bc8ee23a88e4236c8d923588d523488cf23388cd232c8bb22d88ab) else (if page < 13 then 0x2988a61297ca5e2970a5b2968a592944a4c2918a4528fca3d28f0a3928d8a3428cca3228c4a3028bca2e28b0a2b28a8a2928a0a272884a1c2858a152840a0f2838a0d2830a0a2824a0728189fa27b49ec27909e327889e127749dc276c9d8275c9d427409c827089b926e09b626c09ad else (if page < 14 then 0x33d4cf433c0cef33a4ce43384cde3364cab328cb222c84b202c70b1b2c4cb0e2c24b032bf4af12b30ac32aeca8f2a38a8d2a30a8b2a28a892a1ca862a14a842a0ca822a00a7f29f8a7d29f0a7b29e4a7829dca7629d0a7329c8a7129c0a6f29b8a6d29b0a6b29a4a68299ca662990a63 else 0x4121044410d04240f901940610174048ff63fd4ff43fc0fef3fa4fd03f3cfce3f24fc33ef8fa33e78f9d3e58f903dc0f6f3db8f6a3d84f5b3d58f513be4ef83bccef23bb0ee73b68dcd3730dcb3718dc036ecdb636c4dab3684d653590d63357cd5e355cd523534d473508d38344ccf6))) else (if page < 18 then (if page < 16 then 0x4919244490d23b48e92264891219484d211480d20147d91f047b91e247851df47611d347451c747151b946dd1a9469d19b466518d462d17f45f517045b91634585158454914f452513444b5124445d10a43f90f2439d0e243350c342e90b442c10ab42a10a64285058415d0564129049 else (if page < 17 then 0x507d41e507541c506d41a504d410503d40e503540c502d40a4ffd3fd4ff13fb4fe93f94fbd3eb4fa53e74f993e54f913e34f893e14da93644d593484ce932e4c893204c6130a4bf12eb4b6d2da4b2d2c94b212b94add2b64a9d2a54a9129b4a6528b4a2527a49e126949a1258495d255 else 0x52614975255494524d492524148d523148b52294895211483520948051fd47e51e547851dd47651cd47151b946d5199465518d4625165456514d4525145450513d44d51214455111443510944050fd43e50f543c50e943950d143350c943150c142e50b542c50a9428508d4225085420)) else (if page < 19 then 0x560157d55e957955d957155bd5675585558554154d552954054fd53e54e953754d953254c152f54b152b5475518545d5165451512543550c5425507541950353e94f953d94f353b94e553754da53614d053194c552f14bb52e94b952e14b652d54b452cd4b252994a552914a35269499 else (if page < 20 then 0x5b1d6c25af56bb5ae96b55ac16ae5a8169d5a7169a5a416815a0167e59f167a59d966b59996615975653594964f5911643590563b58e5634588d620586d614583560c582560258055f557c55ed57655d557495d157055c056f15b556cd5ad56a55a756915a35661596565558b5629587 else 0x5e657935e417875df977d5ddd7665d8d7615d557535d4574a5d197455d117415d0173f5cf173a5cd57345cc172f5cb172b5c997245c7d71e5c617175c597155c217035c097015c016ff5be16f55bd16f15bad6e75b8d6e25b816df5b796dd5b696d85b5d6d35b496d15b3d6cb5b296c9))))) else (if page < 32 then (if page < 26 then (if page < 23 then (if page < 22 then 0x62498916221884620d87b61e587361b986d61ad8586131848611d8466111843610984060e583460cd82f60b182a60a58276095824606980e60158025fe97f95fdd7f65fd57f45fb17ea5fa17e55f917db5f5d7d65f297c65f157c45f017bf5ef97bd5ed57b35ec97af5eb97a75e7d79a else 0x671d9a36685998665998c660d97b65e196f65b19696599965658995c6565954652d94a65219466515944650d94164f992e64b5928647d91a64619166455914644190f6431907641990363f58f163c18ed63a18e663898db63618d4634d8d263418cf63398be62d58b262c18a86251893) else (if page < 24 then 0x6b8dae06b79adb6b69ad06b3dac56afdab66aa5aa36a79a996a51a8f6a39a8b6a25a876a11a8369fda7969dda7369b9a696999a5c695da4c692da4a691da45690da426905a4068fda3c68e9a3868d1a3368bda2d68b1a196851a106831a076819a0567e19f167c19ef67a59e467459cc else (if page < 25 then 0x7165c577155c4c712dc4a7121c4070cdc0e702dc087009bf06fb5beb6f95be06f7dbd56f4dbd26f3dbcc6f2dbc46ee1bb66ed1bb06eb9ba86e99b976e49b916e3db8d6e19b836de1b6d6d71b556d51b516d41b326cbdb286c91b196c61b136c49b0d6c31b066be9af96bd5af46bc5ae4 else 0x75d1d6b7581d577535d4c7529d3d74f1d3074b1d2a747dd1b7469d19745dd167455d137449d10743dd0c7415d0073e5cf373b1ce67371cd9735dcd37349cd07331cc27301cb972d5cb272c1cae72adca47289c9d7271c9a7261c8271fdc7971e1c7471c5c6e71adc677195c627179c5d))) else (if page < 29 then (if page < 27 then 0x79a1e61797de5c7961e567945e4e7929e497901e3c78d9e3178b1e2b78a9e26788de21784de127845e10782de087819e0477eddf877cddf177c1ded7785ddc776ddd4772ddca7725dc8771ddc67711dc376eddb876dddb276b9da6768dd99765dd917641d8f7631d8b7629d7e75edd78 else (if page < 28 then 0x7e01f7b7de9f787dd9f757dcdf6d7da9f627d85f5a7d51f507d2df4a7d11f3b7ce5f377cbdf2e7ca1f267c39f0d7c31f0a7be9ef97bd9ef57bc5eef7bb5eec7badee97b79edd7b31ec77b05ebd7aedeae7ab5eab7aa9ea67a95ea47a8dea17a81e947a41e847a05e8079fde7d79dde6b else 0x826a0998262097821e07f81ee07181b606a819e06581760598152050813a049812204280fa03880da02d806a012804200e803600c80260087ffdff17fc1fe97f89fe07f7dfdc7f6dfda7f65fd87f51fca7f0dfc27f01fbf7ee9fb97ed1fb07ebdfad7ea5fa77e91fa37e81f9a7e5df86)) else (if page < 30 then 0x88e623888de23588d223388be22e88aa225887e20f87de1e587761b886a619b85fe17785d217185c216f858e161858215f857215a855614f84c612e84b2121847a11d846a119845e103840a10083aa0e6837a0dc836e0d8835a0d4834a0cc832e0ba82ce0b182ba0a4828a09d827209b else (if page < 31 then 0x8bee2f88bda2f38bba2ed8b9a2e58b922e38b462d08b3a2cd8b2e2c78b1a2c58b0e2bf8afa2b38aca2b08abe2ae8ab62a48a862a08a5e28f8a2628189fa27c89ba26a89a22668996264898a25f896a2568956254894624f893624c892a248891a244890e242890624088fe23d88ee23a else 0x911a44290ee4359092420906a4199056413900a3fe8fea3f28fba3ed8f7e3de8f463cd8f323cb8f163b08ea63a58e7e39d8e7239b8e2e3898dfe37e8df63798dce36f8db63688d6234d8d323498d1e33e8cf63388cde3368cd63348cca32f8caa3268c8231c8c6e3168c523048c022fc)))) else (if page < 37 then (if page < 34 then (if page < 33 then 0x972e5ca97265c297065c096f65ae96b65ac96aa5a4968a5a0967a596963258b962658895de57695a6564955e544950e53293ee4f893de4ef93ba4ec93ae4e693924e3936e4d7935a4cf92da4b592d24a1927e49b924648e9226487921648391ca469919e466918e462918645f915a449 else 0x9c7271a9c667189c5e7169c567109c3270b9c227009bea6f89bd66f39ba26df9b2a6c19af66bc9aae6a99a9a69e9a6e6989a5a6949a0a67999b6649990263798da62f989661d987261b9852613983e60d983260698165fe97d65f497ce5f197c25ef97965e297825de976a5d7975a5cd) else (if page < 35 then 0xa3b28cea2aa85da166844a10a841a10283ea0a2825a092823a08a81fa07a81da05e80ea02e8069ff27ee9fb67e99f927e19f7e7d99f627d39f3e7ce9e4a78e9e2a7879df677c9dd67709d7675c9d6e7459d127439d0a7419d0273f9cfa73c9ce67379cca7319cc272d9cb27299c9e71e else (if page < 36 then 0xa87ea19a862a16a852a11a836a0ba82aa07a81aa05a7f69f9a7ca9d9a75a9d3a7429cda71a9c5a7129c3a6fe9b4a6a69a8a69e9a6a68e9a0a67a99ca662997a65a994a64e992a64298fa63a98aa622986a60297fa5fa97da5f297aa5de976a5d2970a5be96ea4ce930a4be92ea44e8fd else 0xaabeaaeaaaeaaaaaa6aa6aa96aa2aa6aa96aa56a94aa4aa91aa3aa8caa22a87aa1aa84aa06a80a9eea78a9daa70a9bea6da9a6a61a972a5aa95ea56a956a54a94ea52a946a4fa932a4aa926a48a91ea44a90ea42a902a3fa8faa3da8f2a3aa8e2a37a8daa35a8c2a2ea8b2a26a88aa20))) else (if page < 40 then (if page < 38 then 0xaed2badaeaeba5ae86ba0ae72b99ae62b92ae46b90ae3eb8cadeeb73adc6b70ada2b66ad92b5fad7ab5cad6eb5aad62b4aad1eb3aace6b38acdab34acaeb24ac76b1bac6ab18ac5eb15ac36b0bac06b00abf6afaabe2ae9ab92ae2ab86adbab5ead1ab16ac0aaf2ab9aadeab6aad6ab1 else (if page < 39 then 0xb23ec8cb21ec86b20ac80b1fec7eb1f2c7bb1eac79b1dac75b1d2c6db1b2c6bb1aac69b196c63b182c5db16ec58b15ec53b146c4eb132c42b106c40b0eec37b0d6c34b0c6c30b0a2c23b072c1bb05ec11b036c00afeabf9afdebf5afb6be6af96be1af82bd7af2ebbdaeeabb9aedabb5 else 0xb9f6e7ab9bee6cb9a6e5bb93ae47b906e40b8fee30b89ee26b85ae01b7b2debb762dd6b756dd1b742dcfb72adc9b71adc4b6fedbcb6dedb5b6d2db3b6cadadb6b2d9db662d90b636d88b612d82b5cad64b4aed1eb45ecf9b372cdab362ccbb326cc6b312cc2b2f6cbab2e6ca9b28ec93)) else (if page < 41 then 0xbdcaf71bdc2f6cbdaaf66bd92f63bd8af61bd7ef5ebd76f5cbd66f57bd5af55bd4af51bd42f4ebd32f49bd1ef2ebcb6f2bbca2f27bc96f22bc86f1abc66f17bc4ef0bbbfeef1bbaeed8bb5aed4bb4eed1bb3eecdbb32ec3bafeeafbab2ea9ba9eea3ba5ae93ba4ae90ba3ee89b9fee7e else (if page < 42 then 0xbfd2ff0bfbafedbfb2febbf92fe3bf86fdfbf7afdbbf6afd9bf56fd2bf42fc9bf1efc5bf12fbebee6fb7bedafb4becafb0bebefaebeb6facbea6fa8be9afa5be92fa3be8afa0be7ef9dbe72f9bbe62f92be42f8fbe3af8dbe2ef8abe26f87be1af84be0af80bdf6f7cbdeef79bddaf73 else 0x3075c03f00ec02b009c01efffbff2ffabfe6ff8bfdeff6))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2701 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 13, refAt (2688+i.val)<12406 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2701) : refAt i<12406 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7352, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2701) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7352, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 365858240034449969 162485083289095494 116040994871118570 166991336373331894) (.w4 70637200540790 51863317141984154 380241050506691130 175712517349779549)) (.seq (.w4 149678916790983010 122374895002914582 36949708988026186 304918907638186970) (.w4 117315861428772934 71053802406138 56512485240576750 33293287361675826))) (.seq (.seq (.w4 125760548983734294 127441375632229338 64530129325331934 119700882761656454) (.w4 102669919816190698 197002038973244542 117308585747882417 58763998382463010)) (.seq (.w4 164451757517504662 51863317141985974 118012032702808634 25122769287056730) (.w4 365850886996306054 127440860356183491 133358208693112070 70972192003630)))) (.seq (.seq (.seq (.w4 3168176409356846 72837661146153674 365012707041281790 121530469914192030) (.w4 120263183985741130 127408623568098882 33849090731611962 65243407356199474)) (.seq (.w4 365858240085821226 775072299683098 120266194719154654 167974828990825395) (.w4 149534223494878046 25128030637992494 285627748492452438 5278950788236934))) (.seq (.seq (.w4 196965810998542338 379364018396668254 121530470109482330 374013476975089886) (.w4 378947217587899722 65242926542400031 62982094373717802 162486165813529342)) (.seq (.w4 379788820726589539 242561063367411406 173747956537535015 120402048759961334) (.seq (.w4 332355330513374606 64678331558202238 123641630953113558 98308788599852358) (.w4 104641503105191314 242561063382615758 774397743928946 309879680758522334)))))) (.seq (.seq (.seq (.seq (.w4 150668816417626849 264097575664819558 332353591051494966 121530470008425990) (.w4 63264501161856406 42432513894320898 330670131267044698 121108205861277070)) (.seq (.w4 99010745152637618 104643281276445814 264066794888432530 305897077900247638) (.w4 264799558166449386 117870805559747886 309834347617528366 40181847912819238))) (.seq (.seq (.w4 242572586725212310 121530470110275718 122233508782738838 104641503105191282) (.w4 63271592149460122 110833943973137154 155173103310145278 94198020583133706)) (.seq (.w4 118152886093679054 15841972024053150 175156512507497734 43559723727001650) (.seq (.w4 365847786064381110 34693158967643538 185711475128117382 175147806703164542) (.w4 61294906471819422 34693511056527570 36809962612697222 499124614663606))))) (.seq (.seq (.seq (.w4 15834829312167326 182470300664139014 244817806800133398 175148433633647714) (.w4 116041712132630686 56366757944166094 117175098085803258 261990635470948866)) (.seq (.w4 175148570924880742 154330018414011694 332355124390072606 365006247347166330) (.w4 122234161619471686 104219050145031350 99151491441167262 100840671803673218))) (.seq (.seq (.w4 328413950645308494 45671185580888378 363745494066595394 377399152223136242) (.w4 378946852372818310 236798278243094815 33855438564170414 168818390520759310)) (.seq (.w4 365014038673952002 121108261713415494 64390942430137010 162491452704622334) (.seq (.w4 45673934349731534 365850848398877286 23547797221221558 162064172086657726) (.w4 168853403222483450 117305158519950749 34551055653610434 150664783667857030))))))) (.seq (.seq (.seq (.seq (.seq (.w4 116041789668004542 45673934349731534 365850848380388930 232960880820290586) (.w4 162064172086657726 123329027291292154 286471232875201494 496324275929738)) (.seq (.w4 274369543986676142 150664135203033930 118857960748555362 122937355061241134) (.w4 309696392977781034 365858240091719470 122234161620258118 104641503105191282))) (.seq (.seq (.w4 103944726284149914 328413950645308494 151505776824095034 309834948613834002) (.w4 71053006186422 168851672410038466 22307628546201689 168818764319494934)) (.seq (.w4 268004515144731874 10908501960368090 182471046735299734 40604064674684242) (.w4 116180143109767322 119700968429392786 176313512177503602 370772915229630425)))) (.seq (.seq (.seq (.w4 264099199055496838 305898499491961650 211271628424894 377539674890243306) (.w4 19776776374260626 309693609934785814 45671035147456798 61300631690350798)) (.seq (.w4 374013584119900294 378939417667374410 104641503105191282 64397492056302746) (.w4 99010745159060362 363740997338604662 122382763431635486 209313701429188830))) (.seq (.seq (.w4 325464158584377498 200484200741799094 26395689262091718 352696297128702) (.w4 131942449905469074 169803617362583502 153338168744280486 71178576010842)) (.seq (.w4 256497699709854754 332355304947125598 154464111635008382 117165086487685462) (.seq (.w4 61294962472321738 103937712597706850 99151482603112470 96337991299959550) (.w4 329687657803877746 377821351803169310 118019901052228106 155174220023409030)))))) (.seq (.seq (.seq (.seq (.w4 365853936533310790 195277359618959286 135712083820613354 106896081852242082) (.w4 339116051368707830 98591393152176446 357689332592087430 134344934318843303)) (.seq (.w4 90848035356320003 376406555224509642 339109926964103466 134759098240768163) (.w4 310265875792203486 156715932924582050 77899102267318 298152530151538746))) (.seq (.seq (.w4 15414360839495958 119841602853339230 362479703081166894 134199154529216594) (.w4 155174220034543238 221876320587682110 297594429547424134 62983511463233270)) (.seq (.w4 63404177777690362 296324708083895042 124312347263832514 212418356967839134) (.seq (.w4 210336186014698062 163897448992803618 107175018476933686 296324699493698734) (.w4 364443730395113398 297594429522382610 195277350996387766 339012839292216738))))) (.seq (.seq (.seq (.w4 128707248518277113 134196972663937374 164176398472515206 149538321018462834) (.w4 492755304386326 357687996965913806 109848382282044847 377426519756704026)) (.seq (.w4 165298681953064937 235500533426359898 360053244934556182 378939598049183718) (.w4 377394548256082994 164176398611188514 149538321018462834 492755304386326))) (.seq (.seq (.w4 357687996965913806 215400733945276903 115196136121899358 377391717642997198) (.w4 149533596415235502 310264355223176398 120264923440550338 104051706628347458)) (.seq (.w4 79308506099812110 235534269350088050 105064050590288790 134900995096119830) (.seq (.w4 96627802835460998 155314983374235042 357689109449477446 15420631529724067) (.w4 374151903708782874 123788608978354274 221883789514968806 304845370))))))))
def a0 : List (Nat × Nat) := [(2584,628946386002728204610389418129),(2697,167629397993948386003543255920179715341648087503708189),(2200,180358073487520420029016689745425695175069510274351120),(2657,8892253991414321373248),(2409,2687554253721770104301586223004437493515354176),(2112,328070587328552171022619331365438229119040),(2398,5530912880986545225024800750243416823835246608),(1387,20006589759607381011445720653076871651980747472942),(2684,23386858720005247408950103684310521420131191865374),(2692,633902378359572664730563125423),(1576,40047435730817051400354271938579267630),(2325,14081186983392696957644449299523855745669399461946520917597386622569545734)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 374018957328458837 62841210654894238 296324716674091886 280112775552504258) (.w4 129267853387170082 298156271060457778 124486391165166146 72835320614168710)) (.seq (.w4 159957198627997438 92822855961126838 156151849166645330 283240283613505706) (.w4 157843864352394566 297599768003940918 62559727322605958 62841210654887026))) (.seq (.seq (.w4 199541490079965414 2041163889581849 90292197788421846 25133059952937498) (.w4 135745102229610922 365007557584688678 339111988478152026 357695491770884362)) (.seq (.w4 212446071544391079 134900995127060562 62983511720791774 62844105509245498) (.w4 374021040347750666 297311720816486326 70727118644090775 127723241473247350)))) (.seq (.seq (.seq (.w4 3871687788139578 90989541563502294 102529341469297978 62701456671836186) (.w4 345584169079342854 82546679523644766 365850109664373194 135886922032418174)) (.seq (.w4 164034544314552770 20059831731561074 24425459733440646 120268745857237006) (.w4 111821631003535286 114075574833188150 104364035455520030 112244539134282802))) (.seq (.seq (.w4 372753784315643654 3871687684721950 365850895680481414 372746014719912291) (.w4 199499025517579706 124490952165362738 12039538812325326 352541675815302)) (.seq (.w4 20056679429505038 135886861853197514 159957624032533326 155308553942280326) (.seq (.w4 116044830276921734 127268358505309606 333483407980308990 62983043357674670) (.w4 121107531544332022 155174220217127446 134900234956509502 96620398537674178)))))) (.seq (.seq (.seq (.seq (.w4 199466135980812446 5422028991693442 25130977003248490 327320683844275562) (.w4 209491383050374689 109849258575991994 15421919867898658 120542262396490939)) (.seq (.w4 227930343257476410 111817848012478622 15420743047910586 134900234917842202) (.w4 376406194348428182 365013840907013878 327326142897656374 235533882721378997))) (.seq (.seq (.w4 318843556631613130 123925288004030030 115196986791365410 212447325459386102) (.w4 365009447381306042 357687997052954782 303221751533574307 23681916353587282)) (.seq (.w4 22870587220364602 52006287961424586 360503223253402170 3873113722002254) (.w4 164181844487905630 310264436803309958 306460006335844802 155174220116070126)))) (.seq (.seq (.seq (.w4 374021040280375614 357092964752362842 72413477292412166 131663800936637542) (.w4 118994600851212726 25831743666848474 340795830208103038 149538153510408378)) (.seq (.w4 88033521952565382 118861852028241662 2192852793927606 125467675002972559) (.w4 87478354261772598 237080255672288214 72838485775689862 296324699493697990))) (.seq (.seq (.w4 357687954095677958 352696296966735 129691401569239918 88596196741811870) (.w4 304210826573974838 67768830966704262 62841210610583574 296324682313303966)) (.seq (.w4 199541490115874334 246361353488236777 55950270537990874 70379505911298) (.seq (.w4 125468941940228114 75795184353479246 374295230969744646 152071492726493398) (.w4 365007333979921358 306457287644220742 335458702252117298 116469396612779754))))))) (.seq (.seq (.seq (.seq (.seq (.w4 30058583122219458 125471050770222770 72413455701182774 34552374175147110) (.w4 286617433619238198 57210572966402710 25826555381098774 247205400443813898)) (.seq (.w4 365003472992410382 88033521725672774 159675723651286782 118856900157834526) (.w4 134344170022314266 159951709879740574 30337605672609718 233272664008884578))) (.seq (.seq (.w4 633320845411366 92820202578576738 117307009629625894 151790009136911910) (.w4 250453783135457502 119567635497682066 306465005594677690 365851200838372658)) (.seq (.w4 268709138981265690 41587942884967810 152916583374980302 250451382330396930) (.w4 57215237405482962 58759174895371770 70375186957862 199502809526639474)))) (.seq (.seq (.seq (.w4 157566516970980070 335458568940227818 317580505621925170 122234178797512838) (.w4 297593106509664646 62841210654886154 296324716674091886 130819595121529274)) (.seq (.w4 306465005594676462 317620242845994722 252420886605792641 57633433905991930) (.w4 363460913955806158 12877482369418886 13582810502995670 298155918871429694))) (.seq (.seq (.w4 242988348258197050 133076355566207938 119137717804403842 122515490578965314) (.w4 155735155864306974 82124024715481434 365005684852466030 122234178799340870)) (.seq (.w4 297593106503768226 79590320375531786 159675723651286782 374013975135982018) (.seq (.w4 317620242845994630 42856062252685981 5277838349500438 15421906967536010) (.w4 42296488000292126 129699115489861143 81846165957313086 184864358349087002)))))) (.seq (.seq (.seq (.seq (.w4 122093509948807930 226666978627231990 271001271696040802 365006668517412286) (.w4 221876380683275590 120828143985168774 114210900680188170 159675723651286782)) (.seq (.w4 374013975135982018 87302120152967326 112947312782675254 50876604500345470) (.w4 242990714898943686 120271322936578210 62841210654886342 365851200674668774))) (.seq (.seq (.w4 75789191890446262 96909230541573614 64811256264335326 131662649808325930) (.w4 118292395442513034 118855474222009654 88033367106850118 63545525139081934)) (.seq (.w4 298583933985818378 296324699493697750 134056196519300334 365858514980375746) (.seq (.w4 117306750891042742 13584124912274374 272260551726532402 133068328413102370) (.w4 157560417985831226 120263832714284170 134337418091759494 46091645639789806))))) (.seq (.seq (.seq (.w4 298156108190523910 79590651273095394 374018918416451326 181450607894925762) (.w4 71401721235078 122100008453476038 303222657773539702 122234178797512838)) (.seq (.w4 120828143985170594 298585746661641962 201327406173458822 66648892439858434) (.w4 357693369767233278 202172981889640675 11053512863319002 355449501450630))) (.seq (.seq (.w4 71685421073022 239049940466992550 149115962606295826 116465144366959998) (.w4 157309445829888754 117735999416764553 184161778886582934 164314726503748726)) (.seq (.w4 297909087209198130 117308577107485125 272264958707436854 23995748207624194) (.seq (.w4 17944757784740538 297874499805843046 223987361377226418 63263401596883334) (.w4 117167560457651970 277446766 0 0))))))))
def a1 : List (Nat × Nat) := [(1576,596753295225159099703345774656),(2659,1538887547763812467410220535952069120994951179),(1925,2576016492180981164956574922291049479121657873),(2256,328068593506853285072440281679112851423278),(2616,22016310624322700175879630452746140127920057221151),(1117,24909991859238447442521293798937580870952086605679601907916805),(2116,11321834365963518312624201916350607391367226572213784460075444229157701783861338034359765007959750565691914386704274624176132)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 157283242143850769 107180949716798778 296324699493697414 112664098537411010) (.w4 357695491770879722 170785404016036995 211327436003318 33847677445021242)) (.seq (.w4 122515421858564678 118013256712654150 157283242128903426 365856453313891642) (.w4 62841210611633126 357689208225341670 57355103019109507 46095103249547630))) (.seq (.seq (.w4 119001853998367118 57354106404151750 201467301689492638 258894046604761306) (.w4 211125580924314 17944757784740538 118012032645664434 365856453313888366)) (.seq (.w4 159957254422596922 332076861040208006 85927222575958122 173462972397326050) (.w4 40187599021347526 10203470171669118 92535931787221974 156292938839428806)))) (.seq (.seq (.seq (.w4 118151636290572642 19917793064719906 368243274118013210 117164077210343002) (.w4 223987361436739718 221876380683276646 164175286103511430 92677704385891690)) (.seq (.w4 114211742480009206 109285694160832254 63264526878181102 306460762400032514) (.w4 118019549101756138 368285738405012290 64812677916466933 79467882941982))) (.seq (.seq (.w4 133068328433556218 365013913951347554 221876380683275590 89722371749252458) (.w4 159675723651286782 365858514980377026 302069073571423042 25123048287575526)) (.seq (.w4 298152431397175394 23824620752808330 18506986485252782 243693813824426926) (.seq (.w4 4714738093065646 277463960488453094 133068328433557066 2045493326979938) (.w4 374151903707988534 368243415728848994 306459980735778074 121530470110275718)))))) (.seq (.seq (.seq (.seq (.w4 164317788782799238 83536781159764538 296324716674091386 127834516799295938) (.w4 242987356213026474 159670350929406086 14707069897844963 215965578202906894)) (.seq (.w4 119567635466226174 365851110540250886 268738249093061095 46940610400951302) (.w4 12882082410989158 40182346412791578 70783258658346 20204138451894278))) (.seq (.seq (.w4 133774618403078434 298152478819688810 135604515000756450 122515512041873774) (.w4 205130865850912406 119567635447354718 374021040280374654 163893622109441370)) (.seq (.w4 81418859771662902 62841210622643174 357689208034107622 123226792988809703) (.w4 302233771280729703 2049951493194122 115202733448176042 270990504249465914)))) (.seq (.seq (.seq (.w4 157848232231109810 3310906685591994 357695491575449190 135330216993399215) (.w4 270438300433548599 127861066895261762 296889281590143098 238343985604922646)) (.seq (.w4 131382390461106458 157840802006116486 62841210622642442 42296496629817574) (.w4 164171712820610662 221879769641195742 374013545630999362 90990695769417654))) (.seq (.seq (.w4 57635517251658154 223990831669518766 221876320790063262 357694018525925946) (.w4 34692081078540775 371337918286466310 117175197025247514 67768788213246086)) (.seq (.w4 118013265278339094 163891813993614574 121529340364657206 107180679273319798) (.seq (.w4 357693369767233278 127861067047413987 133770985030353534 149538153596525194) (.w4 159670350929406086 272538904467907179 239754834824338266 53698771410159146))))))) (.seq (.seq (.seq (.seq (.seq (.w4 272256673371063490 215965577891358974 120263832714284338 223987842438468026) (.w4 309983417331552014 24844140867064258 267194724003682722 127860693255530586)) (.seq (.w4 33855687682097154 120263832715077766 75507563083794334 62982248973279514) (.w4 297593106632738554 272512221036876226 116328792052271618 368243583279502770))) (.seq (.seq (.w4 135322833930358134 192464775423136882 223987421513582890 163895576554055838) (.w4 297593106509664822 62983296724436870 233282078818633466 157277941244340150)) (.seq (.w4 368285987761229574 32728902831384477 298153105677156358 17944633434505894) (.w4 365006432113593782 118013265364986014 170366755394781294 127438480754935702)))) (.seq (.seq (.seq (.w4 242992690361344282 69736028954500678 324333508441345526 322226620982563190) (.w4 93101484320950802 303222524363213406 117175196945033386 365853936531482758)) (.seq (.w4 221876320587688326 297593106509664646 62278243480438558 296324690903500718) (.w4 233282078691627450 177232941420320190 218494982904812266 33855687652343810))) (.seq (.seq (.w4 323344523502358018 120546462948070898 3450755034582362 298152431376336050) (.w4 365007557303279562 365851003023068626 155730775007860211 197671830693677838)) (.seq (.w4 127863072699779026 298152976820543030 25121747164791986 365858240093294170) (.seq (.w4 122234178797506878 74101558329675114 63546117864229814 298579462924863242) (.w4 62982455120171398 118017513214904058 49335801043330998 197813585777460646)))))) (.seq (.seq (.seq (.seq (.w4 23855689325413038 17944134992077082 19774650307517178 283519576679059010) (.w4 82264697718245906 115204812153621790 195845473128357834 159957847326788890)) (.seq (.w4 374021040411709882 164175097178951002 317620242782424426 40744926930869841) (.w4 10914639533113742 375276519142531466 299841968417735798 273389793139949570))) (.seq (.seq (.w4 17944126420485058 128849235899253174 90285867001777770 82545047439739418) (.w4 366278567249775902 133915837003540598 164173967691681518 119567635632689542)) (.seq (.w4 120271598015944926 231839520693885090 91552147859907010 64532238081134214) (.seq (.w4 79035067029559743 135323104530210470 298163508348004510 42854567459754434) (.w4 280561499444150586 90287085932873514 62701680236759574 375280028309457890))))) (.seq (.seq (.seq (.w4 223987421637708074 365011508998121630 164034544314551642 98591350233834098) (.w4 58337373973751734 36669913270132702 117307009656491502 287073382947561990)) (.seq (.w4 174869020222491057 111958903285155598 114920919045965842 116041729417874842) (.w4 118995515738754286 71428374989442590 107455143874629318 125474615721789466))) (.seq (.seq (.w4 230598767860976902 3871687798885690 310260670163389698 298156962692927802) (.w4 493326403178946 55381681296835790 212749097435138 118010353320264902)) (.seq (.w4 202173033646327238 43136050928618722 127165673132334886 287080207656093678) (.seq (.w4 287038035317958465 133071253170752294 50179668524732138 121535383252434958) (.w4 120267689397129662 46770102 0 0))))))))
def a2 : List (Nat × Nat) := [(1117,43524908530287162048110609),(333,2743319728843540997059538245122666154921885742),(2202,2525742736718506207444810186416352572093946390147206864901),(2616,5152286696917761447326192331251743),(2256,596753295225159099703345889344),(1647,22016522519513711311944569348334644941591547428910),(2666,328068593486558487604180877581149159292974),(356,54509744878386357165094905577545162316335866593985894742943587003576931909660)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 126175215108427353 214002923941988150 63545048402563946 72974619018725126) (.w4 309978293298335282 365853936546156250 116460690522188166 24843772379859698)) (.seq (.w4 34697960632292550 50881165792711662 159957254543579982 116039379851870858) (.w4 352181215764514 310013172785546442 127017909031344637 72975516886698502))) (.seq (.seq (.w4 345584169038055158 50182374371431774 118149879646847962 375277124906587118) (.w4 374013584349268722 164034544314556450 50881341681377906 149544720581860174)) (.seq (.w4 116042940656980130 280561503739249290 375322612842963778 128708313664136017) (.w4 130819273062817446 200491717215063750 298156932823457826 42854567459754434)))) (.seq (.seq (.seq (.w4 11049213538795682 50216661028241418 228489814505360985 135323104521555674) (.w4 159957254543316546 228491071803722978 200483921867516434 149538321018462834)) (.seq (.w4 5703409627898138 120268745857237006 123608573922708682 200486425654139230) (.w4 116042940656980122 280561503739248802 74953369616092506 128145088890472462))) (.seq (.seq (.w4 378942875281589998 298155738786112438 164175097080385986 75108385104498) (.w4 43136050928616642 289435297121640230 357695491534563462 81981595064773139)) (.seq (.w4 283527234612956742 50182374371431774 289438059019049182 310260610225084578) (.seq (.w4 492755300061498 120269875654624462 235498463462893994 123641399053715974) (.w4 118149888241241554 22881294676726982 245947859829456910 159957624040791846)))))) (.seq (.seq (.seq (.seq (.w4 155308553942280326 116044830276921734 221567444980540226 65097662119479502) (.w4 155313583092861866 96621068315200838 357686845745204426 104500009819218539)) (.seq (.w4 110411315055633582 96621068315201854 357686845745204426 95915937751013531) (.w4 330386225436104678 357687842198982974 131808850615766055 266067921932981466))) (.seq (.seq (.w4 76211508481432062 365858240095914790 339284869406462266 234159411662757525) (.w4 256361269991375181 234120958949661634 132514698318905618 119137060673621582)) (.seq (.w4 102530226005287594 95210815754536986 107597071934228214 120829393989733346) (.w4 133209065769865606 98589129879918746 120264966586443910 63546151335726282)))) (.seq (.seq (.seq (.w4 79308935589596030 330386225451568018 105063483698254142 111959799886096310) (.w4 157843512309910498 115196136121895594 181200626666349227 79446782478454474)) (.seq (.w4 333480637726395670 103797383032931006 62980028187216634 95920000974391030) (.w4 104219299242904226 155173163499195762 96619955951440190 119560613374796678))) (.seq (.seq (.w4 48906454678611894 246929633763328654 246959204342629066 95948253017480305) (.w4 93664842461287909 36670952693237870 64671940440823274 135884972145843530)) (.seq (.w4 120263832388705130 365006457791646946 357695491546613742 156012275586078187) (.seq (.w4 197388259555350210 87893604526786942 72553437333228178 62420557263341470) (.w4 90292915139975718 115196582837947458 119566025040798314 163893819711105182))))))) (.seq (.seq (.seq (.seq (.seq (.w4 357688014037389878 5279079773145787 211108608415858 135891195689506082) (.w4 15410851841639434 33847969415761154 56794209157490614 245242982864717222)) (.seq (.w4 22589597429210914 188237127262340746 201614507403578602 82270603334453338) (.w4 95219457233979774 113086061661193990 128848265197979622 96616889230363714))) (.seq (.seq (.w4 164316023592127850 319967446735196550 115203093999723178 375280616665452282) (.w4 365006346305741634 374021040280374598 213999324767885475 496461757482802)) (.seq (.w4 159674096036423514 33858531002356158 295875077654259846 125468259009364698) (.w4 277747411300974594 3596457456111134 327004660443455770 223987421533111582)))) (.seq (.seq (.seq (.w4 365003709274591682 130818001631513838 80687457976789150 128707248512900170) (.w4 310119146670596930 194016074676506010 121109425627400478 134337121744522130)) (.seq (.w4 365851161993095558 247347984788791919 270849358635671146 3317310567424282) (.w4 159953032494121398 63970528471385266 131662005875709938 8518198070152686))) (.seq (.seq (.w4 48065732941645462 45539789536821262 159673516205874218 134204334176014782) (.w4 365856453386241202 81459431450550 361210183643243170 212581561734670)) (.seq (.w4 114915885251111026 92262677306871194 310118833310469706 130825724014822338) (.seq (.w4 159812290779228294 107182152377509102 70018857126659838 85359836058683118) (.w4 163468519076465410 343755410844619310 63546118109335274 330949197043009290)))))) (.seq (.seq (.seq (.seq (.w4 155173829374185862 365853872305803582 118158790831613878 75792491363765862) (.w4 48204567837478382 239053440846728734 332637931003124498 330805371294256498)) (.seq (.w4 102959963314528774 163616373325760270 298999802743956730 335169930145109594) (.w4 122522216431552358 335454583207825122 329400908609686426 155308553929562274))) (.seq (.seq (.w4 357695491770879722 125467674891555707 64811668728777990 222399861689886) (.w4 365010095832498178 46094536169426246 203412150076514822 203474795057054114)) (.seq (.w4 231450773207188825 67349418785050094 41031186349229874 192892021417116922) (.seq (.w4 306459576861927558 365858514980375450 370104528205843694 186266072421702413) (.w4 30188738882765486 370072831332126310 132368961752597046 119137069182684898))))) (.seq (.seq (.seq (.w4 299002938075712706 335457529655266442 332637935069505670 66649296115010930) (.w4 134196384472303358 102960886732629546 163616373325760270 352205617127171262)) (.seq (.w4 221882814576922938 357694555229595806 361063763893719931 159671274146962170) (.w4 112917944754835902 201750915551922758 12596398397128898 352064924353446))) (.seq (.seq (.w4 159674117505220614 159958134981464510 56934943549849959 370078324530286798) (.w4 327012030311630470 119556614512378890 19777218592969150 92122127885108162)) (.seq (.w4 78182069385110678 74805993065220274 332496196911826738 192892025816551138) (.seq (.w4 58761146434259922 44824892298690894 242990568916846162 104220987211189630) (.w4 104506937495718242 116464367213678314 365851161889671922 11774086))))))))
def a3 : List (Nat × Nat) := [(356,2297255820224123896279916865012242807895097390),(1663,170158133085032068910877358349641410912261),(682,5172611205551426740998749388398731),(2218,5172611202226401117206253833412747),(1754,2920976498766849166334396152815621),(681,23097871968146708733533202467256410116),(784,130215412931343406734157018239836742698610204818530321),(1576,72845861233539929163006016),(2256,22931333102892032595132120075210055697),(2381,40047172057014812397645584304066527278),(1445,1538921576000829079802669513717463325880729611),(1246,328066433491065343162066182099800458649664),(2629,115352089963665113899659055712840691136369997734205245130343135365798709010463),(89,1000555836690182919770842450036458700617184473460649587798836361805687172073119749)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 67349693622066569 116462365555233082 73432067384871666 118151636352962149) (.w4 92117434338183206 121109425640770430 118012483629550482 188240429123472926)) (.seq (.w4 204142538036284702 181484730285626622 58758638080429454 243686963234931830) (.w4 332636762543430398 134196384257084786 63546117886125610 155173829343381258))) (.seq (.seq (.w4 3732552175915326 112987934585594138 169519646957700741 44826142252277186) (.w4 151364906082828590 298152483130903690 296615550445224294 175433340144911298)) (.seq (.w4 159953032562550918 330805371309991150 107174769302243350 83537932157126870) (.w4 104506937547622778 374013975170715366 296324716674091886 329400908609688106)))) (.seq (.seq (.seq (.w4 333060005833811738 335169930189019298 347555265999906742 117308525672603746) (.w4 24145573850588134 33847372650315810 19914417003243754 3451996489982818)) (.seq (.w4 299138822485377738 118013737777959286 134344423217767734 374021040411714054) (.w4 352200445988381946 62982287452082494 63404177777698106 157847192958476518))) (.seq (.seq (.w4 357689062063154322 34700013839754551 118863952553250354 116463967544748166) (.w4 194010366807052050 326022242253737234 63404177777697374 62420226591105254)) (.seq (.w4 104785552049906874 46095103073521302 121529830009278214 155173313729989606) (.seq (.w4 221882702860199222 357695491770882270 261279162209314955 159812290894175274) (.w4 76217468850897858 255512812199020338 298160591799000022 133781808178342162)))))) (.seq (.seq (.seq (.seq (.w4 365006251652753546 68611748367764806 365288293730815750 212728852030754202) (.w4 309562055046794146 63404177777692310 62420226591105254 203869665835164858)) (.seq (.w4 62983296769788658 104226338736252218 357695491629196434 365289964384856207) (.w4 74109701835394710 157847192958603818 107175306178664098 335171064031938302))) (.seq (.seq (.w4 357691097977785234 374998673424558223 193024100354820722 130256688172310386) (.w4 24843798121874386 247346138186979170 354447972162797838 371339765017028782)) (.seq (.w4 117164077210343002 121114759996319878 135321614114032258 107175306178664098) (.w4 335171064031938302 223990484040223634 365287752697063814 10074066239989686)))) (.seq (.seq (.seq (.w4 298125541868373246 116320563025353686 187958817924255450 159951804430489226) (.w4 74100475993066866 98592831973427298 335308988104248702 365857153447694650)) (.seq (.w4 116883543134475915 365014116044574258 330949201214382310 98592831973429638) (.w4 335308988104248702 365857153447694650 28218112477210550 32440710687687466))) (.seq (.seq (.w4 89019096434937146 252558974248622146 126175296551978714 130256095566959930) (.w4 200343716674742586 19774650106587418 24277773114609370 58757912126226438)) (.seq (.w4 49328758114943614 44824892234728834 243834993913830042 149397411727085754) (.seq (.w4 159812290978064518 94649657048109506 163476688103476258 75516810200156458) (.w4 354453560039640666 163612327616122630 203869416797185214 62983296769788658))))))) (.seq (.seq (.seq (.seq (.seq (.w4 104226338736252218 357695740737299602 247347984964027771 127863575173464126) (.w4 119567635704654254 330949201214382310 98592831973429638 335308988104248702)) (.seq (.w4 365857153447694650 374900400414859546 250447920569588569 135604626769511426) (.w4 122515512217114394 72271575838564722 121390909192473950 159812290781056326))) (.seq (.seq (.w4 3733686034436486 49895522137350426 24143898809009702 121112045465830906) (.w4 153201437344769974 43421571982361438 120967721967754074 223003719406259982)) (.seq (.w4 215264480381703530 119561236107954182 64110742900511162 64811660148150022) (.w4 129269687381200110 98589791129376418 53839508851983910 72307580688859142)))) (.seq (.seq (.seq (.w4 153053773286678421 30330812252755738 191195728495183058 96901735837017138) (.w4 119560200914408506 82545545642052990 55381724271152914 73364242607834758)) (.seq (.w4 132931383243772230 24138684829600270 243131447869767686 121109425845375422) (.w4 83531034439255798 63404177761306786 223987842405441766 159957254407523930))) (.seq (.seq (.w4 98592831972116274 332679153856351614 217229655510156933 41026715397987778) (.w4 151364558157972730 296605289882002670 3740983398698714 135742813182427702)) (.seq (.w4 365287752686442122 365005684863995654 365853936533310790 159953032761387398) (.seq (.w4 330805371294256498 97323145098889858 110833200952839142 163612319129863934) (.w4 329400908609688110 357694555264194722 158403679006140559 283237268559298926)))))) (.seq (.seq (.seq (.seq (.w4 33847372518326658 250733527441935922 298156451449087054 3316558948144914) (.w4 365006251652743606 121109490108927302 329400908623580050 335308988108837182)) (.seq (.w4 42301843922030906 223987842668760530 273775942156888454 133774884946903998) (.w4 365006818894878722 223987842441350470 375173461742397830 365006578042345853))) (.seq (.seq (.w4 26248517804730526 346428924825243330 126175133399193922 41588432491318594) (.w4 33849103498287914 133781202664754426 74952919751139738 11751591054088002)) (.seq (.w4 239606963346933118 243838717631601662 149538149215441082 159812290978064518) (.w4 345864312575167858 74101459520262462 70027133275016270 62701474095630062)))) (.seq (.seq (.seq (.w4 63122694207506162 163753060753154278 155173133429712062 365851110447580338) (.w4 262239681467059602 11753373479804010 243131555243950090 34692282802180538)) (.seq (.w4 135606404864711787 164879162428686362 45254912946667802 127863858624005082) (.w4 119560123769235742 62559727094670586 330805371298973718 296324708083895042))) (.seq (.seq (.w4 330949201214378534 2040785962340742 94657409476403482 165300915587057406) (.w4 81982784763661914 335173164084694678 121533592517544850 365287950264766914)) (.seq (.w4 334508741456242846 192322869725828569 16540393708260866 185426556750467894) (.seq (.w4 239607083606278198 71054046599986 178534740629851386 48344854160148562) (.w4 308567559547063858 49260778 0 0))))))))
def a4 : List (Nat × Nat) := [(2381,4888570807741065966509470740242496),(2628,21270183533369919298302888419187171333),(1945,34064266626986380868214689485050585093),(2595,4888570807741065876422634785857600),(1476,345766931963730493690559057436474444611615),(2665,2746422096613093472363192469123159828893947685721684312081),(2457,470632882405417721572361353952199623169812506633367309030058985974243052916948997),(1818,11510719334851610934339646480567154810834731016196),(2376,345766931963730493691001779294243473850414),(375,15298009575758567343646432278100684646493540881888843418692911360153124698594685688952378166297222357667890139839969192313377835555165661506023641808705192722522116)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 334466723474376157 345871476524253242 207802846638057894 365006685477866402) (.w4 159811126843085118 62701731598373314 107174486024062706 103241180526872634)) (.seq (.w4 330949197075121902 155169852234469766 365287949964223798 365858515063869190) (.w4 227508816982943670 177262717037782194 4724573756394758 5419078396616706))) (.seq (.seq (.w4 247346142227005474 19914416988167006 299141476704393182 368251056475668578) (.w4 124483599281491226 121530470109482758 159818832243792094 62982287452082626)) (.seq (.w4 330805371262412090 330949201214378534 155169852234469766 330849566750876982) (.w4 130678668537176897 365004108535893650 121115773705850182 374020366101325966)))) (.seq (.seq (.seq (.w4 333902467926660766 102959636916676378 163616373325760270 221882702910137534) (.w4 357694422287847738 217229827475539255 71375968731150 327004587391910802)) (.seq (.w4 157277937955832370 159953032791926918 323354986083161875 277472554670686894) (.w4 245235135989481478 3448671939141914 129130565072126666 365009017683250758))) (.seq (.seq (.w4 207838967307905182 289295281136935453 25122245418880550 124069268012081734) (.w4 90706743810133762 203721240389421594 104508075740177682 365294246454175862)) (.seq (.w4 163471585776706870 121106548215712622 329406839710355846 155308553941491942) (.seq (.w4 365853936533310790 159954926841964934 100707269276968886 177409184315018502) (.w4 119565140076727246 98590164886949246 177436774942836522 91556812230828849)))))) (.seq (.seq (.seq (.seq (.w4 134337924905110834 117868430598379967 222015872735317266 328553571442168382) (.w4 121531560998806670 159952302447071678 82122293789658350 117306149533091642)) (.seq (.w4 204149173754078790 95212057032199154 232151303921803774 160518563680289506) (.w4 44404161736934538 10486680433000462 134202027778573562 365006251652748210))) (.seq (.seq (.w4 150523620939992446 306460762250612922 116471685614734250 130817481925135090) (.w4 342450978866269894 128708528696657866 231869073002277054 352199106016389510)) (.seq (.w4 231911361326817798 133070930939543917 48663562493301922 339530558718417689) (.w4 110834257491070694 62418998201879654 330250564514290682 5703564097814542)))) (.seq (.seq (.seq (.w4 342773718711074966 46091997738375518 333062101777845506 149539699707285946) (.w4 42294821592829718 247955186054794686 5564823769514241 125473309917250430)) (.seq (.w4 107736636946845410 282680082324328094 306467020002231226 68515137342868926) (.w4 28081146893239053 50032192342140786 18655836859728426 373028292741235338))) (.seq (.seq (.w4 211322808560850186 154885486558775194 367398819052850454 330954222200623738) (.w4 133070321196795654 114218180886992230 68611739732871434 62418998228750678)) (.seq (.w4 344605818685432362 365006771564645270 333058975008493882 149677860215263674) (.seq (.w4 159952302446940322 306459658356853674 247913013546781246 221884064392878526) (.w4 357695491544393498 34695396744144451 317015073365361098 365012384968935214))))))) (.seq (.seq (.seq (.seq (.seq (.w4 306460762250611938 128707248567290794 221883398763780998 365858514980376198) (.w4 122517615685510722 333621821877067802 74101670012200310 353464124112046346)) (.seq (.w4 92263587801539726 70159611596441422 33855107628467862 357689208011952574) (.w4 330954561472603967 70168424902494414 318141153663190830 65805292080268538))) (.seq (.seq (.w4 231872577770162750 155174220031265706 352199106016382334 365858514980381190) (.w4 83952034807523254 213150325703379274 63832244298122194 313215109442112862)) (.seq (.w4 129689799639246586 182190951487704350 24418372999254594 43278094077198346) (.w4 254390567458504706 95219861009924514 108019430451252914 52005648076049094)))) (.seq (.seq (.seq (.w4 62983661813826106 313924994683832046 155313896847517666 159817582276185414) (.w4 283236164697919670 330949201214245782 135893463292911874 221883789538830106)) (.seq (.w4 134196551774441786 231865130525331178 365856453549425950 79455586276190134) (.w4 351108033937345214 205549023847191801 134344097002235022 330949196892020594))) (.seq (.seq (.w4 231876430351245570 159958903798047238 221883815507994758 12707832530669882) (.w4 67343878277235498 23575064860361310 13722908204277410 352404236862878)) (.seq (.w4 159808738770092046 3870884482585026 186513901605815306 132363609973915898) (.seq (.w4 220755162295633106 83953491729780450 72413455801059670 118994571017396262) (.w4 127167739014877366 365004082685222550 33612240397734334 41588320842486429)))))) (.seq (.seq (.seq (.seq (.w4 634600758379762 32159523289890830 50603689090810810 123782720737709454) (.w4 19778498470816138 306457287499131014 365851162149717002 15135435807229382)) (.seq (.w4 280560503202054510 118571559438058702 50603787951472654 95775505249931566) (.w4 95210824531380606 97041906363862190 52005648106326030 328561697519765246))) (.seq (.seq (.w4 155313896847516090 150664354234961222 104358816949800218 123787694435144234) (.w4 155169852276025738 127159393781744178 46098603428880022 365007557607886614)) (.seq (.w4 133076420183396798 357695491547535058 204143332753706307 100708111947468146) (.w4 46092637941992990 159811126843089202 374154390308196074 159958903798047238)))) (.seq (.seq (.seq (.w4 134196380213387122 365853373903340082 313179741532137606 312938650948276550) (.w4 367821031550553038 297037466556115398 111677458384358034 62983172192930814)) (.seq (.w4 313924994683832046 119561236161832078 149538458521505150 134338530537836702) (.w4 283236164649422106 297318043891207062 19778352522013062 64953926627692230))) (.seq (.seq (.w4 231876430351240514 365007557406433798 119461859228985502 114352454195416041) (.w4 109713696390188318 19777261506464666 104366947422506694 155167176439963506)) (.seq (.w4 374013975057206654 231876430351239922 159958903798047238 297354044522834054) (.seq (.w4 306467020148641309 85645497438152862 211519734384950 56647043297515230) (.w4 91277188411229322 150523620880092474 306456342645640498 206007107851945547))))))))
def a5 : List (Nat × Nat) := [(2502,596749366179329330617527164992),(1260,2821372339364526875881954914521226833660805184),(2511,57676459445556739492775143970656883615929310856337915752642954770007214899245),(1647,4888570807741065966509466780696622),(2494,5172640920948884655936842264699019),(2112,4888570807741065966509469800718400),(1460,4056957341694985861388451839205381),(848,75442573065329141606607404449479958697),(402,472484650213578514230306043459591928647770323586802436765939843275675442371182597),(1463,1381615439790982197439993397302)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 82967362961741533 36672146735958898 328279118829916718 206008125824635194) (.w4 159807806728247705 230633677263802818 8235756596822913 36662495944447434)) (.seq (.w4 24137838859721114 211125572534790 44830024898119074 196402891075814538) (.w4 131663749333845578 166988987778144194 52007791246901954 116042932099547706))) (.seq (.seq (.w4 149819624191235650 98598024593608886 8807511308044074 239042626148696702) (.w4 223994173259196550 46098603398598970 70583422016233990 135891118403950290)) (.seq (.w4 62419135850418626 329257276111529130 26917774779160738 129690649962677738) (.w4 75795880084573854 114916250436439534 164039565300534682 245948787543839250)))) (.seq (.seq (.seq (.w4 67487008059491914 330250564559898366 149819624362152254 98598024593608890) (.w4 122241926922438442 239042626163901202 342771030040717446 46098298596825310)) (.seq (.w4 299003067151360518 159958903798046978 53269960807786422 131663878200951662) (.w4 125469783891843010 62421167104793694 103656899049752602 103522951839418118))) (.seq (.seq (.w4 110270246864495998 121107789243157402 205549255721816454 155172205888996638) (.w4 221882814640886078 374013974990098590 374154390276475634 48203434063503878)) (.seq (.w4 365011749390581762 231869893623746326 181736407903703486 129693201267753470) (.seq (.w4 350934263773599886 123780603196020290 229617092007790562 67494335276582990) (.w4 358955781163648750 298998776223705054 149678882475281790 374013974990885026)))))) (.seq (.seq (.seq (.seq (.w4 374154390276475634 70727714677254 135893184281647754 159814494135068442) (.w4 56928634347102515 74812134968822319 91694401471580106 24840181847884714)) (.seq (.w4 369796583440456746 22456754174624706 64537211751956482 231876430351239922) (.w4 155174246019179014 352199711548971170 78187870868705730 303785109450983678))) (.seq (.seq (.w4 79026086426256926 121113252448635390 119566084998768826 223993657822350718) (.w4 366869966828669682 113085928508296849 115196389737043406 366807558005662970)) (.seq (.w4 79028044699084774 121114849340264086 367677979200521990 124482778752289050) (.seq (.w4 131381192084891622 325888131985903194 159952302455591230 90041543585375758) (.w4 269594158825671365 96764700790950702 135744492580310386 314234635861298950))))) (.seq (.seq (.seq (.w4 154741532132057501 365006646953575106 135886617139030174 21781095657312706) (.w4 197250627268054717 76493210848529918 302801428695162322 98590164791528394)) (.seq (.w4 132058449374938922 118994596611557782 21755441838756490 18366940185297286) (.w4 43278094077198346 14709586680418070 116049241115002142 365013841025634050))) (.seq (.seq (.w4 268034570236625515 244532633714491742 256494736361332382 107174674806280750) (.w4 62419981939180830 121390209363805950 102671122439934518 113086297880076158)) (.seq (.w4 196406060880828062 115196389759853406 121531560983865326 135885586356315386) (.seq (.w4 155169916671431106 352198311350701362 98597775708723362 314242543000684842) (.w4 283519027105437133 118862973076573782 374154406586591158 318565298621583106))))))) (.seq (.seq (.seq (.seq (.seq (.w4 283525259149249030 333066680408410622 231869893623746326 155174245887845902) (.w4 367784989483014306 328562938826260754 365008089953411514 149538458424250686)) (.seq (.w4 135886642909745310 223987842420380098 303820238046046598 269589473014516425) (.w4 96760925305243766 131389696396821514 104367046166913466 135323237674196850))) (.seq (.seq (.w4 223987421533120646 352202335973484702 231867531155540478 9651742058588086) (.w4 365858240099061262 90849255031744751 114214732021180654 329257258883943390)) (.seq (.w4 98591487672919210 314059567857634506 104219063107001326 155314983510936946) (.w4 150523311633010046 98591491949793466 365991834204735274 303931845992618206)))) (.seq (.seq (.seq (.w4 154604853372062510 368673123085520530 333066680213121186 155174245887845902) (.w4 359665399707798014 121529829896298938 366033938715449506 17951402133099565)) (.seq (.w4 309412126334059538 365858240255561314 8911231764860186 43424556930236422) (.w4 196825391228584914 110974380864375190 155314983507529054 34449191939673414))) (.seq (.seq (.w4 196265778404458745 132223989155038046 76493210892182106 302801428695162322) (.w4 314066423480124370 149680437195516062 64531692636541090 63264101696077934)) (.seq (.w4 150669507933972062 77903076889005846 205134920270023314 98589795410055486) (.seq (.w4 314091338537962878 196365031830005973 314094405416067806 129552682770700493) (.w4 11334927862533430 11752140793643398 43136042328850442 280567740143437006)))))) (.seq (.seq (.seq (.seq (.w4 119137726545994438 119556945213989598 150523311633016058 359665816468137486) (.w4 97041378039496814 114211879957498742 328415926578251518 155173627262864130)) (.seq (.w4 328553253895864890 159958903798042810 328695550206087614 193026204883031750) (.w4 330242421343324458 231868720861485218 75914913228726 24844038910312958))) (.seq (.seq (.w4 365011792235405914 357695491540847898 8233355787803711 78181000066962614) (.w4 195562937086057090 116464839498469678 43423207245186858 94085877966772866)) (.seq (.w4 8802061161270354 135886638731296770 64531147143975362 345582833323673922) (.seq (.w4 127016693586921770 67063361085019575 375704693130854830 365853094843452690) (.w4 149821174883487102 116465152970920122 85219094027373298 115196153539004166))))) (.seq (.seq (.seq (.w4 324894341020944759 365006535100793342 63826496684271774 195593478643325570) (.w4 275634373099590837 111007155683135670 375704693062042462 90709183394942226)) (.seq (.w4 106196019301910902 149821174845344662 64539303387014670 109285539596675054) (.w4 333206051815885998 63264527126041134 52007237225621086 352199711540454522))) (.seq (.seq (.w4 95211288285614530 106896382626827122 115200405542340334 357689066367421170) (.w4 127719565230252767 205134916171534038 365012754248436702 159814189188065438)) (.seq (.w4 150664074891301018 90006505361575702 231874282859596530 113792114741979298) (.seq (.w4 106894020146826286 104219299330202606 374013584301034866 342773229176038650) (.w4 221877385934346462 8927 0 0))))))))
def a6 : List (Nat × Nat) := [(1638,27589122003474258824464524266338265868749716578329),(651,94905288935626822440558623),(1647,596749366179329341614925144128),(2439,23295369886964655666322270810244274327291607711790),(639,40047172057014812213178154565107310656),(2158,2832522706646880204312152587677603551919996959),(2619,859449510649315062638107530876713285109843121513066398611845874565151),(2600,2687520223158807241657278883935360290686091295),(244,296744004347103692749136576977651093372940),(1389,4460432187870017684591123477559878619972730904),(788,1967611632879588163468309284724741),(2231,12806765021553120963955577746501843926447128453202123969527839)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 357693597433799389 67063361086071519 24843746563264110 328555371165327918) (.w4 193022068756120510 104366260372054746 314059830705196582 365853936564775046)) (.seq (.w4 159952302447071678 352197533960178174 98589129874155502 118015460151201150) (.w4 181736867472932974 24840714605627066 324938841347788402 126031745847856209))) (.seq (.seq (.w4 324898326780645130 121397046694973118 333206365414302986 110834257538127854) (.w4 62981956694379554 330250564823615214 150664053587257502 359658167067289102)) (.seq (.w4 357688035451144490 126036951441119215 354596925935649474 104225385233449522) (.w4 365004082852072818 200490716346919070 155173541453565718 154745586612111146)))) (.seq (.seq (.seq (.w4 121529340528105342 302768100973677298 135187740018543406 117029679194904558) (.w4 303792844744762078 221883815368265086 98589357373460246 231867531391731498)) (.seq (.w4 177437994802258363 116462605988202353 211327636777123 10062999114155206) (.w4 251157272987238402 365012256280094462 159812290812520606 150664074891301018))) (.seq (.seq (.w4 15836152307191574 313918663830053595 128011914837819842 365014158676001474) (.w4 98590319408523422 302771102899570474 100702391083934142 128151063189723006)) (.seq (.w4 359657836546036658 129271306627260742 98588579912294842 333066680181657918) (.seq (.w4 223994173326305050 90008394963691678 206255880077682614 119135389934748370) (.w4 153482054392551666 20336569333916842 367395533439441806 81987346059952278)))))) (.seq (.seq (.seq (.seq (.w4 15417727857401714 135745390007485618 223994851841215954 159673451903395998) (.w4 135886608596537790 90008699910825754 90851719373234618 114352488818059271)) (.seq (.w4 81983102733457198 135182354368137750 119137769438222127 80417058916094) (.w4 5277975901179258 3315090069330342 130676048589953374 159812291003616686))) (.seq (.seq (.w4 159952302446024258 121106531034239923 3310782217129134 90849254965838262) (.w4 208789477903633870 333066680277732554 159958903798043070 365853936739359166)) (.seq (.w4 303784615453200698 30332696709932982 43420957581187202 74159259844858) (.seq (.w4 85500947157821518 238769298773576018 95210824389560430 103093339301683238) (.w4 199357609646428470 200484200881525050 159952302446940318 64672060651408586))))) (.seq (.seq (.seq (.w4 68613273025972714 111678459127990286 6685956445081911 124212019830129070) (.w4 330947972853601594 118152877619092750 78789197234426 155164668137511882)) (.seq (.w4 46095042870715642 357688074111222794 289148775646927887 155026000823395450) (.w4 111678579628248154 62982905914133538 155313896847509230 200487323488292222))) (.seq (.seq (.w4 115198232121512094 19780452902709474 231867737282382742 36389048252697390) (.w4 46096404455558586 135888902270815694 303793007761631002 114043415466551454)) (.seq (.w4 190071834315918446 100708537135336494 104365255128320490 46095300680942602) (.seq (.w4 159817582407526794 231869893623746326 90008394963691022 374019146200459490) (.w4 90047724175431902 64671949038750401 127447182414908750 14435670915619714))))))) (.seq (.seq (.seq (.seq (.seq (.w4 324191989431993034 3873027687255494 223987361632164082 135886608616466590) (.w4 303788944722568986 360510494712043763 129271134828568902 365013136725317874)) (.seq (.w4 374021040280375610 352199711606777082 303827968862392770 81983128436156613) (.w4 127863575483686919 81418898515240310 328553571442166394 155174220217001102))) (.seq (.seq (.w4 131380947346985278 216218265076836510 367397118288661114 79311224946755846) (.w4 288445565064908146 124492408218260014 283245398798576114 135323237671965274)) (.seq (.w4 374021040280375610 149678882376718498 352199711540449462 303785444391195074) (.w4 227934461275252662 343332459656450602 343375202981581114 367820975715977261)))) (.seq (.seq (.seq (.w4 330954230683865646 164033247126815178 113086332259077646 155174246019175586) (.w4 149538458623086910 117168556958486686 329257276111521850 367399075774048182)) (.seq (.w4 164039844338536066 163617430134395442 150523616580932770 365849877995785418) (.w4 357694404853959646 100699814026847775 117025195174726122 330242421311350302))) (.seq (.seq (.w4 90996117187137302 74527059892735234 303925511792955690 113509777410559162) (.w4 96760212359685310 333060005833806214 104359624419118338 75228024111212470)) (.seq (.w4 130960019230370014 223994851820906014 159952302655088798 367116515355987146) (.seq (.w4 117174707418110398 79314780196676026 114632614941894238 330949196872354994) (.w4 81982793221347306 115196411234946706 374014610846460098 231875760427705594)))))) (.seq (.seq (.seq (.seq (.w4 127836028627788218 133781142777169866 64952655476102578 365006818661435178) (.w4 376159697706494110 109995265861559485 59039596584609718 8804655252964550)) (.seq (.w4 70675948572106 367821005741954362 328561916657212386 210335932354864318) (.w4 376265280766158430 119561235998779550 159812290978057598 150664074891301018))) (.seq (.seq (.w4 365007557406435722 109285921844699634 376307775457003246 89301009475897353) (.w4 376265422537164882 72553660715568570 330250564559898366 90996117153975450)) (.seq (.w4 300556324903652554 303785444517154074 374014610846460038 159958903798044834) (.seq (.w4 276201222084336062 130228565937432710 109283435075802426 62426080542002518) (.w4 49052432837710098 44832464533521026 251849737559539734 5277821175143482))))) (.seq (.seq (.seq (.w4 42292085762490462 159673451865254022 135886608596537790 303788944722568986) (.w4 374016710870762782 103484998578546846 121107789250627790 337850419255911726)) (.seq (.w4 102530427908327698 67485539133490926 65102360568989582 131389649038675410) (.w4 223988452339945050 135888816371345566 122237584744195866 276201183383495098))) (.seq (.seq (.w4 248157364179380358 123216961707114590 105070561719032086 203727090176691578) (.w4 365849856520692574 150664358529929534 357687842234765078 62420338304264451)) (.seq (.w4 98591350396888186 124913370816878279 32303237173805802 313777866062502950) (.seq (.w4 62700455947996322 104503806463642590 268035794451762066 44824905104295150) (.w4 289428382126775338 1356279776194 0 0))))))))
def a7 : List (Nat × Nat) := [(2600,990414902692160119541689622668),(2561,5172640920948884597380700454641803),(806,2843689418615738719352402200844051854889410686),(781,694218568987220495258550997848414383227067),(2158,596749366179329330616587640896),(2608,42207045773990335569058958577114537989),(1806,42207877436978820030572303941552832558),(462,33234229459792458446507639456884056069),(2624,12806765032030260837728670940986186254795342054916398678130719),(1457,42540184505253620392255307830048637028),(315,5289090866797901606846348302102939362511474515390488600198705670827628443877630119045048097494175107058654548396199163052037)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 195417990566839533 368664176806532958 365005684734232874 150664358332934302) (.w4 46095043016068886 15410856137763055 121389844256326834 333628431936328246)) (.seq (.w4 329257276108377262 150664358529929534 357687842234765078 78039519375697195) (.w4 166847545993530734 117588076426759134 79315150515014818 123219418490407446))) (.seq (.seq (.w4 70538413414750 251569770161963018 121107789250370534 365858373464696106) (.w4 221882814780607870 135886617139025474 303785598943045402 369411638435974346)) (.seq (.w4 127441487413449349 106896459809232730 62417447688145782 253683108880121870) (.w4 33857268288785910 81982359670688682 369369534959128270 223987421566412934)))) (.seq (.seq (.seq (.w4 159814189353609374 352199711539531930 231868527779058114 16540461640558518) (.w4 116324626043969838 119844433188037350 122937891971597562 345589735470339930)) (.seq (.w4 106892611411716082 62419006793124474 313777702875767646 128143985050586026) (.w4 254245788488638790 121530469914192006 352199711548974330 342775423792255426))) (.seq (.seq (.w4 221877385934346462 255513047473170358 156294751305272730 205413526230076766) (.w4 72553437373077442 376967267436398462 64672447472149646 377002872733502194)) (.seq (.w4 53269966233864633 62423744104039382 88457138830645710 17949575858325462) (.seq (.w4 365858240098665154 213993299147134207 89863731854513406 135608543754656206) (.w4 155174220023532758 48203433909489022 365858515063869190 76211869034546990)))))) (.seq (.seq (.seq (.seq (.w4 87332432825719247 62419006755113962 121532544538184326 88457138602182954) (.w4 106156974783662038 106896567066757302 82546245712545662 135602453616822131)) (.seq (.w4 107318337286376962 94788611874162706 135321730212760190 211214111450929374) (.w4 95079097841425829 62701456671705106 157984399931018226 87756268896589690))) (.seq (.seq (.w4 189082862215432510 232433685146439362 121107789227039566 155165780364437978) (.w4 149680437253442942 48206191232094370 374155489950629890 98588584173316230)) (.seq (.w4 135330298818791542 135891316034705630 231876426089965338 91690488726596059) (.w4 133772015890930730 365858240097757658 352199711548975494 377008306073178562)))) (.seq (.seq (.seq (.w4 375737798669969845 225957793583795633 69883449387723190 94085877966769414) (.w4 24843798121874390 187115969109230282 328555001759860134 330245522268300478)) (.seq (.w4 343057349714322134 200490716346911238 150664053416464538 155174245887845902) (.w4 71053799659682 135893184241539722 159816688863356698 357691402964765898))) (.seq (.seq (.w4 91690488726591135 159808451236666410 126983266981973782 276243670376849066) (.w4 129553898255617689 179511424569770966 62418628890528378 365858240284923590)) (.seq (.w4 115198232120856730 17949575816120618 365858240098009794 133491391291494999) (.seq (.w4 165161973260815850 109574324579012270 62419006768876706 106893397470676726) (.w4 203868351727340514 187115307687021458 155306685548005494 150664053463786746))))))) (.seq (.seq (.seq (.seq (.seq (.w4 155174245887845902 239042626163901054 159952302646697018 64534355524919738) (.w4 376968371519301402 231871783194528042 28641750767347638 43418505175826662)) (.seq (.w4 191195513740134106 109574324738271666 63264629987937442 124765696923600622) (.w4 107034143496276970 334187387559154214 314343934196908970 24840181840025286))) (.seq (.seq (.w4 253684801149273338 289427248298661438 155306144244630466 149539699868634438) (.w4 342770750791422110 8800828564379870 72058860274302 135893184241539722)) (.seq (.w4 115198511437124034 359665399707801246 121529340544223986 377011462807165090) (.w4 365011848039698125 300583692425697502 376969114301173177 254248489958975882)))) (.seq (.seq (.seq (.w4 352199711740864646 330916779710550466 157840273703905586 155167090340079814) (.w4 312905946074123490 16115501468421354 123219534686389426 365858240319395674)) (.seq (.w4 116042931900715322 106892289365839638 62982287646852846 229729974492013710) (.w4 123219534425555402 367258081564631554 135885754052061318 117175433171636674))) (.seq (.seq (.w4 156295063908092418 199220183579955538 367258047188764754 62982240194201658) (.w4 231312140559386350 325888978075329374 365853936564636162 352202335935342982)) (.seq (.w4 117173229856561598 235780423770905658 367960093966665998 127862295306249546) (.seq (.w4 305761026168137930 165300262516098894 155174246019174038 352199711606778246) (.w4 117173229958664642 330920232884837434 333625171951424042 329257276108377262)))))) (.seq (.seq (.seq (.seq (.w4 333664316487962938 357686828547383677 74949719906230655 74526631259218302) (.w4 355341982960274 251291778404000470 157840789107188926 367398728867063050)) (.seq (.w4 374014610846460038 149678882475287802 231869893623746326 254245848557096338) (.w4 127413824752657454 333626992972209062 135329035862739482 223994852018694346))) (.seq (.seq (.w4 352202335973484702 254251543514651070 124202717001851951 163892570037361146) (.w4 245948787692349330 117305179775372702 34693171925423086 223988452358426018)) (.seq (.w4 149819624191240350 11762998562066618 239042626173731454 159812299384367238) (.seq (.w4 156012275714267519 64671163160663582 109284921222040830 94366700090493950) (.w4 330250564559898366 124485824177707438 121537986312473090 231871783391537542))))) (.seq (.seq (.seq (.w4 118017551942099386 135891990240627970 357695465801721626 195416143932598719) (.w4 64530120608648754 133774781849872666 135886780549245062 74494149495165378)) (.seq (.w4 74946210987182738 370214956132541142 104501358540823374 333627547109756274) (.w4 375989032848787994 300404171390386510 117173904162495114 231874282866154554))) (.seq (.seq (.w4 159812299585818390 374014610846460038 352241664847324410 342776252566280169) (.w4 65840875982098986 303643512841375265 2604418780696170 119838441741820702)) (.seq (.w4 123921821735915086 79314781112964474 81568354698595218 133218214036179934) (.seq (.w4 318561209769200274 313777702875761850 105066653299451910 319977801670003222) (.w4 121530469914192006 223987816765400314 133923134171319498 339453722))))))))
def a8 : List (Nat × Nat) := [(2669,46040044895652285667224846287946424128912442490905),(667,42014784273443600518717471),(1962,33234472848707702266552726824704794629),(1173,5753864518022477413719814958802691504870817800),(2135,4056942486413887247535993780699183),(2370,348491517981153272732609062567083081416830),(2143,92718541356042852400655076657137279022),(2502,72845381613687662428414016),(467,23386713742020927044966267027730762076412236095534),(2589,4888570807741065876416583042596910)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 364485826468325493 2047052318707909 151368428191285254 176137568967794314) (.w4 236650088837874806 3167360171187402 123923471075443126 215268479075811890)) (.seq (.w4 114212537082776914 90285038265895910 121107797801635130 335316319572660614) (.w4 155174220185412754 115203798372126022 335353166378766074 155165836429954101))) (.seq (.seq (.w4 378235780841442506 106900170682338674 113789744759375614 14708096469902038) (.w4 121530470110275718 313679592938611962 125611775398188945 135882313646543886)) (.seq (.w4 236653748129176874 25131741531542082 164033247101780058 114215084082007490) (.w4 62418998171338766 333060001701897358 36391779755953434 313637377680934702)))) (.seq (.seq (.seq (.w4 365851033263738570 111960152185743286 104503385749392490 127299783467931662) (.w4 128848686330225362 134764058701532054 12989646809802910 638182896370062)) (.seq (.w4 123892887570554802 329261923272567294 114210376677002206 218920889319885986) (.w4 33706922958200754 333058975008489890 36391779755953354 216669475995717322))) (.seq (.seq (.w4 365851217825834298 98592474588882870 322220598261157246 189225386439019094) (.w4 262690179383891310 5277924408631690 163751729161113366 321803674015961638)) (.seq (.w4 123919828798735050 111678592286659926 121528777617640414 19776801942080714) (.seq (.w4 259312887515129990 216676528210513654 341080651134834703 62420200780276906) (.w4 127299783467931662 333060005814805194 365851033334517498 321382658844501942)))))) (.seq (.seq (.seq (.seq (.w4 119567661465276554 40186859310524342 151368555881398522 150773640455068694) (.w4 71595012069410 152630418201583438 60589280895271898 205129478652763158)) (.seq (.w4 321378201599543786 119567661233801970 365003734772681954 25131196064768943) (.w4 119988516496146522 164033247201141950 318566363963266510 119561231851392714))) (.seq (.seq (.w4 365851217813120250 34692240015953178 135856433376471174 11757947808848834) (.w4 217794061678084098 90287163975475122 34693172003671354 119567635474088354)) (.seq (.w4 128855403456958202 261675747924846750 352443088308514 305894049784467126) (.w4 115198206431927146 223987816573112030 365850882721775706 262832397600401542)))) (.seq (.seq (.seq (.w4 634544949232774 24137228724797446 50882728968655642 25125243143651898) (.w4 166815236066972086 34553563922368918 58764612477062762 223987816898691622)) (.seq (.w4 152915960805658334 289569699674622359 64249195462334158 36665712875080122) (.w4 86342451525784258 135886935014319226 25125303192853726 123929458126815322))) (.seq (.seq (.w4 313781126010965370 72552140276696934 343050327318792094 62983752033837918) (.w4 329266317222020846 119561236194206890 118012500819387642 313355748188949730)) (.seq (.w4 335316637401419006 364443658283197966 365853936545369822 357695740737300250) (.seq (.w4 110413449561548771 106896691673767134 113790324579961466 104219299432571698) (.w4 121530470109489122 118012500819387642 313355950177982018 364444461616800466))))))) (.seq (.seq (.seq (.seq (.seq (.w4 365853936545369822 357695740737300250 42998101087004643 150524002983674786) (.w4 217339126672330890 305056148951860814 22588442128359018 774139968292490)) (.seq (.w4 293649506063286278 371339412976504598 117026762879339758 371372080355673902) (.w4 260015879287541525 330947865673010626 114218833561718138 62982905877433422))) (.seq (.seq (.w4 365012754496947950 118011899726859590 122234440991446594 155173541596701386) (.w4 221879485957875830 359235194372558138 352199651618918138 169493169834764446)) (.seq (.w4 179936604746876566 162066706437970602 342073797862821214 82549106407839614) (.w4 121530469914184434 117026951854623946 121109425567105586 104535958579252114)))) (.seq (.seq (.seq (.w4 110415781751492373 104501366836888266 329260171121331538 359236074800877258) (.w4 342776385940824786 119561231899233870 223987816765400314 374020623585578718)) (.seq (.w4 357695448582793374 5419830298846735 179236653926394318 42862951254397550) (.w4 2327685443421310 121530469800935882 212272787544933066 127299031824664522))) (.seq (.seq (.w4 330242421311345638 104364761198431946 305755975510593270 117167474796732842) (.w4 357695491548187162 74242304636787915 330953753942755618 116321701233367594)) (.seq (.w4 313074608051129706 151504509657616846 150667871657597342 40470413952356514) (.seq (.w4 16114513446895618 155166965741978886 25127759962246470 333064519984680386) (.w4 365849877785152714 334155313950959750 187396933020094810 155313999926200786)))))) (.seq (.seq (.seq (.seq (.w4 102810708890029438 62419290454034182 155166656541828374 333058043171637194) (.w4 114456904853032138 200912340326091610 70162455059173930 335871946643547614)) (.seq (.w4 259312552758544466 342769728534421930 133915837003540598 221882814760292078) (.w4 365853936564769082 113194897432586630 114073539127085282 109847523160296418))) (.seq (.seq (.w4 98308844584249726 109883880057015218 379780406532186645 122515761128214214) (.w4 334323907248989346 330110286633438578 155308553941491942 105351362416807238)) (.seq (.w4 134337284982115130 357695491770882210 62701680252061923 274513249279221166) (.seq (.w4 119561235915810154 101122821085008398 31736567901363631 146581708468850774) (.w4 138419780397107346 139123446217117742 139686378991325214 140249307470434318))))) (.seq (.seq (.seq (.w4 140812235949543414 141375177313554842 142501034271510490 141656635111313354) (.w4 140952969143586782 140390027779576222 139827099300466682 139264170821357586)) (.seq (.w4 138560500558925858 138279047203983410 137856856065904714 137575393973833818) (.w4 147708402940842082 265927996315733822 496762497860762 148409002300608630))) (.seq (.seq (.w4 148552888095805230 136308795264274218 136167705735790978 148834130921197350) (.w4 364866089786478754 250872452246870806 183174357480575166 31878267377229418)) (.seq (.w4 138143214291976830 71989417983414222 189646804356368386 117730600627146026) (.seq (.w4 122516074785744002 192883977047182878 33849807949730886 80293170280340554) (.w4 15413914047286550 329961401626201106 74288010 0))))))))
def a9 : List (Nat × Nat) := [(2028,428782036155515353786095945985175788429338),(1468,10466099731270066617096612975157252),(2003,384641838715040222931567684612459436692078654948196359),(1576,8892258497764607230016),(780,347130055983326925483857482153800222965824),(1899,77077913317478269497761931),(566,3555775203885762963084847566496404523932286243552220804875433857854992400074427016000455132560975916877113208528987285070408905354867248483851083202158209932304518481219535824437565947098997568184334)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 97886193875093721 63546753509165774 116321537786578670 63405934420495418) (.w4 330110286633436906 109849705161629926 365006346188688186 119561235998773246)) (.seq (.w4 162485083384515966 143069009296036366 374013974948684110 357691098011733638) (.w4 95921370947424227 365006556594634818 365851059077448118 316450091719626751))) (.seq (.seq (.w4 371169599612326074 316452389507113118 189645726323510522 129693991527450414) (.w4 264944096521948446 122093200834364354 107181890396690006 81418602057894606)) (.seq (.w4 63261971426911586 123789124474963710 66086664023247618 104218530449266242) (.w4 328421428237503154 105346376175264950 306459980561850702 119561235998779526)))) (.seq (.seq (.seq (.w4 374021040280374654 98310098602233162 345451560888277154 306994189622381486) (.w4 182751427881666234 223987842439915654 62841210639682478 330103475064082138)) (.seq (.w4 374016646596202814 11440499350775966 116179902825176354 297735944207928558) (.w4 120546638937003346 14708448374101066 135322095199784498 104219045849274590))) (.seq (.seq (.w4 119565698383416006 33849283711011082 330103475064082138 131385216671617342) (.w4 357695465993480582 86772631000357855 262443824277032238 72165348391848565)) (.seq (.w4 287741645451364277 162201276032419202 36247855612631710 80857743905196206) (.seq (.w4 72131001618994546 55380616159239458 340662535889944582 119701969187836090) (.w4 94368224823284234 232009887934384070 99855732719291606 133772891853096878)))))) (.seq (.seq (.seq (.seq (.w4 106898770435318946 121530001694467474 155313892339422478 274230794973285062) (.w4 119565698383415166 190210265423089414 97889758909893294 105210315657774846)) (.seq (.w4 262451147161538198 6693708933435581 126171426766914678 118718365783097346) (.w4 117871213535109654 120271322893716238 99856127860739442 62841210639682442))) (.seq (.seq (.w4 98311021978525926 116185632203801014 155313892339422478 365856303005240006) (.w4 221875586113677702 206117569050814390 55525575714214102 372039557131339258)) (.seq (.w4 262407926927791942 108729813791346010 162627126393374478 329963123847007446) (.w4 120975010515062130 121530001717665654 192888388120546770 122514983792616614)))) (.seq (.seq (.seq (.w4 345444307740468626 129274218592806386 62419135620517526 365853872106971514) (.w4 69426775504660870 345267124274530414 261002227109794294 261147620445723890)) (.seq (.w4 36242783033295710 78041323271167390 120546638865962322 274230794973289762) (.w4 162485083320425438 122522414061784838 232009887819958142 81423472546614486))) (.seq (.seq (.w4 62700662097250046 338406553041962738 192884320644303762 105204921401149166) (.w4 133772015697726186 155313892358694050 345444308004053222 365853872093728406)) (.seq (.w4 84344601377974662 205689890281687218 103521508798434542 182752608790581610) (.seq (.w4 127860457003884466 129274218620849482 338407029616478894 62422962416977790) (.w4 98308346215604602 33849283711011722 330103475064082138 374016646596202814))))))) (.seq (.seq (.seq (.seq (.seq (.w4 84558962128791710 218495751710507789 49618745823402306 239751261403414542) (.w4 13582054779722578 70375212385830 149819650139036438 121108553768702266)) (.seq (.w4 62419212976465062 246326677089755514 151646286579570402 237916730648629450) (.w4 169803338108180294 103516148716349774 96197743448754410 72554915051015538))) (.seq (.seq (.w4 135604218885900014 331086859117464458 162624102736530450 90431977502608698) (.w4 296324690903500718 218463085568659978 58196633126503238 178671298942144002)) (.seq (.w4 55381440942772642 211241561425242 346573510427869186 150523341875784046) (.w4 119701969186394254 70021640260619634 62420110696058638 365003709100532090)))) (.seq (.seq (.seq (.w4 365851046033162678 493003507083190 263109046137323886 117871205195260290) (.w4 157419689037730522 116182114676706658 100419997016719798 329544970173226610)) (.seq (.w4 92959956561628866 120971531426531850 69176558156972994 332495488163973446) (.w4 99434297651304898 329961100953455302 115617768740947702 121107789211176346))) (.seq (.seq (.w4 338405208512333554 365011719410622842 119700942661816638 129271512756982282) (.w4 341783926193064218 345444307872713646 365853872093728406 217061594790308230)) (.seq (.w4 98308784504770850 263080176230534062 14710609004531866 122515245799349559) (.seq (.w4 156573434625984238 119566780834188518 105204272691744126 274933609607038806) (.w4 258327634984370898 62419144212157150 365005809323542270 66079250930666822)))))) (.seq (.seq (.seq (.seq (.w4 223987842342262946 107000863109622150 104224247104997110 61717527003079806) (.w4 120546462942301594 155307720391594722 162625820777450822 81983532020468458)) (.seq (.w4 105211702963277146 135752446547925214 374021040278414938 52285710107710179) (.w4 42856173946477554 56794209103351010 166989177070232310 52283979092395654))) (.seq (.seq (.w4 67773469502800310 102671697979311870 120551689977144830 117025195418789386) (.w4 372465845330318050 345444307944933206 105203774682369370 365006805780991638)) (.seq (.w4 223987421533114686 162625821012600990 363992872428050594 334325174290290662) (.seq (.w4 330101696734496510 155308553877529782 115196836208512382 275360713966069686) (.w4 33706922846129438 123219534477853110 378384288879544054 365006681454487934))))) (.seq (.seq (.seq (.w4 98308844431812766 200203025682107738 173883050229829262 9640589056483402) (.w4 116321524964724142 107175083004207694 115196836228434654 34692239797849434)) (.seq (.w4 107077183604723214 308999461558226097 337737873712419342 215261461026638813) (.w4 2325804362442650 130675052153864562 135886909205849470 774415010038162))) (.seq (.seq (.w4 110134487298277378 102678028764122002 34693171811256062 155314957515686306) (.w4 98310098564091206 101123555522710730 267342024017783162 328801224664222230)) (.seq (.w4 166847614798989710 192356671058548058 209769391804842625 71963446190582) (.seq (.w4 217379077420679746 135886935118254258 118151632003209034 33851019167468926) (.w4 166882992527576706 0 0 0))))))))
def a10 : List (Nat × Nat) := [(2248,1029930549798360023457604280290260256348000961203615629317),(748,596749063763370957427461062702),(512,9086997404721878132948347034640448),(1542,40047496580521742507804374010799677486),(371,384642205339330762520703071357624673466307191794679850),(2454,628946385301670845771525128238),(645,9408924958915279986826),(2654,180359352312603457168335481542972434962149029947228191),(2399,347128062039960820520423999843182648451211),(760,2843673081406181586240480208608268299818246190),(1366,206535732475263925196279664924854195165591253946485927180516958272),(1490,28581322843782984221672692555903516677),(1185,43158712820635778919083043236757320037080939229441673694309015256530606011841085746673434833625725399146829823814689028923596814)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 128152884293609605 327147991909993382 274510461869165802 328695537291168478) (.w4 63264552682720314 120262157448455398 107033018208815930 155308781443419786)) (.seq (.w4 267342023988284138 221883192487512598 192327352548829110 60588172889656522) (.w4 33852028294468850 214839586842185866 53270653439909874 29204349590765582))) (.seq (.seq (.w4 162207636930102918 305058532611391510 332494199740635886 25407066057019022) (.w4 98308788626200394 121256485247323538 62983296716842066 155308781540936550)) (.seq (.w4 25449465902465462 52290610501060229 33852023860435918 217203276964893126) (.w4 242571087781627526 25407263588295914 119137052120786070 116321524998411610)))) (.seq (.seq (.seq (.w4 97886193864875642 102390222951483118 110137115838843750 108582462019800462) (.w4 84656491999333378 130676688557246786 100418356442113254 128152884237895470)) (.seq (.w4 120263269982604938 121530469914192006 119708648062523614 104922797755011594) (.w4 345442937659395274 373633763077327794 2329987813544981 365006539404017938))) (.seq (.seq (.w4 256248252562607710 293759548630568569 180958115515793706 46655703657681957) (.w4 180925444002611202 337286726123720078 155314321934978282 162625820777450822)) (.seq (.w4 121107553037912810 99151491441167250 328413950645308126 107066514716561722) (.seq (.w4 116049443110986529 293765707485746754 160240958521803050 107034538881126166) (.w4 332355583920243650 256216168876417594 120964341834785566 106753145271422558)))))) (.seq (.seq (.seq (.seq (.w4 107178166725186818 341219962574278274 104219131728956986 328421359518032394) (.w4 116041003696989338 345443367173556758 119561231899233202 374021040280374654)) (.seq (.w4 221875650578156874 344181686383971251 134337924901832538 95210853393205994) (.w4 190213340590711014 341783011342617406 131383489916766490 130819071078111454))) (.seq (.seq (.w4 63546469028571062 293933605333309798 115203948667414914 105346002360011686) (.w4 221875650775165086 160229632938904499 178953139077454870 212405505171374)) (.seq (.w4 34693172064625498 283237702280875746 121530470109482394 374013974962051294) (.w4 155310589723479410 365856453389386146 176141361467923535 11752265357268998)))) (.seq (.seq (.seq (.w4 336010755707965158 66787555441846674 164596128402443550 296607884046181662) (.w4 127159479691185430 99856419912091862 300687565977494934 121107789255609578)) (.seq (.w4 296332855898605306 119561235998779526 98310094267420030 104929149958294810) (.w4 134337018658753882 221881805455698310 151933838047029174 255093047807639554))) (.seq (.seq (.w4 2326315615850954 34693171982438554 306467020009832866 345131291862044390) (.w4 110409326415646966 19774727682854334 311525469287812154 70730730522741530)) (.seq (.w4 134200979835259686 155314957511892850 162485083289095494 306459095786656270) (.seq (.w4 134337018658753882 221881805455698310 274933609686211662 123790159461551846) (.w4 97891300545597722 365012707041281790 98310098562257214 120271597800328114))))))) (.seq (.seq (.seq (.seq (.seq (.w4 306456329955248814 253017590986123422 189223543888090985 305479692976195318) (.w4 98308844431812990 110130265155505062 379508204513691951 52989633669042974)) (.seq (.w4 250592901279845822 174589001375355338 82687369692382470 242570327572414798) (.w4 127156769788726642 119700942661822598 134343285024558362 299985626819668358))) (.seq (.seq (.w4 255129666881788066 25126531633981009 36391122722819138 133070656176849458) (.w4 100003492479309038 100418356472121094 299989737000208174 119700882565572742)) (.seq (.w4 105345611515499018 101122821105459718 221883815507988202 273664048531414095) (.w4 296608352172576050 122520627250004034 103517566027107606 79589577276593746)))) (.seq (.seq (.seq (.w4 123781668384607206 104219471000045310 330110286633438578 119561236194205926) (.w4 118011384132078974 120263385983159218 374013974944746158 357692107194968222)) (.seq (.w4 134063403499431483 123787329168812070 25127871701129118 48204383166860574) (.w4 106890807490577590 74429754181502 120403985872127726 372613472140599890))) (.seq (.seq (.w4 121107789255611974 344317806810040146 120263119503957070 223987421533120646) (.w4 306459095768304970 365858514980375462 190351598955239586 256499537983509102)) (.seq (.w4 206538051742141790 32162242287440162 14708096186785714 121530469914185246) (.seq (.w4 98310098562390238 63264441206246682 107174584622975746 328413950645308210) (.w4 36391779755954698 341222101507187022 134337134840318866 254950695665084806)))))) (.seq (.seq (.seq (.seq (.w4 135850742552402082 15411521846972874 118019523098905666 123814915970376198) (.w4 238484954830808177 71663721717678 238518507109423854 41448549818375617)) (.seq (.w4 33003952484581394 10522925478773034 200347724015935365 40181306882329886) (.w4 70392480596606 10492345542711930 116462262651915618 100701768201080254))) (.seq (.seq (.w4 127158294443134302 121530470048924682 118011384132081886 116040999166878214) (.w4 99010745155652302 133067898834199670 104929858626856418 155173172285738730)) (.seq (.w4 365013841023671374 65945977032510386 329687657587740358 155174245804350542) (.seq (.w4 134375888114755974 126179406903453857 285350719025386426 318418573886031198) (.w4 192887219748146958 119560050520168422 104219110273256830 107173665467336430))))) (.seq (.seq (.seq (.w4 379085467997243134 34698626446066950 330102972593409810 374013974935179582) (.w4 357695491629197446 297734943533864299 300267028620838754 119560579077316758)) (.seq (.w4 120263398692555498 66642372666657454 95351566122289886 14716110644774638) (.w4 45258241536233050 135748143085194802 155313892343359862 221876750023075998))) (.seq (.seq (.w4 103488808214538630 296612969382350222 118853412392861970 127860457027217942) (.w4 118012036966983814 104219806036069298 103938580286476038 296324699493697750)) (.seq (.w4 330102972593409810 134336705377276222 379122525264877730 246510234217154089) (.seq (.w4 42856066471107226 373310326063563434 365851230704831702 132902767193948874) (.w4 118856444640040842 126173475772864395 260145178 0))))))))
def a11 : List (Nat × Nat) := [(1366,1718903135763328550835127080703772814821970069975061633475903147450432),(1205,170158963467119086172501902469813862776837),(2362,97919272747222219909014302985499248451633631501206887778266488836),(1216,593492993420925656682659164672260028399662),(1285,89688435546679730972367340624568360872942715683262023608532287495),(748,8892253991414320857134),(1694,11249902806077105422754930741460583175856149968141625845866512),(74,18452852112172901375903260465373838465649363640330),(954,8892253991415663919168),(2693,4888602994182087296316930197110848),(2652,866192788325229611492889993526458955275982676731750056579190277373956),(1506,40376815266222008040316952689245773642625779621919),(1984,2525742736809794298386092280034518827289217164136587337737)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 70530065563789 3170164950769242 217201653461093842 59608088240265926) (.w4 774788523689558 170363414722969602 130261069038945238 373169077821707522)) (.seq (.w4 157558777272017134 190210261119996282 189644235860673226 338547092813848930) (.w4 107174026313017878 88034470890244830 129269305400035350 121107789250498310))) (.seq (.seq (.w4 296332855662544634 223987361436870790 98308788834216094 120264283444022554) (.w4 379122525123185326 116178893283073093 378095061653196506 365006818897892794)) (.seq (.w4 200484222336830386 328695537291168882 14711807236182542 374016710870765106) (.w4 285356202643269790 318418573886031198 115624722360111258 135320475998817690)))) (.seq (.seq (.seq (.w4 285356202578906674 318418573886031198 45248986120261786 326161871687688267) (.w4 166706207244756126 309279506337044398 340375950019602362 82544527819741350)) (.seq (.w4 121530469878007594 120263183985610058 94652796485438126 62983296749602694) (.w4 62420411220298598 102529173775780702 127864747818689662 95879594836297710))) (.seq (.seq (.w4 95948231533731462 309279506387504909 121530469836067354 223987842440564042) (.w4 82549312350391270 126174158440564462 65233795277195390 328695537291167622)) (.seq (.w4 222052371295834638 157141242029476545 36380935265001574 126177933732151858) (.seq (.w4 64530129310255230 34693171800903122 365006578041039362 105345611455597894) (.w4 379079360607227626 374013820440350470 62982996072016030 221877613533006694)))))) (.seq (.seq (.seq (.seq (.w4 60596157407138110 36662663331124138 82968724501496702 135606873083814278) (.w4 115619070143957954 117308779097296154 357687940940762626 86625807552121787)) (.seq (.w4 87196385328833182 163329083222986006 223987842440039802 328695537291168386) (.w4 64678859695395342 88460282799787794 365850899901648618 122100910244047238))) (.seq (.seq (.w4 243970237807759907 150667102988735294 25126205213708470 206535487686482875) (.w4 82971219942642042 263816057646026434 204851564234215190 75927971627863554)) (.seq (.w4 325323541344488710 365006758498342906 105345010179969338 223987842436631898) (.seq (.w4 62983013270751254 78885318644665190 95211288232134382 155308781540936562) (.w4 327146449996549374 134345484076123950 357695740871383202 360644794017811315))))) (.seq (.seq (.seq (.w4 103093837338584370 64671940424313350 62983073421535746 155314957703908198) (.w4 134337147528090126 379083195990609242 378419086931201626 379469426386079505)) (.seq (.w4 95916397272827710 110551721927185850 105346968685062278 223987842440564458) (.w4 104641503356201350 2331081791740066 33706922878900066 14710441354527282))) (.seq (.seq (.w4 119700942661822598 116044830254500786 365858515063869190 121112011105960270) (.w4 79455268360129882 25126531660423319 124485677866483802 293512114349877774)) (.seq (.w4 63544898087226014 189647908145531598 127861981801818630 242561063332809798) (.seq (.w4 129278930186734494 223987361632161542 118012037203962014 96197743465532338) (.w4 242537425254684834 305897593132222138 54927468114811754 55526443327357462))))))) (.seq (.seq (.seq (.seq (.seq (.w4 151649233079697414 312368738889306330 82264367041679058 313780099484159366) (.w4 159533994077914130 121249072244526870 127018648004528910 128564165934910118)) (.seq (.w4 365006754245184954 365853936533310790 120263398733974858 115196836303670498) (.w4 103234218419227266 62701860429956846 134337418288892770 154461384295648058))) (.seq (.seq (.w4 97891300628310522 162632198786320126 96205620402000190 254632430970939926) (.w4 14716870798147858 365858240096308686 11757947762809927 256359981501194350)) (.seq (.w4 14708448374103986 19777158655184290 9686841353634826 110413221950983957) (.w4 365858240214532370 60595105024937242 33848132614559802 254668610610597414)))) (.seq (.seq (.seq (.w4 36384242410662022 82269048559010203 216947828410876650 203586039125970230) (.w4 214952406222958 22456780065151058 160093782984294650 236657493467136002)) (.seq (.w4 118012178603901642 308991378417847498 365003279617559726 327147991905272842) (.w4 14428657108323726 65236527046527842 223987365685300458 120263832487536798))) (.seq (.seq (.w4 98308123021611302 102669919846083094 96198812938740862 357691098023398202) (.w4 346849389056008783 260832336453898890 61724742656925650 212902869700042)) (.seq (.w4 24849699653883938 160238381674859946 365857686053130674 33848476216921470) (.seq (.w4 199891170239391878 82264852366952154 123499914408039730 217511500020908778) (.w4 23151318982657218 365851694602715774 217556111654456522 61724742686939985)))))) (.seq (.seq (.seq (.seq (.w4 150387778778533322 123075691919376874 160093783170946618 89020226126155542) (.w4 117305102701239690 104923338913947606 72834538714500298 62419169988512742)) (.seq (.w4 117024331834919774 99575499200204150 154048719447984934 119700448737560382) (.w4 119560205402839262 97891300628696410 62983073671351018 155308781540936550))) (.seq (.seq (.w4 221884197505927854 102538399552308162 152775433556495199 365012105745599554) (.w4 118012036966983838 65235375755168690 102669919844245114 98309875264070782)) (.seq (.w4 221884218976184834 60594894622133090 4685619377542702 633496978530230) (.seq (.w4 167024777863955086 58763276742365373 264375374043874422 33848132756639510) (.w4 122099200874843590 100426181685742966 121530469803426202 119708648062523614))))) (.seq (.seq (.seq (.w4 101123087468137818 154461384295648022 97891300628310522 162632198786320126) (.w4 96205620402000190 102527863916407318 297413938672904326 218221466481657254)) (.seq (.w4 126313276633055690 365003442732738718 176139600394098747 217404920221599366) (.w4 318987343537966673 219768904654589506 23997049836346714 159530828778504194))) (.seq (.seq (.w4 121249072297611030 218216540458781454 299704233138127562 102527863723200086) (.w4 65236539722770938 97886408772750570 328695537291168534 121530469914192006)) (.seq (.w4 119708648062523614 120263398674207246 104931366171380398 116080014889388858) (.seq (.w4 65235087986468841 104922797716740070 63264551716752586 100418356472122126) (.w4 60787942 0 0 0))))))))
def a12 : List (Nat × Nat) := [(2693,596753295188243078163687620672),(681,23097871968150941006928536693073223697),(1774,1918060110488135101441305011474764929876213765),(1390,691495977460816123018629289083980183732296),(2085,81424382987725986463166283563006386315),(2688,628946385818202213227632508992),(1085,196025741218428705894840782246219633246213),(1809,103676932133765518338846735251979957048005012195613948819865329678),(2464,1204346420783442602470209872323318798281195525),(1419,1275154532334917497601342960908407524649937574299378524174),(1186,882801249754849679645201133302107785380081733892757848069),(1544,702363576986972517565155919652366772944900),(824,596757829176598000479199543360),(1529,5172611207062694700485077271453835),(463,2787921218908558920674499831700530679310286861)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 95912750846250521 123638353822024394 133352693953924822 365853936531482758) (.w4 110133202917068106 155306754107319678 121112011105960086 101123426784316762)) (.seq (.w4 221876750291511810 203158045713802623 179097428550682358 124344631474201066) (.w4 96199031943793990 215261349348445386 45252644435888954 254668232817574306))) (.seq (.seq (.w4 99966574035282078 70730730556557062 120263832434576166 254675889456777902) (.w4 223987421533113798 96197288185374878 121112011105960270 337703703055371610)) (.seq (.w4 101123426686404570 254706440920050178 25133068591763221 121530469803433030) (.w4 121113918072095422 19785185720339682 254702884674020734 33707120258257937)))) (.seq (.seq (.seq (.w4 126321042046255170 337700206817385542 110134487014250470 378375823485373810) (.w4 223987361632168470 134337147624827038 274658306692975962 16115501381000838)) (.seq (.w4 133781271394975810 25125337602140318 89022445661956230 170362757774904834) (.w4 181484730179456630 22448855660560526 124483075228369046 196156446000490654))) (.seq (.seq (.w4 262130201344280213 49193514028178074 196117692192982142 124483075228376702) (.w4 177229668662061214 22452742555636458 4750656884637846 217236312702518933)) (.seq (.w4 188806652949503350 71101081919750 126177835040702598 116184781689651346) (.seq (.w4 157001754440305918 373168609436307842 118853412390510830 116323333047657838) (.w4 79591192338043734 103937605211458534 62981956974610454 63124459443784606)))))) (.seq (.seq (.seq (.seq (.w4 296332855662544634 119561236194994310 98310094267427206 300407104616599274) (.w4 101263837764586754 330145879175539222 135882047192243841 34693171967628150)) (.seq (.w4 74943479319953474 198938412058217734 133774403692206090 373872271092287230) (.w4 155314983507534974 162625821012593990 300407839069113066 65938728187399426))) (.seq (.seq (.w4 216571378907817126 293512114434024709 95493403160284342 97745177165891342) (.w4 365853708884320418 96198173185478970 96239331861797026 86771329590823529)) (.seq (.w4 32443966082582818 73820869349939526 356140064791401198 40470671779761942) (.w4 122099995340243870 16119959572643842 99855509391606718 62983928040196738)))) (.seq (.seq (.seq (.w4 116183570553703890 343472973622872998 365857132223997442 119708647833145662) (.w4 120264283437470222 101264224310862170 330101950250026834 96194676844472854)) (.seq (.w4 197914265277507718 64565292102387810 135850222623204613 25127017171721866) (.w4 110131227249935298 98870145113065258 62700455939474046 97745164313886722))) (.seq (.seq (.w4 121113579042839278 65938448923035622 120271752388355238 119561231900027014) (.w4 221876303610187134 363712423975521202 104219110274963106 99010745155658906)) (.seq (.w4 203898394939040886 330666502337400273 311953388905533754 290276513909638446) (.seq (.w4 11189062117560778 778202981795462 242570370664300546 15422297702466250) (.w4 200206359423785711 47784515653536982 182326242999469546 43840326974112726))))))) (.seq (.seq (.seq (.seq (.seq (.w4 82965597662545266 211129855184162 5981513095253698 36667057227628698) (.w4 236657622474493242 365003442840604834 365851230605082714 130256284418087495)) (.seq (.w4 19353198002508618 173780280371515154 27092801885247789 633329441112858) (.w4 34557682728634002 132929089860999234 273386206854190726 153198058211967730))) (.seq (.seq (.w4 236654233688412422 120408323805086998 337281533649030542 176982105476894258) (.w4 3178136226957522 135323040105703766 162625820775616830 200483492180069098)) (.seq (.w4 88034324829643958 99010745155652490 25126600355685494 223987812453656674) (.w4 379086485943028638 105353175149779106 55663421821790342 135885771114224594)))) (.seq (.seq (.seq (.w4 242596342331546350 305901020563046557 21045409828540602 52715812423669790) (.w4 19353202092736894 180214940263972870 160237101730962738 151372503964127670)) (.seq (.w4 378517553229009106 3178136226958874 120967794818223714 115199632458454274) (.w4 365013776415926614 119708647834979654 104219806044588778 330668847378795422))) (.seq (.seq (.w4 328413950645308390 379082646296531258 365853936626765546 275076100562135383) (.w4 22449190859771670 123082546396332582 196545677424397678 124483418806621862)) (.seq (.w4 374013584119893414 121114699846978890 62427137143933842 99010745155652342) (.seq (.w4 203863210566952054 223990483858565654 365014038403950750 378523693824576434) (.w4 378238302938539378 365006805780997478 98310098799235390 96338506906536882)))))) (.seq (.seq (.seq (.seq (.w4 63271562074065810 62983408416918274 162486165813529342 221876750291506850) (.w4 372324652884629726 14008621116394230 328270211037201686 153338082758558242)) (.seq (.w4 159530828832248590 22449190859771670 36388253569450534 200484200881399966) (.w4 312337790627152434 374436234816458930 22730674426389167 265118841698713610))) (.seq (.seq (.w4 245246624805228117 180224157102050822 160238025148931378 312374945102111038) (.w4 120969989701439030 97886438764909826 372321628978873034 223987421533120646)) (.seq (.w4 98308788834216094 121114699880532914 107181658440928146 379086447283472126) (.seq (.w4 372362980983378234 132900147033612265 202741021449591318 198798696707070018) (.w4 122516121858807474 130255056057472926 23432811193901034 8938305996528858))))) (.seq (.seq (.seq (.w4 265370088603325282 135882051456140414 274653832346927106 34693172000920438) (.w4 337281292935037386 79449857732316946 133781301406799618 162625820775616830)) (.seq (.w4 104219050145024746 99151491441167262 99010745155652038 117173126814835830) (.w4 337984877207293210 365853936545240738 120552797872138630 330674091288241718))) (.seq (.seq (.w4 65982266367611194 374443252783713909 89019336112187526 181905490961438786) (.w4 59610154007331842 70392676029430 103513107754193186 135606683958052434)) (.seq (.w4 212728452544537902 117729419593850122 119567923259450934 330665729036979582) (.seq (.w4 104641503105191282 94648986782344346 110833849523702666 155173103310145278) (.w4 118011959825994250 372331339923915466 93951650 0))))))))
def a13 : List (Nat × Nat) := [(502,619042865614662689715985293451),(2395,227092385421764687638609468788225817565535490069133367672045953041),(33,386132753318089767588327197312124598463074049126940684),(458,990424876846811391879984324747),(782,84747736965585955063167100641369907326),(2693,8892317044559763046464),(1448,72846045755024961634312337),(2584,323988029956686934972539189904480055803920),(2173,1873458615438654145751610875282925646759706629),(2219,128718378390482358429697588124775155505634389159919657),(1883,15713016016367997440450498269620392420825220063237),(2645,8892253991414321627200),(2042,387950479511296625812282831697800031707148),(468,8892253991414320857146),(716,99152899481403503124071715438030267623600761768757663365473845253)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 221876750291503921 118864223132391646 105353149093052978 130260570918390579) (.w4 283245746805870130 107174790787828458 162491452704622334 299422607915163994)) (.seq (.w4 330665806361468554 329681262403195194 372331339923915466 221876750291506850) (.w4 65936117078104286 374013584106662022 23152538808126207 33849103427770398))) (.seq (.seq (.w4 150388024411098898 100842557346619018 124483075163357746 372324601284076934) (.w4 329687657610811042 105345611489159702 374016646431707658 155174246019176670)) (.seq (.w4 153903656049020286 184728126209337586 63546117872094590 122516989544695562) (.w4 62841210648336218 340795830220824806 45954473022787766 361910210824218550)))) (.seq (.seq (.seq (.w4 361946375318743198 368849027612350097 60201558051456685 282956356221079105) (.w4 128004686411798310 115476945413410374 236372208871221490 184728126444735862)) (.seq (.w4 353701631298290 51721029158240894 159674121887357598 81420277111531678) (.w4 63404177777690470 25267385091165530 210335915456010462 62983296933760286))) (.seq (.seq (.w4 150664075027875578 60587756242053046 371899270556622938 35967535903477234) (.w4 123923290660346706 149678912473731350 119561236194988182 120262084380790142)) (.seq (.w4 365009511513525610 297593024948276634 296324699493698534 70871282338211766) (.seq (.w4 237076025143135790 35967153515337954 159957254442386878 152637449156890842) (.w4 45954472994476474 173460803725072611 250446992799506714 70871162097340858)))))) (.seq (.seq (.seq (.seq (.w4 298437742044317818 133634216156928226 20482598225120854 155174246019174642) (.w4 62423911637389630 120262110151378666 210335915287712882 157847265969512730)) (.seq (.w4 63404177777693238 98592247883042166 121528738956381158 150241845126928611) (.w4 15559135369564422 159667777906610830 149992380670484762 126315621749040185))) (.seq (.seq (.w4 129137913574265890 365006359123660358 322335301738244254 135187465114552286) (.w4 209069617144466990 119561235998779550 59748880487124314 128989715829293946)) (.seq (.w4 115481910437811234 285917353845919318 22730794782890578 13723711193547874) (.w4 247212817852465154 333340441429481698 361915550285763714 119567661274042818)))) (.seq (.seq (.seq (.w4 63122694173165294 63404177777690502 120828139684433242 223994851735831246) (.w4 122515692489217138 107180679200970586 153905486628718334 219065409645553590)) (.seq (.w4 220205129077190 152631522165856434 77625321494611 319555812803551982) (.w4 128846268293383458 304495040764553374 115479217663844102 14995227972669166))) (.seq (.seq (.w4 298437956601581042 194153208580998142 319970461614542442 210335915259406590) (.w4 365006281698116214 121530469914192030 107173497963747550 120269226911794942)) (.seq (.w4 153942543825177962 15558224974391089 124031645091432150 299562928804533570) (.seq (.w4 296324699493698534 341925852545525686 67776368605597230 357693369767233278) (.w4 122940121106000199 53843434657484346 195132946420662478 45389311021219846))))))) (.seq (.seq (.seq (.seq (.seq (.w4 71685191697498 239747889924604878 243836132076627414 119567661465276858) (.w4 62841210648336606 150527825616380134 22418401399607482 371906658008106682)) (.seq (.w4 35963361157648118 246085341983348110 195142292328222286 365007222412611770) (.w4 223987421533120670 296324699493698534 357693408475942234 53692565464585643))) (.seq (.seq (.w4 70388084048074 15559736697881962 3589903374553742 38886976570597658) (.w4 371762046298686326 187677287130405054 365003872237463446 35960496412626246)) (.seq (.w4 348395761988606174 135463571424220274 124344077271239890 62841210648333970) (.w4 365858368952279270 17249229724166070 88601088778109814 371761973399588150)))) (.seq (.seq (.seq (.w4 26530861524133794 115479243141087234 133632751502691738 365006801481436818) (.w4 296324699493698534 35963064840954138 250450605061899562 119560166556111090)) (.seq (.w4 223988409445975486 301435431685136650 34271453215134529 365010920583143798) (.w4 51730108825934046 365851973762227150 119561193086324058 34274871168706486))) (.seq (.seq (.w4 121251765167000986 122940039457871246 365007334222270010 107178432934389918) (.w4 120269226911794942 153902398765863302 352907435318159286 39197269569644462)) (.seq (.w4 13581389043531778 243686967586260474 135435418917471230 115482344104199030) (.seq (.w4 64816032329174426 100137229256559926 124345576365166126 62423911637126914) (.w4 62841210648332010 297600687010554086 284758469877901470 70872056629101430)))))) (.seq (.seq (.seq (.seq (.w4 124908470231043282 82405796020817422 119558371437250846 123083663202623391) (.w4 81841905413859082 124063869228354974 199365069963726254 280845358236631466)) (.seq (.w4 371759121372353562 352909884445239550 365003773417039670 223987361436870814) (.w4 107173820087207694 157846136302667518 45393795115720986 13588587182360198))) (.seq (.seq (.w4 353589852045318 120826803951311730 173425156559675658 121249085019069978) (.w4 194153208685071958 45391750676810014 365007548838912374 107178432934389918)) (.seq (.w4 120269226911794942 153902398765863302 70870951763093430 134481415488212466) (.seq (.w4 117305141087243618 291402598386049914 39340992194085170 220205120815490) (.w4 56231346281453322 66642316802852742 120269226911794942 34273510490574538))))) (.seq (.seq (.seq (.w4 357695465993473782 15559359028697203 207553708428559650 39201770694448249) (.w4 52429303834775983 71869884340890 34276298084127150 134759845360111002)) (.seq (.w4 191474450467460210 128848179290379662 195141725575122370 119567661465276694) (.w4 62983296865209726 164033213003663098 153942543825177962 207385796583689725))) (.seq (.seq (.w4 221029767127174 366137387308744706 298152985411911970 184728126209334174) (.w4 210343220969540338 119561236194987294 107173497963744638 63546117819533054)) (.seq (.w4 157840763516028682 365003696381432374 46518621340369894 640432578209718) (.seq (.w4 239608393617313066 124345576067113322 150805319390266550 40182024275958178) (.w4 10212279031235198 195141626511687782 119567661168666790 366165682412653886))))))))
def a14 : List (Nat × Nat) := [(1591,1085480223561318464),(2657,1477498575118185801125362291209883932971479910025502498821),(2571,2442212025974970397008138017293372061020176400),(427,7748509380825207325289987543932959),(1232,188590163143848959493224860536506037190352543582363652),(1065,144819467841734678607982169537074467936606824061524168886064504836),(1556,12756615577603501495390149721759940886400205361428072562368516),(2623,344405803003109457320155348942472853438480),(1919,26254829055147880482205658615279509508),(2507,4215055922081826415550257532878739192775172110),(1131,25913420883816648845078508725848649747318190103608136132976644),(1093,23204026030546091968594804105012901348694924050448),(2601,37390436621888744924166430682496224411069251158255959601869190439494870114727813024561616794524188678)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 157846136585127673 33428780861427050 223988409296955526 366174676136825274) (.w4 173458956685483449 61439329252345414 194153208609443190 159677854015884710)) (.seq (.w4 62983296767961246 157840763516028666 365003696381431146 357691162238845926) (.w4 248940812276115623 76360522381203593 134485392618229282 306747107612627750))) (.seq (.seq (.w4 160088895374951326 248903347368826382 156290855624448178 191476361657520482) (.w4 319970461614544270 118853829003520166 155174246019174678 62423911637126470)) (.seq (.w4 107173631112709866 120269226911794942 132896071333126410 117868104120475498) (.w4 22456737090964994 25262381428572410 150523341815883222 155314957536923806)))) (.seq (.seq (.seq (.w4 66641685432829678 120269226911794942 129271500057678390 135290756118816926) (.w4 308015080850001106 365007334264740814 122516856364804254 282988362273464602)) (.seq (.w4 58759647517152293 247205400443946102 132898734028430078 218498573504161558) (.w4 130253316586538066 346996912689324322 224274901040437958 119561236194201306))) (.seq (.seq (.w4 192601153395428670 120262092970986146 159952100555821446 135748143253360378) (.w4 122517827029243278 365850899954734938 62841210648338698 12849141249679590)) (.seq (.w4 76748932580638 218757975441794 272257287554531618 224266255219892506) (.seq (.w4 121250115975187866 191475859315035922 129272255843734926 153900560365063634) (.w4 223987361632954502 296324699493698534 357693408475942234 214705941378404631)))))) (.seq (.seq (.seq (.seq (.w4 301118029087968542 121537986302249714 107174082088999134 102951390493477078) (.w4 157846136303191822 229161741728813622 107879028004028890 111117892905408442)) (.seq (.w4 365006307476186382 72836389864810654 117165876817366130 239747623526006990) (.w4 43033547340845238 184165554404398793 118149892694019490 362752188605732066))) (.seq (.seq (.w4 369230725722736618 365858240074550050 62705386615935294 62983296724436722) (.w4 78885722367395578 63546117819008750 164315834736641802 149678882545799730)) (.seq (.w4 340795830210855162 352181064372410 159671274229925066 357688877282037082) (.w4 124350760166659471 107174082361890190 296324699493697750 194193465494802822)))) (.seq (.seq (.seq (.w4 298445258261204617 238342697046575858 236372286147333398 61433466482663086) (.w4 22449422722335694 150666922632609794 155174246019174582 102107532648976702)) (.seq (.w4 62420110538508030 63122694207506154 357693408475422950 131097921774196235) (.w4 129409162087440190 118151636295552206 333343293405857494 365006681203747070))) (.seq (.seq (.w4 119278730196756638 63546117828843742 98591616529925898 107174026333593966) (.w4 296324699493697802 74810128204539830 208084373042564622 298437544317363998)) (.seq (.w4 118158065915209190 119561235998779550 72833585165831550 62841210648333142) (.seq (.w4 62278243507832734 157839019542252290 365003721987918578 17244320865163486) (.w4 219623915365144974 121954241424068110 115760164043030990 365858240089759046))))))) (.seq (.seq (.seq (.seq (.seq (.w4 72838485775420798 350475068505132254 130959757057393526 283095972650618078) (.w4 121247100853490818 352344576513612750 55522165424067622 1196824867440014)) (.seq (.w4 369092285926932482 122231554518359150 301111844279753334 119567661465275122) (.w4 107174082229767550 296324699493697750 120828135389465946 198519326362116362))) (.seq (.seq (.w4 238385036710187286 229058549483242601 124204602322912242 213713168237268382) (.w4 111117892872506786 118994222893573390 72836389864810630 62841210652920262)) (.seq (.w4 100279233648332122 185036492204084686 215682908959870037 232009333980071970) (.w4 345727904447399978 184307000439281726 365006281698123918 223987421566412958)))) (.seq (.seq (.seq (.w4 99856668987819766 64107843707407334 99433442924234694 63546117819008750) (.w4 157840763386005258 71288543788995134 73581437790522262 74116118290649)) (.seq (.w4 116321769956906746 368946364524465430 184160628083069778 72835359039498374) (.w4 107173631142594826 63546117819533054 120264966521685770 298157375018176902))) (.seq (.seq (.w4 299561919480009154 223985592103537442 365856183031891226 368384122133784502) (.w4 124342079930699166 191625156495443311 193869513043283382 634532061845626)) (.seq (.w4 81842605473078822 61578296958454106 104359908123551814 119286160494633282) (.seq (.w4 63404177761310942 62559727071073634 297594433613668582 123218460821230018) (.w4 185045528815275450 73265139308760481 98456505388827930 159669727886250322)))))) (.seq (.seq (.seq (.seq (.w4 58763439862384618 122231554801864006 157848356742300790 365007557557554522) (.w4 184301361174611666 122763899664534502 156289635803142074 296469143652207990)) (.seq (.w4 345727904464440586 293231868058998846 121531560801272526 81418859717396214) (.w4 62841210648332134 62419483486783262 63404177777690346 163893819710054630))) (.seq (.seq (.w4 34280743296766518 369084065380243678 298156039407473030 368989426094903746) (.w4 123075863443211005 100426928993537458 119841714512925826 48065432144118222)) (.seq (.w4 365006359026801990 72838485777524894 26991041361021926 124204589451519721) (.w4 184724037395089686 151645466513575366 250446060696438370 181492250743477058)))) (.seq (.seq (.seq (.w4 55521783154673286 369092285926932482 122231554518359150 123219444250252426) (.w4 365008734378596982 223987421533120670 296324699493698534 297593106503765338)) (.seq (.w4 357689208034103574 71947371189771 31174541265673246 276342007730217242) (.w4 45954395649805518 369234973593896662 119278730426125206 120262118741576558))) (.seq (.seq (.w4 159951842898022962 198511299259466678 157846282364852446 81419907705278742) (.w4 297598462239508222 61443253764990902 365856290372652690 107174082229767494)) (.seq (.w4 296324699493697750 198514924149084550 191617858466326454 16681015202614686) (.seq (.w4 365003872473515090 243240906296076446 371617340376155582 299571011868362010) (.w4 63404177761307974 62559727071073634 123076005304406590 343902486))))))))
def a15 : List (Nat × Nat) := [(1768,345748155015781569410047463633937313816581),(1713,23020078207177511187364204256142982906094102724612),(1093,345766932227404295930188955441309531095056),(1379,180357616634451559840400207714264266330165752103043077),(347,176616263775579601144368230319238556274528934124855312),(1410,23204026030546091968594804104274982019762361843728),(2368,23204026030546091968594804104533286002779884994576),(2623,216712667219531951931183539741839881256891968625557997913279706448692313757515432803451931406366402543620)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 276347157292722429 118861869311659294 333340501487587718 62982510739663006) (.w4 120269265783949050 365007557488477110 273217918523348490 369228595361023558)) (.seq (.w4 276341814612263486 123220981892188438 33426225355236610 365007557464755506) (.w4 223987352813643934 62982454905080074 157840763516028666 123890233583018250))) (.seq (.seq (.w4 81420285886275950 62841210622643174 296931831864041702 198514236957593041) (.w4 297594236076499190 79590320358369438 357693369767233278 20765808466497815)) (.seq (.w4 22449190613623266 340803140234315134 119561047015887034 3599574529184190) (.w4 29908350561850891 155588684366810690 81422570722633798 62841210645318770)))) (.seq (.seq (.seq (.w4 128989105777877222 333375849274779574 333311520351915725 365850732395173386) (.w4 121533656654618906 72058962782342 305159371040037630 16261975960948990)) (.seq (.w4 128426812976858098 301114794938665434 369229377107594834 51441297949659986) (.w4 13723384767644294 247212817852465154 62982510788946078 155173103329675002))) (.seq (.seq (.w4 296324708083895042 121105242335023550 365006384962413714 83959207417194422) (.w4 88038387869228434 70018818218330102 328415896264836846 63122694207508794)) (.seq (.w4 79168034900091110 124590424921416850 365858240096184214 356568045444040035) (.seq (.w4 132610593454499974 83950605558420414 35958903078849838 365848297179653378) (.w4 212730634375597374 98589116917026158 227368248218419830 62278243511378526)))))) (.seq (.seq (.seq (.seq (.w4 63404177777691622 63264527126041106 333763710386767618 362754267257180474) (.w4 104784993722764402 296324699493698442 357687958356691858 35958903129147731)) (.seq (.w4 128991300528669319 28928733117350534 83949913968280306 117729393988540734) (.w4 62278243511378526 162764840224885614 63264526964696182 104218616438654722))) (.seq (.seq (.w4 296324699493698534 20767878512446370 159951864526867826 357695465861350342) (.w4 125327929860852051 22731082401120258 83953835380903450 309554174005019594)) (.seq (.w4 102951373313084278 328415896265885454 63122694207508794 107174777882351518) (.seq (.w4 104788103192708862 121105242515114738 365006384962413714 126842224735097282) (.w4 365009215256068946 29910535599925406 125232345371584406 125189838043025081))))) (.seq (.seq (.seq (.w4 214001613978932862 10345388682317054 365848198347162042 62982094274366782) (.w4 298155377802413818 268844597946814914 26532953012110162 11752776477643930)) (.seq (.w4 159954990957265074 365851720445136146 1095592581467506 291120140009019009) (.w4 128424042653353650 60447445104922194 1055533316768258 81422570722627918))) (.seq (.seq (.w4 194010366579641226 212728306447222510 62983296753666334 298155377802938106) (.w4 223993674936947138 214276701156255902 118715896412571754 11752776462182294)) (.seq (.w4 15551808164528130 1059454739612670 299569706371189074 309555767208257694) (.seq (.w4 63404177777691510 99154296053633554 194010366525638406 104222602028189422) (.w4 82127228727921570 296324699493698534 121105242515114738 121533656778613906))))))) (.seq (.seq (.seq (.seq (.seq (.w4 247251498476578950 312089432995204653 129130723981728062 119278670296587122) (.w4 309555114337966302 63404177777691510 99154296053633554 104781566252746502)) (.seq (.w4 107174777986551194 62278243473753854 357689023508586726 103517179569150835) (.w4 181491748093494626 67768749558538522 253964528065252234 35969567304387954))) (.seq (.seq (.w4 83986889362310442 49475547201603265 230464949482491414 150523341785603818) (.w4 126839694699729342 351780750344131570 72222062478710 298160183851941894)) (.seq (.w4 365848198387138590 159953032563985734 308813267449611214 281126940587525910) (.w4 126312980306009950 227361444770418242 81420285928999114 163758236101707678)))) (.seq (.seq (.seq (.w4 102952623378730322 328415896265885454 63122694207508794 253963806438266782) (.w4 369658152194870642 122518819164851602 62983296753669514 104780960661702394)) (.seq (.w4 298152371556483103 46514184661573434 1059454733583358 247209128819499686) (.w4 194009133908823450 223987352813643934 62983296714606318 155173103369520890))) (.seq (.seq (.w4 296324708083895042 153906495984569714 247251498419425730 356562376222117341) (.w4 100708751908471670 34129878278671994 15553371721633070 35969567613193866)) (.seq (.w4 126567711775853886 130399444307482546 131107851910057438 312092241758725886) (.seq (.w4 11752776470958734 15552186100547762 299568842974496470 121537960314733134) (.w4 328415926371421298 63122694207508794 159958207983848818 62982059893525234)))))) (.seq (.seq (.seq (.seq (.w4 128142580787644154 66685300976330910 130960044869488269 117305171152012150) (.w4 129417065021506642 13692865878108318 167830771410862090 150664156498827978)) (.seq (.w4 77680946906758 121391184211550026 119279018046594114 128142902667710910) (.w4 365003721987926174 81124678534866 14573900186591514 82410400430624270))) (.seq (.seq (.w4 34271453404272218 128142580554991462 119567661465279346 102106948382955742) (.w4 119983701780924158 63264526964696182 104219806222452482 98591491966575762)) (.seq (.w4 161363245464659894 241020261004811094 159812011635319350 159958134969926630) (.seq (.w4 365573061952114034 64816701497901986 232294876133366219 12877954792361462) (.w4 3599962130809218 299569148072886846 162766554198386822 99154296053632338))))) (.seq (.seq (.seq (.w4 223984784370632454 104222030853639074 62418993847143398 327004973956269802) (.w4 357694379138814402 161363255130096043 350651350249570718 365012655420025098)) (.seq (.w4 121108248825899166 104785895553700290 107174777986551194 62278243473753854) (.w4 15034642848096486 213996258210942425 126319409889085234 245102692054138882))) (.seq (.seq (.w4 62982094205948090 155173103329675002 296324708083895042 98591487835049330) (.w4 357690530778121190 124767363489502171 64812686636032970 365848297378614790)) (.seq (.w4 62278243526578490 98588528354461574 223984784651781046 241443392772283871) (.seq (.w4 269019711179660030 129135787570438426 122518475470343762 194016074554870690) (.w4 62841210648340638 458545892214 0 0))))))))
def a16 : List (Nat × Nat) := [(2109,328070587348846962445031999125465292193808),(1093,42207877469165563468040643973426298896),(147,2286060520049528701081533788422910121234243589),(1410,4215055922081826415550257532878739192775172107),(2368,696662433274384655959607877081638785956721105477370752402746153869936023549886494),(2319,328069424254055854083775449523104539746362),(2623,13429788193594314408012),(344,53174150364206345810881728307785883676),(161,10425549763716678697476456932696075),(889,53173176763979528968741143064460337183),(2217,3114270414580428656673381900713826481094309022053265948703),(1430,2942630912907110981344070396143896812737372700759837491231),(2002,14908628186527801933623294398305181075201779505502613295744246995915120686),(1756,190087381097277379655476461553704889336731108932698128),(2189,104502245721310576053680295800994746624359681442707676813202808837),(2597,10506602643500992864312234174922778),(1650,89727778365527095283203029877583454353),(106,1359359993473748157660813460286107381553294459925553065895310396130466185944034426272921815282148556130305684925736919046)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 63546117774968553 328414590688364298 296324708083895042 159958207983848818) (.w4 35125142373468914 155166708342003934 161363267039635382 15552911982667826)) (.seq (.w4 12877486639589427 298152985411922070 299563740445878322 128145488247858254) (.w4 121115773837191010 223984784460817554 76640986971875254 127580013142411030))) (.seq (.seq (.w4 70018994594064518 281545347805249963 365847558407266106 333197904262401350) (.w4 99154296053633582 35123046457083654 329399787372223538 350651135511692214)) (.seq (.w4 76640986655467446 126320518061950742 369657714090249810 309554611848550302) (.w4 62983296767699102 103233084518762234 63546117819008750 163753035141416714)))) (.seq (.seq (.seq (.w4 63264526964696182 98589791292163842 61439664049423334 223984733079014770) (.w4 213261064129423494 82410400118017234 253969381348677210 33426225409099474)) (.seq (.w4 119567661465279346 102106948382955742 163609247974624230 99154296053632338) (.w4 121113651842189062 98591307446422418 220043304865736630 1337292083762330))) (.seq (.seq (.w4 243124026166808806 55804121389008566 153202615437164546 362192558554422066) (.w4 45951298942085222 20762857882853398 119982417638533254 122516864992480626)) (.seq (.w4 226239204165227914 104222602094510970 67772013509679326 62278243511378526) (.seq (.w4 63404177777691622 99154296053633554 212868459820812038 62841210624345922) (.w4 329399289175285990 357695491652784406 175997003256078359 122520803442501898)))))) (.seq (.seq (.seq (.seq (.w4 119280942070041506 67767001224255710 62841210648333142 63264526964696182) (.w4 329399272194901762 357691870856941846 150243430125051927 39201822427781306)) (.seq (.w4 16256221440442702 63835490114699326 42862028048764382 351214402958589954) (.w4 119278670116757642 16256221491956710 126593437556215434 62841210616354774))) (.seq (.seq (.w4 38597448721180830 298723048011533614 119286186488569994 63835490336614326) (.w4 328415926581923294 63122694207508794 44965629903415339 361767039153677278)) (.seq (.w4 374576826141180778 35540199619634942 153197426857545018 16263432912834822) (.w4 126595249866605514 298161511118605962 119567635374870162 107173820236762494)))) (.seq (.seq (.seq (.w4 85359659715462910 95777738547595022 163758236094760694 99154296053632338) (.w4 121113651842189062 130679639317095570 212975680732473502 230461243036208506)) (.seq (.w4 159812011635320706 68333154097270162 130397146400623062 224836867504669146) (.w4 119567661245866122 360817610864133070 281094828096690437 213995162843290658))) (.seq (.seq (.w4 77247252203314 213009893266491050 53833942910306598 6271917358514182) (.w4 62278243526315334 62841210616350598 130677766711480766 34271453404269970)) (.seq (.w4 130957635430066310 81102947068062 16266516768563482 116884629533164806) (.seq (.w4 130956424151637566 74100196790439238 163612297401272062 155173103329677870) (.w4 296324708083895042 159958207983848818 34280743303712002 223988387846629510))))))) (.seq (.seq (.seq (.seq (.seq (.w4 293096510753187766 350404892152499806 319272091222353677 119142596910852414) (.w4 222861624857264574 126597371863959846 340095664743453022 120689330559854318)) (.seq (.w4 34271453404266674 365858240246518018 62559727190478150 62982287434385286) (.w4 163612297653061370 155173103329677870 296324708083895042 153906495984569714))) (.seq (.seq (.w4 247208973948228034 222580230417262518 67210957629361622 372183885314590894) (.w4 71053827966382 119567661353606758 365003696180104574 82122319676244966)) (.seq (.w4 62841210611636518 78225774904680678 237364479317318397 350828255605756350) (.w4 363887833592438257 350791993038013306 119567661433163014 99154296053632338)))) (.seq (.seq (.seq (.w4 121113651842189062 365003696213402770 159957254446842854 74808500252551094) (.w4 78151017777661746 288874975643504018 212731240159709286 226520185225156894)) (.seq (.w4 194016074539272478 107173665520429214 62420226502625022 63404177777690346) (.w4 99154296053633554 121113651842189062 117166967987178386 357695465861350326))) (.seq (.seq (.w4 131102551829291027 118158065941812442 231726252522541530 241012951073889110) (.w4 150523341786783334 121537986101448862 62841210648332166 99154296053632338)) (.seq (.w4 121113651842189062 98591487835048850 61573723089732534 67248250763942110) (.seq (.w4 365006539387774705 130368804926204062 31174283653228622 129417065047983186) (.w4 293124644197574790 363887833592438257 131100782201996154 100706617514727362)))))) (.seq (.seq (.seq (.seq (.w4 67211249904584498 299563740488729882 67768749558533778 62841210648333426) (.w4 99154296053632338 121113651842189062 159953032757971858 35125142373468914)) (.seq (.w4 244920466364111070 82410073807069994 160799081040121118 212959839980922) (.w4 130957635458508914 62420716181727390 155173103329674986 296324708083895042))) (.seq (.seq (.w4 159817470495493490 365003696196096450 223985587584566246 129454220636784198) (.w4 282533022784228829 156433581752133350 350657831133318494 129411803688798310)) (.seq (.w4 288865745753414706 247214218042606566 67771936424274054 328412846838713174) (.seq (.w4 63264527130497338 104219806222452482 357687335422993554 225672564761729907) (.w4 129268463253135118 289043257035270278 298123681981339553 369655832994447950))))) (.seq (.seq (.seq (.w4 285208422456436262 132927470630407770 121537960317098302 114210956647533886) (.w4 309556986980667946 63404177777691510 99154296053633554 194010366525638406)) (.seq (.w4 212728851908069102 62983296753666334 131381643258824442 357695491514377362) (.w4 213996932471758763 253542487399794482 67769659890277990 98595653705074430))) (.seq (.seq (.w4 357684801291879394 214000750697681999 74270758471474 298152478862941098) (.w4 327004621507466318 119278670296583770 296324699493697414 223984732864057794)) (.seq (.w4 269693794777770118 119144147506235066 273807032254144794 266490014085219538) (.seq (.w4 213860700404125234 182891941738912038 74100475968032070 121108270341886506) (.w4 103240394638168510 162764840224885614 182926576438813814 0))))))))
def a17 : List (Nat × Nat) := [(2572,34064266678982583265409108546171428869),(1601,85737802186070670292809938232685076491),(1519,990424876772889288904493113360),(1756,2832522706646880204312152108030734087347355664),(1512,8722025460060209900680953778544686),(2026,23204081812355930426188920102415288787719917355054),(1299,169941746220573212644185780763719269055395425149782742290985153017809822641968084146522979940889654822211326207959056)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 122513909965067341 135602470611522954 107174777882351518 104788103192708862) (.w4 118863973775385746 357695465861350326 249175832932422735 349806972539184902)) (.seq (.w4 135328340296273458 247209407913727054 121530470110275718 62701473966921950) (.w4 329399787590977266 247251498476572950 34137566161082313 15562657570688418))) (.seq (.seq (.w4 123081872201392063 363036141550240594 39202277753300310 22729578963337550) (.w4 119286160493315070 155588989300574474 103937832869369238 123218851536897790)) (.seq (.w4 285950227463743646 193869659223690673 293230313173096570 365850874219538566) (.w4 39900299919138731 53551527209932074 194573346600715250 270434559530965310)))) (.seq (.seq (.seq (.w4 208926294078981066 155587172691282470 194439910718770630 365006470672490818) (.w4 223987352815471942 107174769297918218 121113651841926910 104783941459708818)) (.seq (.w4 365850861338691786 122098053185251254 155451430080027298 357406457501781326) (.w4 119560179529351610 103936535731572030 159810598509283070 121106483719507346))) (.seq (.seq (.w4 225286954004972494 123500936673958097 239189853452702186 355861772425435990) (.w4 81427776151425210 46517500294138854 122624837440966098 76072403026510714)) (.seq (.w4 343194771405737222 13591945961081642 239192460586582022 35965302694415814) (.seq (.w4 102108696658120102 328414590595303166 63122694207508794 159810598563553510) (.w4 123640299536847298 61443052696702382 223988409571024830 357695491652783570)))))) (.seq (.seq (.seq (.seq (.w4 218073822878669059 43561909925643966 76869388926982 44828495939315826) (.w4 243838558615053782 119278670096044218 62982510735591150 159810598726731514)) (.seq (.w4 122234281880128418 223985587810665422 121112376220912998 254569848062807506) (.w4 61438792113661709 29772917421808403 104787154208230826 61439664276311470))) (.seq (.seq (.w4 265266120207306098 35545164585831861 122660196739259930 302659548632918102) (.w4 298159810225965006 62559727093226562 62841210617530634 328414590689153554)) (.seq (.w4 63122694207508794 159953032563990758 34273351658048418 329404816778930310) (.w4 247209197403312406 254569847931873438 123499003638257405 212731652169076170)))) (.seq (.seq (.seq (.w4 239609179823080830 150523341889935766 159811113946646794 365850874223201186) (.w4 230494696647099342 117306996746161565 58763438921984158 103512424946533494)) (.seq (.w4 120405669488696138 119565732779984846 103937751207446262 333197921442793530) (.w4 155173103370310162 296324708083895042 124063826471095666 245844123593023770))) (.seq (.seq (.w4 123502512805191821 2192166373359618 245801603530694002 348399438651924762) (.w4 61438787871382594 123640299705533390 81423472565364870 328414590595303166)) (.seq (.w4 63122694207508794 159951336051908838 247209158637587922 357689023508588702) (.seq (.w4 12877486639587263 298152985411922070 122944175772074426 35118884915718278) (.w4 53554382383842586 194571418116885962 293228414671464090 231724285661089054))))))) (.seq (.seq (.seq (.seq (.seq (.w4 71878446089646 150666961193081538 107174082134347958 124483380384564150) (.w4 122624893275540942 118712327087523766 123082662396631286 365858240250454982)) (.seq (.w4 293263878166351166 208189686757795445 43987884891905522 244960352492881123) (.w4 71891361668570 123078702428390626 293230149909679562 45960769528996122))) (.seq (.seq (.w4 124350712915363542 62278243528412486 62983296715654926 62701473966917370) (.w4 119983706327680754 63264526964696182 104219806222452482 329399289247764926)) (.seq (.w4 35125142373469490 357695491538491614 253542165322834063 246223983386889002) (.w4 56507976360601350 351530847669126442 298162992738796769 161391786396946882)))) (.seq (.seq (.seq (.w4 122944175759369989 161357448160938838 119988761306664402 63264526964696182) (.w4 119563332074276610 327049654565021854 370915117342463665 370950250236675322)) (.seq (.w4 124063164809287501 122803438291986094 53974688997377714 11752909614941830) (.w4 46373004561027546 242990753567284054 61433638246748342 285909227681292430))) (.seq (.seq (.w4 159814962252287442 223987361632954502 119980626584472406 63264526964696182) (.w4 329399787590977282 225644923722600726 134476081260331450 365851033133328518)) (.seq (.w4 76633510464756895 350651337300315634 128846255096405150 121533759912742582) (.seq (.w4 70018994329163998 103240394641712382 162764840224885614 63264526964696182) (.w4 62422996812105474 82126816423773930 62841210648333202 119566261063590118)))))) (.seq (.seq (.seq (.seq (.w4 365850882790204562 83811765519755190 63826574902626494 29910549656571574) (.w4 70020523290854250 85359187268667586 95777738547595022 357687919453472502)) (.seq (.w4 311100662748712211 299570445000838690 119278730205404318 365003696284962202) (.w4 117735595704648678 104782240701943538 309554611842786450 107173497963744118))) (.seq (.seq (.w4 63546117819533054 319970461646128906 155173103370440006 63122694207513854) (.w4 357695491631161574 353237671118615 134475875103612526 132507925212242066)) (.seq (.w4 213854369812647458 35115951221442370 134624094307287990 104782068819236766) (.seq (.w4 123925279397579038 104223654362817414 162767902589128050 365007372902147218) (.w4 121530469914060958 62983296719722718 62278243511371514 99151495488277358))))) (.seq (.seq (.seq (.w4 95777738547332870 357693369766971126 271001108520536951 365006358999663794) (.w4 297593089285367966 295341507670812598 327426232705941598 365006745720398914)) (.seq (.w4 223987352813643934 920949579549934 5700257305405262 492991385241270) (.w4 225673758763057154 159953028267311990 357015924560429490 31032644400916301))) (.seq (.seq (.w4 296185675943972350 115478367041163618 70866232719511306 298156266765494454) (.w4 46513841092239562 129130723758637490 153899448125164318 121530470110275658)) (.seq (.w4 62841210648332310 223994851738984678 298296776767639998 365427386190860850) (.seq (.w4 366737626049749258 29627404142321633 100138530719728502 128567602002988294) (.w4 183879157234204910 257349430623148342 366737875390890958 0))))))))
def a18 : List (Nat × Nat) := [(1712,1015322488818644110119458348948889712713926573591623964866543022229857515662868485),(874,1376663679486262215752442699926),(312,699656770428463108785145452616027180736523),(1146,2430954110853571341673696123458360791880015876),(2635,157164769906327510765490297677023777323701858353606873099809652796),(1831,11249841500268703729434684466123019193000958344269769916923920),(836,289607512996647405602703359005788127238984524135669817),(733,5152328788693703617013219353542672),(2578,163894074654532863879131361862898583113337779186573329),(1093,1477500821446191221544734813093179593143024083069917675537),(2536,190079798687698481628030481227963411859591100134203404),(2605,3438019722858070525886298402831795762441952424838484660863157504371665610927436441294057626771473)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 62982248795941045 365003455651317498 81848683084060894 64109480308451474) (.w4 357693369766708974 129135787682998455 81845685259806794 357687881017665682)) (.seq (.w4 88596780884338763 126312421998399038 71054036899670 3025918620405134) (.w4 173466597569929890 122231554713657006 128004664926611530 35959513034199674))) (.seq (.seq (.w4 119567661466848570 62982454925003018 365003455862081274 159953032599902430) (.w4 81847952773816722 103234502071232658 323495920182863798 38501708308873242)) (.seq (.w4 62841210616352054 38537803110883558 211271846930253 2042856133040902) (.w4 298156266876506466 295340877170806386 98455015035707106 153896909563822174)))) (.seq (.seq (.seq (.w4 61433049743304778 365427386319703450 107175306198198430 116469314726201086) (.w4 223994851811328726 120265065178796474 297594425064366366 155876738386732982)) (.seq (.w4 362761903868283014 63122694237397314 62841210620282902 70864389992030438) (.w4 61440406227756982 295341482973266894 15271114894016606 365434000407072386))) (.seq (.seq (.w4 119278670296588574 296324699493697750 365005826431847662 127976714576533726) (.w4 100704676200523010 126313345560546878 39621234398531158 296042803603768542)) (.seq (.w4 70392366961454 5704547787804922 298019897261883562 16819420835292854) (.seq (.w4 119278670296581402 296324699493698674 104220987086277870 20767878422528086) (.w4 159951864428694898 127407292107401350 15271437248308298 153342639820186690)))))) (.seq (.seq (.seq (.seq (.w4 3029410196433054 223987408556204314 153373559505489278 115478955670834953) (.w4 39201796628613234 279719655789103914 129127111613292746 365006359075692866)) (.seq (.w4 102111883353598110 116469314726201086 127413494040166486 15271437248308298) (.w4 61581883311858754 119567661457412358 99154296053632238 3034899112068870))) (.seq (.seq (.w4 329399787334344986 365006384962414738 153379593690747330 42301878399864325) (.w4 299570814431860098 282815923602131146 153337129286435826 365003309834895446)) (.seq (.w4 223987421533120670 296324699493697990 104219806095444854 153379593934939282) (.w4 184445624731768653 17249195606648774 82968655777694562 207945538302183702)))) (.seq (.seq (.seq (.w4 155453788031615986 126315621779444038 59180958059927218 3025866737125578) (.w4 151786890918039110 239614020255813854 271138521916447538 104783739479328466)) (.seq (.w4 102107734415190174 116462189375589258 223994851811328726 328415810456326586) (.w4 63122694207508794 329399272031723750 280811154414708882 299570625558283986))) (.seq (.seq (.w4 5286879294983818 298152431618293762 128141949184976658 328420981560905990) (.w4 119561231900027026 296324708083895042 365005826431847662 365470988695050462)) (.seq (.w4 322931261624615061 42300104531312726 25547408264724958 118719932592394690) (.seq (.w4 118581725791194662 71286327738830326 133358680950908998 155308553942273794) (.w4 63404177761307966 223994851738984678 281410235753015222 153482796400477130))))))) (.seq (.seq (.seq (.seq (.seq (.w4 31182392665248014 135463803533203578 115477606918065854 168684525041427946) (.w4 2044312210049110 155174245938307354 74101403685686598 62420110538508030)) (.seq (.w4 63122694207506154 159953032474987758 365009511790742786 280674226314349294) (.w4 298156095200757182 29915149631030354 320815238905925966 127722794902163134))) (.seq (.seq (.w4 191760435281988434 365855590091784646 62559727092961594 74101334993471510) (.w4 62420110538508030 63122694207506154 159808197672509670 120270038711210434)) (.seq (.w4 299562748633880798 91411174181767966 31036461510928310 81841149673541234) (.w4 168685057624837678 100983226225462682 322932180839244098 120269265785786942)))) (.seq (.seq (.seq (.w4 62983142148876446 62701473966917370 365003455862081266 167382073149692126) (.w4 152209434100571170 39623021117511950 53693196541691102 5699870426595342)) (.seq (.w4 364167345717575850 45951303236002778 159948935160859966 127438283294943343) (.w4 364162376559695666 121115747751241886 106752711653361143 155590037272075682))) (.seq (.seq (.w4 164739606115984326 324757692353292358 61581269133233870 155174245729242522) (.w4 88038134519893318 62983296753405042 70018856878278394 116469314725676782)) (.seq (.w4 64152026074909586 53727315731090729 62700696468398489 62841210617530098) (.seq (.w4 357689319706140902 126031367983633819 53695090901193986 133636183104625818) (.w4 3027812448936258 104219307749613850 328420981600488818 119561231900025966)))))) (.seq (.seq (.seq (.seq (.w4 62983296767692158 63122694207506170 103231727353667814 365429769953552518) (.w4 281405786166896566 127441418621485510 198379881688671502 100286530797768182)) (.seq (.w4 133358681072405398 297599274082832130 155308553942273370 63545581001182534) (.w4 62701473966917386 365003455862081266 126700881656355038 79168696408415398))) (.seq (.seq (.w4 127020254355462462 348685393183837718 365848503302161586 62982712616881478) (.w4 104783937291880186 20767878422528086 159951864428694898 131911986951432326)) (.seq (.w4 281410520110011782 79171775751324102 133355936488302662 119567661301567234) (.seq (.w4 62982712616881470 365003455862081274 189267653222799582 346464465798762157) (.w4 70302427953963785 196258455751431986 47504720041808534 118994583673965846))))) (.seq (.seq (.seq (.w4 43840009147975334 353891937150371386 492798336368822 5699870426071062) (.w4 151363329792475306 42301470330789394 63554140802712030 62841210630506250)) (.seq (.w4 62559727071073634 159812290691665134 121105693243673914 159957254405947478) (.w4 270895396480297094 270853421850496717 163751763540120834 365004632713012370))) (.seq (.seq (.w4 121530469914060958 99151478307883462 119143327005214470 357691162128614434) (.w4 30621469823502111 34137428749258030 75085750111505918 119286186488564998)) (.seq (.w4 130112759355707051 227362453982486334 135469885031910306 341503039608130346) (.seq (.w4 133634297618044234 120685400873313498 119135419944732446 119561231900025966) (.w4 81418546184916286 305630038 0 0))))))))
def a19 : List (Nat × Nat) := [(273,3825062956911582070447629364002692416741696641013725895267557705328288379096646385675),(2149,359207874876563968473155038908136599427006703318843409),(2596,2832522706646880204312152587646080003795796014),(2294,38386973846482177485021201),(842,1918038332250133543878898565706109682285019165),(2587,23203836350335994764404529786187666511016975540238),(381,234135538604752629868029610071546390618129),(1382,4564074537305577808949776510746762),(2461,756828861849989923072407096374853431115816),(2331,4572828047203054162323706039727187321287502473361595354783885847281256517026519486382005232582673)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 62841210617537645 99151461127490314 25552897248921350 117170794836200310) (.w4 131916226084153490 327995238738634614 70304450970585894 133352659426675238)) (.seq (.w4 72835290320015674 99151478307883066 328027476603242246 355471604630359561) (.w4 70445248427795357 122095408369051510 101969604151151990 100143156366349414))) (.seq (.seq (.w4 365850771306389790 99855470746864966 62420110548995046 122235385680430826) (.w4 34271453316718106 159673516319507158 62704403062786798 62841210643613426)) (.seq (.w4 63122694207513818 37271165845971174 311947058972396413 244961701186441422) (.w4 302660716888139650 209913659798391714 37235088282948114 117314706057143514)))) (.seq (.seq (.seq (.w4 350230868484489454 155174245918910406 102106956973149510 62982287406074762) (.w4 63122694207506170 271135648360374502 25544900018246082 357689199504074886)) (.seq (.w4 118290702949065835 84798363376484354 69037791973157114 298157009934421494) (.w4 250447375205079570 297598522611277486 63545581230820698 62701473966917386))) (.seq (.seq (.w4 159956430046299890 365003455618025170 73929533318435258 125752835007907790) (.w4 74438528146754 151364669820052442 355862214920184090 329401084547632498)) (.seq (.w4 155174245897938038 62841210617531718 296324708083895042 159956429879447998) (.seq (.w4 365003455618025170 350478697936654778 320786618142500726 201046613990510926) (.w4 81849546164602834 184721679595932882 311944645138781054 3037119551573366)))))) (.seq (.seq (.seq (.seq (.w4 256077153751208150 100143156366352666 156714863610372382 62702259877914782) (.w4 99856364054710002 62841210617531366 116462172195195658 159956429884166590)) (.seq (.w4 365003455618025170 98449556187715806 63122694207513818 369130163387834598) (.w4 350511462942840117 126877261883181950 102107532551720474 104219806038166410))) (.seq (.seq (.w4 209877939645778850 204424360854489898 72063163899202 49187844522180618) (.w4 151930750943036798 244960910941953134 328420981560911746 234824182347016442)) (.seq (.w4 271140780848776178 365857114727843538 62983142149132602 63122694207506170) (.w4 365005826431852774 159953032599902430 312904636109105298 364162114553448398)))) (.seq (.seq (.seq (.w4 20767878423455414 120270206412590450 130958112002221018 155174220031664450) (.w4 74105123172715846 63264526878705406 365429770020914946 328138583394160258)) (.seq (.w4 364204351247027438 322930016334980985 34270357993882078 172900004464002770) (.w4 70449844069011066 126597182867966762 184441643195632902 119278670195533538))) (.seq (.seq (.w4 74100476000012310 98447747916302078 63264526942151898 357689062132483842) (.w4 1204719120587923 211198810728514 280989450262875438 365847588460634242)) (.seq (.w4 159956429919161582 159677819560592334 70300627331812666 130542595469674582) (.seq (.w4 331937219744695282 34271453498904202 328133442256185454 155174246019566850) (.w4 62841210617531718 296324708083895042 365005826431847662 295454325719374046))))))) (.seq (.seq (.seq (.seq (.seq (.w4 116461313418665650 46268860209235670 155873084407220357 120262346512993038) (.w4 101685882683855206 56055171978299534 53552295836058738 132508037104468818)) (.seq (.w4 316591477790546206 329399289279877442 121670850900989830 88878797048974426) (.w4 119278953466760738 107174769320331530 116469314726201086 119566261305934550))) (.seq (.seq (.w4 61576716679842710 134765287063355870 103237783489816722 259876665386444726) (.w4 492600574287130 39767349328281602 34134619841168486 56057714562501950)) (.seq (.w4 53551831993614358 134625253864839534 115338084823404214 111122432914557238) (.w4 88878797026960794 295200766688696114 155166252854217254 62983447062450494)))) (.seq (.seq (.seq (.w4 365003455862081274 362754061065462662 134475183429455562 365858252987769154) (.w4 103980735278029022 231730452887568689 125581428301176466 38636063658939718)) (.seq (.w4 160378367357944934 304350185130099838 100280474940022418 121530469881553162) (.w4 62841210652921150 192601187756214650 296324690903501474 16822195382846166))) (.seq (.seq (.w4 128849283299479278 223984754587799222 91455099058192450 305190443996874161) (.w4 131808532847857918 79171775899962986 91419051170532258 121537960224292930)) (.seq (.w4 62982712616881470 119566261241972474 134475183496177734 132511180852502850) (.seq (.w4 329363698111686814 127299203748144590 35540147975686694 61575823099757566) (.w4 299562929020407534 223988452358426358 296324699493697990 133211681601031030)))))) (.seq (.seq (.seq (.seq (.w4 103980735522613394 304353917700742893 39626585896321038 279864976049505374) (.w4 25555019022533062 279893555059819470 48767260147391133 634626682854682)) (.seq (.w4 294352459042848782 39196590987215978 25553631645214662 317970949190779854) (.w4 121537985976540850 61443052696699606 60588989011826910 38922083733537882))) (.seq (.seq (.w4 351636722819862178 183736315180420790 75088597650843250 276482728225736654) (.w4 320392996173843242 119561231819934974 74101403685686590 62420110538508030)) (.seq (.w4 63122694207506154 34280743306068694 318038374808627334 370501177231481529) (.seq (.w4 319412115983762854 75700983760066 134486260314080518 35960303059927766) (.w4 365850985779757510 10772595449636998 236509703689535490 116464822271289190))))) (.seq (.seq (.seq (.w4 320671301495727975 493790278525851 160372668180008434 297592475109107178) (.w4 102108687897929862 99432953284593722 63545580948096750 62701473966917386)) (.seq (.w4 128855300382066418 63122694207514782 100180823140802790 193869513352089249) (.w4 259871791612494922 104785998749568618 100144745577778514 304350185130099838))) (.seq (.seq (.w4 379783795353003878 155166965724545090 62982510788676990 63122694207506170) (.w4 133211681601028822 119136158985946062 317997439541511166 223992755867290506)) (.seq (.w4 2368268930066578 218315478080893 116319656536250954 149538179360686222) (.seq (.w4 116464817975791766 16820004643603158 320676214932544079 63404177761307950) (.w4 62559727071073634 297419346271735478 4693022 0))))))))
def a20 : List (Nat × Nat) := [(2525,614078711975337957703761207324),(2526,2576175533992949542441587751362577),(2596,345766931963730493690448223843597542703150),(328,11601750938636898254251312551904787089401795813393),(1505,410085487555632632465614564762759806966718912091258912),(2097,95041543689313470498826752425204089627867102551719965),(1956,15712525399972134364958760253432778136301053648901),(738,345766931963730493690448223843600562602030),(1988,2832475066117920847619335215059712351446482961),(2276,2832367524426939996726958716795940967056515089),(1964,22016165668116948923579670288436484810840775819281),(1901,436963767790812270329521185907895897129013),(2259,289610984453307279067184652638363524396051172814077969),(2521,10446053648718056876424725602497823663002635962255744109215749),(2278,5062865375651236479313650078737828428070199321),(16,345766931963730493690448304914441370550318),(1683,128717282253103986157618724758503048148829263966117893),(1361,4315474621820511569729025029211475494209790006),(35,1272699380593564156858036781101)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 39197106346459277 120828981387009202 365850771306385982 365003722150055230) (.w4 311350197250361042 193874164704675394 131812166508281882 74670727423659506)) (.seq (.w4 199076374955497790 120833156366011730 121531556411939406 74100974196952382) (.w4 63545580948621054 63122694207506186 62559727071073634 119566260989796582))) (.seq (.seq (.w4 223985587810665422 133211964836351670 346253094362491038 98448942167820374) (.w4 2324314006556398 35959512874028726 133211204857826618 223988448259680402)) (.seq (.w4 62841210617531222 99151461127490314 103239990821062406 230324975646123958) (.w4 51583985562099002 75000885871246 5285105434698898 46100746913519494)))) (.seq (.seq (.seq (.w4 62983674722844766 362754430597269242 39733965780354226 31322378508632082) (.w4 368390428258536794 135611378435954482 100701063898532858 119558135006955998)) (.seq (.w4 62983447062449470 365003455862081274 362754061233098390 302937957058023186) (.w4 365858252987895166 111158347184150750 127862720536448089 257206858860406454))) (.seq (.seq (.w4 282394797847675846 16819420599618970 302946585619933254 112101118290628370) (.w4 25552897248659198 133777818462129014 365858252987896258 257206329606383542)) (.seq (.w4 34270358008824286 25551703450749947 267617609662825422 101968448717917526) (.seq (.w4 331932435211560714 129271285149665230 117305162562994642 72835290353180462) (.w4 99151478307883862 34270358009874182 223987004935965422 354212238925696326)))))) (.seq (.seq (.seq (.seq (.w4 29772647061589697 331940002890056550 295341242238964322 119278670100372634) (.w4 116462197965785858 133777818462126806 257666321699635286 918644183344861)) (.seq (.w4 163893811129290358 127863077102883350 177971648768187546 298152461424467662) (.w4 107174713494543502 109285956153837310 95777738546546414 25547408280192758))) (.seq (.seq (.w4 34274459793690262 119559788576312046 61858264447264902 223987829568251730) (.w4 350057168371394718 117305197219484210 354169628272827534 111115539274992366)) (.seq (.w4 102111883353598086 109285956153837310 95777738546546414 103239990820538102) (.w4 365858252986846970 60587648828024758 150523341724263894 107914023421022362)))) (.seq (.seq (.seq (.w4 252276605882009045 52706281879703742 52746255269173966 49048623271189829) (.w4 211129958466682 5984055620730882 4577870354251930 298152461424469686)) (.seq (.w4 362751389523839994 365851243757767574 62983447093644614 25547408497903354) (.w4 357689208094009478 276912074525802627 118712949749649090 116469989217337350))) (.seq (.seq (.w4 298152461533515482 366241987914699202 62983296769790810 174349479635519226) (.w4 348576309794645681 86212777909619741 348540334872399554 130252573507655402)) (.seq (.w4 61858264495491350 42295745101630874 277469389556223310 107884383715393594) (.seq (.w4 108019671032074554 99151461127490594 95777738547332870 116469314725938934) (.w4 159953032575779542 122234144667143930 357691162435453902 20478857403993087))))))) (.seq (.seq (.seq (.seq (.seq (.w4 288028369031988370 320814654608444646 100560047202444406 98448018749855130) (.w4 135323040100191746 13159442655282238 34272874911171038 111115882750610834)) (.seq (.w4 131382527894950338 155174246019567354 74101403685686598 63264526878705406) (.w4 25547408497903362 357691162435455862 5704771261081747 39617605119974146))) (.seq (.seq (.w4 322786280756675674 159808489645608174 43955132323008962 199364120816848242) (.w4 298020073462235138 155308553942275010 102951390493477862 25547408280979214)) (.seq (.w4 159673516012274614 20195891858837954 129945355786332294 22598247473807850) (.w4 70375208977782 131950863593439386 282392955197007950 112108574368402982)))) (.seq (.seq (.seq (.w4 25547408280454910 122512599943021494 223994852015802070 241440068502332019) (.w4 70392644050422 211791301378202 120263884140642918 162913665240994182)) (.seq (.w4 299563641740793142 322785168600926958 308567035562754622 155174245779710234) (.w4 62983142150966598 62559727071069946 296324708083895042 33428303866694894))) (.seq (.seq (.w4 159677819745413266 310301893259760062 23193980948519353 327429286529799713) (.w4 235950095172838526 22026076241338850 22448825588716490 121530469914182126)) (.seq (.w4 62841210648333630 296324716674091886 104363683395863254 17427180184080130) (.seq (.w4 287318385007863369 199358172106791006 328702396448313686 10633100039620030) (.w4 72213683970062 203299139579740654 365851097572642342 62983296767693118)))))) (.seq (.seq (.seq (.seq (.w4 85359835846477562 116469314726725390 16819201483935026 223984213096071602) (.w4 357695465671557178 335030347893343927 162913665224482550 129129714629285710)) (.seq (.w4 365850105588289070 102107270558454074 62983408409316118 62559727071069946) (.w4 296324708083895042 365009511521127730 60455849332025270 33425933134135954))) (.seq (.seq (.w4 159954990988994694 235103823496775351 366241305229994118 305193210013616406) (.w4 178244701184524778 365858239998264750 220717006876249414 212170531956918674)) (.seq (.w4 178244031179857398 235111073187693118 282400849562111654 104359920720874906) (.seq (.w4 135182246847516150 15974205560917642 310259372950225330 112101118520005058) (.w4 85359835809122046 95777738547595022 116469314725938934 33428780680413910))))) (.seq (.seq (.seq (.w4 357695465861359762 20197386524729971 298159415228956730 61577751722499667) (.w4 31315416163848847 80437295356939762 344882444490442974 132507147817002422)) (.seq (.w4 131810783258809354 155163323646941126 72833550805045566 83529617100441658) (.w4 99151495488276858 95777738547332870 104360474773620470 128849055481005782))) (.seq (.seq (.w4 81848510242858934 199359971878439170 167135892932725966 258749417948383938) (.w4 159108620565287886 127300131520844210 262125060276693286 22589597436936354)) (.seq (.w4 353078563897682 70375187087378 39337337065636962 16823565161137242) (.seq (.w4 299562928807806678 365856569533075190 119278730196750654 62841210648333006) (.w4 296324716674091886 33428303866694894 288991366 0))))))))
def a21 : List (Nat × Nat) := [(1995,2596457938156324294590166657662993),(2516,35352903375647694959312231469041997946447882338321),(766,61962539912424850028896261),(374,5731732542907512487297120093387861116592463876),(1829,10684820087518361144350746854791637295096001302275824225980630771366461444),(1238,633898145569519871054293885066),(2476,9452236773447875126728978376892427),(2596,5152328788693703617013219353641006),(2293,42205585329060995040276584864059367435),(164,2832428775752054850259198704351040581503655941),(123,25913353457013040412217152472521737241050640843739934283145228),(2051,190087381309135821002320504653477305562771309637910556),(1940,1226811698248862658332978790307798210655648725637036670817334714220548),(1187,58488607920735977123510370515820994567),(56,3122384753698413213602355091550962568258568200),(2204,190087381097277379655476412032778366075691765932187694)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 365431723987772017 281693596203722678 281725830857166062 120263188324754549) (.w4 279863885211044650 372883977549848390 155167674519591734 99151478307883862)) (.seq (.w4 320109141752350470 119565990531108102 61432985602163638 245136356123280086) (.w4 298159414976519873 61435644019147478 328377470239311430 167554385938947830))) (.seq (.seq (.w4 128853887319083758 56510983065636590 255790391533307066 276765435658181430) (.w4 61441407990436262 365848172862967186 119278730196750650 62982764175755286)) (.seq (.w4 63122694207506170 103231727353667814 223994864631221554 130218434101979270) (.w4 363034848939540970 121108347761797290 368522610075049286 211129875900234)))) (.seq (.seq (.seq (.w4 100706767516532906 127860100514513470 42294907630592282 302946585619923422) (.w4 112101118290628370 116469314726201086 365425908665483990 159811427719387358)) (.seq (.w4 365848172699652546 98452278096930742 120264313504343158 276341638256594482) (.w4 155174246010527874 99151478307883862 365003455644894982 42300120691087582))) (.seq (.seq (.w4 3026635644666334 333169756211323162 75086561927301074 119142914753373402) (.w4 155171651735722106 62982287434386758 62278243507832570 25545780488243970)) (.seq (.w4 100568074458697010 201015420886388486 157845603980218702 129272354784879834) (.seq (.w4 155166660781217614 99856364054711614 62841210651740662 99151469717686946) (.w4 135322163866568454 110876872452017714 271835118035862141 328414629288545626)))))) (.seq (.seq (.seq (.seq (.w4 160796319392928638 110839278479282642 292808474226002730 2041310167375562) (.w4 308576042226352214 159952164981647230 33426225204367806 116461051490929970)) (.seq (.w4 155174246019173238 62705386615934278 62841210643613426 296324708083895042) (.w4 117875773745637302 82968445482638690 229052777119819238 155314957516613494))) (.seq (.seq (.w4 63549811546066246 62982214406833930 39196075830216442 150669881547752878) (.w4 98597775478689974 115339398106032054 126737293320067438 365850848457592346)) (.seq (.w4 296324699493698674 231725311843437878 150523341875904514 357695465861352830) (.seq (.w4 120262346588068207 252807842897793166 239612894926016746 3878409462156658) (.w4 159812290808189110 270008776832157130 128986863736917466 214705224339102370))))) (.seq (.seq (.seq (.w4 72836389864810566 296324699493698674 45952669108601850 357687399801359662) (.w4 125334973395802967 363036425018213238 62983447209774746 118715754638149370)) (.seq (.w4 246266336002902934 124212075579641245 123363729653304742 104359920893889978) (.w4 296324699493698674 357685729019233274 29768759902116695 157842773402129574))) (.seq (.seq (.w4 74811258817287638 239889026854356942 246224314064904970 62709716163565934) (.w4 62983129220712178 118994639749580538 77440439485386 292668200642749910)) (.seq (.w4 121529971576604106 223985591878101126 85051565879788826 82967530441083270) (.seq (.w4 351214294623030806 126880448871075338 127019450976374230 183630946750238254) (.w4 64816165559668185 48910028117609262 100708743507290062 72836389864803222))))))) (.seq (.seq (.seq (.seq (.seq (.w4 117313739656333054 351256502237725114 129130491772867217 72842815318467338) (.w4 119002589516596990 16677867303928778 214107623658297566 131523007596792622)) (.seq (.w4 183602771765563094 117305171153585218 107173820368889802 63545580948621054) (.w4 62701473966917386 19356281860196082 33989145018959242 52152171035957874))) (.seq (.seq (.w4 223987421517906630 150669881547752942 53455977202258102 299563538886364717) (.w4 118994587983750242 340804759436990906 67768809688073674 24989947295237886)) (.seq (.w4 150525579576413046 304733478008328378 322647772425164738 351213797572545742) (.w4 104359921002416606 67768809472858554 99432953284594802 95777738546546414)))) (.seq (.seq (.seq (.w4 98595653704812278 189366175440375142 223987353042224218 322686792426786242) (.w4 196684602250956449 128849003913091010 229903713211449818 189366175440380882)) (.seq (.w4 120691383483827290 67768740741057862 296324699493697558 24985450696999930) (.w4 123922367330068614 339785328881248414 101798390691203366 184017296449933674))) (.seq (.seq (.w4 129837301717601490 118712327095264354 294358085486054662 134483812086907854) (.w4 312511658171376594 365851647252303298 62841210643615038 35828829807386854)) (.seq (.w4 149016731551733982 253407711226958485 263678571469672678 61574053715191610) (.seq (.w4 43735508139183422 357688216026943021 133355322378588391 62982248963575238) (.w4 253443948091213562 365851179376250625 346152109803218627 349108481800477730)))))) (.seq (.seq (.seq (.seq (.w4 243690657213387110 187674709927855402 365854116849460910 62702191160266054) (.w4 258886723922233074 42715114081026054 61152094423154706 71564915572758)) (.seq (.w4 298153960583922346 223984805925425602 270613921734527862 53554507814474313) (.w4 82412168606748182 216948025975967022 104358481968563142 127723147008085462))) (.seq (.seq (.w4 112101049800527266 63545580948621054 62701473966917386 365003438682212082) (.w4 124669146178716666 125328711306647493 351214175443947162 72842815331304390)) (.seq (.w4 117313739656333054 351256502430794202 357544493284661641 230880517623716402) (.seq (.w4 122093574668878930 16684786212215510 233423907129065914 24984544225199386) (.w4 3730151328125370 219006845911538 24558711084614318 24699452885632518))))) (.seq (.seq (.seq (.w4 233836069194368090 148975512932124106 365005826616656890 99544847039663366) (.w4 127448866050352746 124064165656077934 299562928918563618 336580865584861542)) (.seq (.w4 243690657173152914 120543074011386074 348401379801242330 258887896212119050) (.w4 24558698161047178 298159505172398766 365858240126322122 62559727095057734))) (.seq (.seq (.w4 62983245216811798 63404177777690362 223984805896593638 105528847692532598) (.w4 290982756775435473 39617605119968450 119276063087068250 120683489357139226)) (.seq (.w4 75797137273882326 225676395946648022 134622487901970994 111262809389989890) (.seq (.w4 214698111617928782 121530469806444066 62983447048293694 62278243507832570) (.w4 232042847422977378 0 0 0))))))))
def a22 : List (Nat × Nat) := [(2001,370269420795310122240657133423275154743301),(1741,4315539962847639308380851933931760852194697221),(401,234135372471528137507777354175355111391236),(2527,526799311871047242869065394452339898851333),(2080,82210534757965191243243524),(787,19435464176814472461439236215081601514447663213561837615546385),(733,628946385338586867311184003118),(1892,2442186156537566272694976265074297964700221445),(1704,12756327512593600629330120811776408152866628897938734055653381),(901,596215584663299539165711026122893191200796),(1304,4138921039729429064319552333206813702587908131302213822404509272960348883206101731575010137604101),(2547,37636488484603139635895230187504943267919373238296),(2328,4888570806229318292591438074093706),(1058,345766931963730493690448223843596133072901),(310,396627981828380046951374362448554833612573662857502752),(1081,40047172057014811069326880914207735836),(749,345766931963730493690448223843597542703120),(281,155655680287411924856527682058956698198197125918097412),(1648,20405913268748784249359221432081292536616128842181010618679985576396906398688613308659150515606762015841459503108)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 24989947452786417 123922367154825350 104363683113274726 357695491548063814) (.w4 128851722680441283 134763225368297934 62841210616355038 357695491537969382)) (.seq (.w4 273523920921991619 35818453254216070 294748353053787862 377111574261596726) (.w4 196687170597097066 64818480363146738 128849055452694606 232006795653750974))) (.seq (.seq (.w4 121530469881939670 62841210616350598 35828829807386854 365850882790201566) (.w4 58907157086709686 20055094238323342 229903034533872734 34270671506967870)) (.seq (.w4 327711202883110610 119276209152265518 19921851745345119 39204386576203778) (.w4 331934982081158750 14566809053629938 62841210643616058 296324708083895042)))) (.seq (.seq (.seq (.w4 34272587072471750 134763161038554834 119563331923550530 279480383500920990) (.w4 179379027815637177 131807188463462878 100559098028434378 127307759446853426)) (.seq (.w4 61438929605435142 134483812086907854 123923423775234498 365848194187594678) (.w4 62420784901198138 62841210611631850 365005826431328486 340765191310088414))) (.seq (.seq (.w4 150523341774325434 122518067740580283 239753731221163378 1619789158492570) (.w4 3729610181771266 34135912867496502 121530469914184958 102951390493477862)) (.seq (.w4 24989947295762190 180823403972858298 31177204360351349 119282119101451566) (.seq (.w4 127863691445207750 232615048773043190 263679628116043221 633728912399910) (.w4 232569895692599298 3871687645662414 129270778536854518 127866560237210078)))))) (.seq (.seq (.seq (.seq (.w4 135744492574807058 155308553942280326 62983447048296670 357687335555630842) (.w4 45529945474503699 355151986277421718 43559723875766462 81434753172598)) (.seq (.w4 340799463866043694 271141678591312970 34271470685986554 119278670068257810) (.w4 365005826431328486 134901763967621342 11721914197944478 357269409365557250))) (.seq (.seq (.w4 186443033672090310 223139659351523977 374721811457186398 175851493848980174) (.w4 298152976822108222 349522598274077874 119562013369377186 365005826431323518)) (.seq (.w4 134901763967621342 127830342091090078 15551988652382166 62982248811012514) (.w4 214741138793498362 53833783883400729 215742790962958 276346367233165714)))) (.seq (.seq (.seq (.w4 328413035870623206 119135359967497922 298721987137962850 70304906114436726) (.w4 129271285149665074 16255689118522906 155174245695029690 159667443005721926)) (.seq (.w4 117307705317724606 357691162435453902 119137851048498647 45117036169996606) (.w4 121531556728999258 99151478307883066 24989947295500038 129274218834756558))) (.seq (.seq (.w4 23830724085491870 247311680593011662 73961117287384762 132936979554045278) (.w4 24137207360848874 3729610013606406 357271213374767670 122516122074160666)) (.seq (.w4 126181288169509998 127860452714548826 34275580757354190 98592127587653590) (.seq (.w4 133775855470973378 365851647328194002 67768809458700602 62982287434385430) (.w4 62278243507832570 63404177761306786 192601179166018306 296324690903501474))))))) (.seq (.seq (.seq (.seq (.seq (.w4 223994851811328710 122517340583733174 121255978571338086 234268332125398162) (.w4 17101471239441778 32723006029503290 211125560606730 24137228747735730)) (.seq (.w4 298152483150437334 119278730196756638 19782660225828598 237217918002074042) (.w4 77758525351855562 223994851811328710 258612205465479094 103231710178509490))) (.seq (.seq (.w4 365009511562412982 129831262990926515 100699651055884230 16681277278588402) (.w4 158968772012084486 365856242942805718 62841210616352062 365009511521132774)) (.seq (.w4 264667469528147894 74064584443310 151507576506360978 158967105585752558) (.w4 365847841976950970 33425915954269510 77758065967825886 253222667975075974)))) (.seq (.seq (.seq (.w4 237253098151282118 363036326233184321 39058392050636718 112101049800528650) (.w4 365003696127544294 30473640307164126 118718606525667394 16959376336686594)) (.seq (.w4 64816852714720518 3737195044735790 231733416512135450 121530469895971234) (.w4 62841210616352062 365003696127549670 103237783221502942 124485317200515522))) (.seq (.seq (.w4 135787407890907826 161216380062604081 211842980188634 62003086659755546) (.w4 250727737808326406 135749199798796394 124487181239521730 33426216511409914)) (.seq (.w4 24984553098512546 77799482468797302 131945232980187065 203334611741644434) (.seq (.w4 129136277229211133 203304443860815574 107882489773752786 62841210616357046) (.w4 78411075363046 365848194097422090 103231052958600518 365009511521650850)))))) (.seq (.seq (.seq (.seq (.w4 38495780337330102 121250124466430706 15280791526118946 1481310786227458) (.w4 7531111393856846 233556926386471222 328692410496909334 24704048693191826)) (.seq (.w4 121105865030173370 233839982184829610 292804952263040562 107176337153401114) (.w4 63546117819533054 159951709877241610 263532143114649750 35819282332188674))) (.seq (.seq (.w4 365003438517594270 77760612678047966 122517340785715126 233558644483365590) (.w4 121105865120621714 19914417132601958 231732828282097870 62702260040964514)) (.seq (.w4 159951709877241586 279575023010775678 119567661158696394 3454904245093062) (.seq (.w4 294680031975770998 159951709858894785 156158805986214038 117313507685770330) (.w4 121255398735027894 258894038298463602 211168762855474 178104028378239206))))) (.seq (.seq (.seq (.w4 33425757110870006 62559727092965558 22452510771847398 279575023010776154) (.w4 119567661158696394 3454904245093062 294680031975770998 298157907493461553)) (.seq (.w4 122231554518360190 71595012071606 159949746804432650 365003438517594270) (.w4 103237783182444706 125617994650256843 128845172935820378 72835290559488698))) (.seq (.seq (.w4 63545580948621054 62701473966917386 35828829807380210 365850985793259222) (.w4 152637710285776822 225673758726232754 128851692614132634 119284120287914486)) (.seq (.w4 85359204449060886 95777738547595022 365003438464501494 133208546034254842) (.seq (.w4 357693464538713634 21040415729688895 24990729272754178 377986729420721390) (.w4 9084454979306593 213713709333291930 159390061374934606 278896958))))))))
def a23 : List (Nat × Nat) := [(1633,21104029927427614316866837758441947140),(1943,131652468100768306950787891456119360705002780081570590049551384623),(1646,34064956308149229006072474093551460357),(1652,16070937647399154153272821231853847250029328596027077011169308),(1324,309508888504570881156868972549),(169,239480017382083543773580342819867882843012564338720774),(1685,6510849096038957375224868526989323),(1218,1846887999821026314570324203302781027671596439257696353300876028665888),(552,628946385338586867311184003088),(1444,37636165123797760333246245299611891646161381195800),(1965,5753699802413218259281850485202535497506889740),(370,5152328788693703617013219354206287),(2676,1304293156397551490321625387330270405040033401728735343139585932795909),(2685,95044010185186268707233490683886720266345997930651652),(2127,9379836201089100113223898842305279875433124100861986564810856742890746246330532934480849349686001048338436169684961575706628)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 111257093031928125 131811728216762446 34129878284832290 119567635466355638) (.w4 62983447048293694 63404177761306362 62559727071073634 104359998007353574)) (.seq (.w4 299563847821231830 223994877533556470 320496325812226210 163758330595313650) (.w4 329406212759424546 128848840922309750 297457780651268794 42863552723099726))) (.seq (.seq (.w4 117868254253875770 178104487936589826 104360951472391894 155174245804745026) (.w4 71708853512899910 62841210620282938 296324708083895042 116469400906957510)) (.seq (.w4 223984805896587426 77099874954578806 120123468797383473 184017378055884530) (.w4 331931657716569190 259452564206325326 365851166464610030 102107270558454074)))) (.seq (.seq (.seq (.w4 62420110538508030 63122694207506154 34273308616887578 279860066917099654) (.w4 35856523941839866 56506108039600601 61433006964546662 365858240025921678)) (.seq (.w4 103239990970879302 201995072854231202 45533497621023994 269301512555273078) (.w4 5278263553097730 157283079194224310 116461034216817842 194964670622273986))) (.seq (.seq (.w4 151644650262823166 270294848598773986 374717507787621430 1619570130098466) (.w4 78900998504650 348685169876079066 63264526929166790 135319200429049602)) (.seq (.w4 159807480562909750 302938489840673050 77761171131931990 52147356310773990) (.seq (.w4 365005826431330462 129232687567935710 72660369612566 21611130845601162) (.w4 70865025647056746 175575018408578394 191055278795072630 155173889311049438)))))) (.seq (.seq (.seq (.seq (.w4 102107270558453118 62841210625657830 62278243517007774 192601179166018306) (.w4 118010293157300898 98445978439713478 355723100708209206 134901764027515854)) (.seq (.w4 365851003051124870 70305046685132726 129271439960115286 127863076958176234) (.w4 74103022945108422 63264526878705406 116469400842995458 264243879430262042))) (.seq (.seq (.w4 119563331894446242 52147356274993286 279548966605629598 298020073500377090) (.w4 118853872207858766 19914417137721654 299560790120145178 264238764280318702)) (.seq (.w4 134901759672909922 24983277260965322 119567661465275254 357693369917312382) (.w4 298444656754985847 292954554726286622 285067723633266322 120266108813905094)))) (.seq (.seq (.seq (.w4 329406122705234090 365858239996693874 62423911639224638 63404177777690346) (.w4 118153994210844902 70726613706678 3593425422587850 117024628437614862)) (.seq (.w4 318703982207795662 165586908663975638 62559727071073634 249362560766910694) (.w4 120270781741211137 114780671090298514 119135445963841030 95777738599899134))) (.seq (.seq (.w4 122380289236862710 117023898133926330 365850251570381214 159957254406084830) (.w4 135143619129190534 303082259366877010 62702199961494982 62983511504783090)) (.seq (.w4 155314227367315194 296324716674091886 336574146966169526 336620052637486334) (.seq (.w4 126597268796018201 62559727071073634 164983385454485734 338835886640011434) (.w4 114211742562454718 62419985984456446 62559727071069930 63546117905655262))))))) (.seq (.seq (.seq (.seq (.seq (.w4 95395748668180234 78605471468560617 163896924887786942 64814662296610138) (.w4 100418991883750130 292949864734859550 303082259360452242 25272650691971734)) (.seq (.w4 155174246019173662 67771936194892094 62841210624346134 62419483486783390) (.w4 63404177777690346 357687477127553254 114775092085557443 119134286322670438))) (.seq (.seq (.w4 9499890254025606 34135912867495998 192602961629882502 296324690903501474) (.w4 249316935364316566 357691162436242294 121248943473328191 191476146860135558)) (.seq (.w4 22451707579928210 121104611215484030 231724908402117942 365858240117543098) (.w4 81423472567193918 102951390493477862 103239990821324558 123605185193511106)))) (.seq (.seq (.seq (.w4 357694710072675058 21891725552821375 315185657767461962 633862032393322) (.w4 122520683182497318 347280247447686422 131241378218052138 328701653390396878)) (.seq (.w4 2185294468423962 117167530335602882 119567661465279406 88038134517796222) (.w4 62983511504784498 63404177777690362 62559727071073634 159951305988317414))) (.seq (.seq (.w4 121255762696578998 273815776676879262 296324716674093374 129102455569580982) (.w4 298163130354827366 119567661465282558 98590237841758430 56090578742847487)) (.seq (.w4 775050516700710 39759558083674130 31315416329028698 213992418358136318) (.seq (.w4 127725796945628758 115061596312643582 98591930246040986 95353619173805714) (.w4 121537986072347342 62841210648332166 102954212324484574 33434196597081870)))))) (.seq (.seq (.seq (.seq (.w4 357695465861352702 332776799955232767 107176332904179142 102951390493478062) (.w4 63264526879229710 62701473966917378 357688061405103858 131248469052130415)) (.seq (.w4 291503518151806414 13584936460288930 123219435605920310 348398661314347450) (.w4 222157804208722258 338835993989947818 112106551419800470 62983511504784202))) (.seq (.seq (.w4 62701473966917370 155314227367315186 296324716674091886 156053605905927426) (.w4 12886510409679229 115057022061053214 98589116868660634 3593567040114322)) (.seq (.w4 32584304147104034 360224673386791486 159951726891828150 121530470110275718) (.seq (.w4 340201266162112734 117027003411663602 107173506553948318 102951390493478062) (.w4 103239990821324558 270994020740605878 120264047427135446 156151879171776714))))) (.seq (.seq (.seq (.w4 303225698379700194 114781762207688134 101686256389529922 62841210654886886) (.w4 62559727071073634 102954212545990038 116469314726725390 15273309582068994)) (.seq (.w4 25555019000126382 357687898128984198 210058971455717471 133634250362396938) (.w4 365010284587196838 62983511516326046 103241356675843834 63404177777692990))) (.seq (.seq (.w4 357687898028843238 49196013775133615 276619698718703622 89589386415382658) (.w4 119842736711737274 120551814426857834 363183472066762922 114774606787585578)) (.seq (.w4 119279756923314498 89723419538820210 99151478307884206 95777738547332870) (.seq (.w4 341081037561464566 63546117905648502 25547408497903370 2040786071787742) (.w4 83468570 0 0 0))))))))
def a24 : List (Nat × Nat) := [(1877,341700770208818483584716611601),(733,76775681804026717201072266),(2047,1967589345727751356449900244213771),(677,77078356138414680573345930),(2335,3335091970639922227329945422750066797137070114223365242896),(283,42374274412023283500755420622411251728),(831,4888570807741065876418785555365904),(1771,40047172057014811659622691271772422190),(636,12706331392290264995484108536777727175607959063847270936002564)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 357695465801714161 122514799246739955 49053502405414486 774105802942282) (.w4 5418575837855750 16819420768829590 192602901729709414 296324690903501474)) (.seq (.w4 3026876203205334 365007557557551162 277608747011647414 129130281341488390) (.w4 332217741309192346 89583416397991682 231733373467165246 159955764161086390))) (.seq (.seq (.w4 114212180649126046 63264526878705406 62701473966917378 103234682458670834) (.w4 365006247338642670 27345867054455006 26248067711959830 131804370849039202)) (.seq (.w4 111543678789815990 81839315568238522 215122037802995022 128849236058249386) (.w4 343762398787865238 299563246607345054 319970792520099902 117026775676689326)))) (.seq (.seq (.seq (.w4 119561231900027014 107174700600858846 99151478307884206 95777738547332870) (.w4 341081037561464566 63546117905648502 117069321874900746 35684025230106905)) (.seq (.w4 119004178687790498 363183472090481774 62559727095064734 62983511504784498) (.w4 63404177777690362 117023984020300006 357689208094009478 91277879901333587))) (.seq (.seq (.w4 193591195021549478 15552899313116278 127720467149295362 340799459479060482) (.w4 155167674519591354 114211574977334654 63264526878705406 62701473966917378)) (.seq (.w4 155314227367315186 296324716674091886 335452676475257542 129126763886216182) (.seq (.w4 365850251462648674 297142458320096510 331232243783115038 101685522023256618) (.w4 62841210654886102 192601179166018306 296324690903501474 224977161275811766)))))) (.seq (.seq (.seq (.seq (.w4 39758342608454014 122520683363107930 284219745619902906 130112755031015934) (.w4 210342181550099966 328421037428777782 285070562375438870 64812042276638398)) (.seq (.w4 118994587965656622 107173820141343034 99151478307884206 95777738547332870) (.w4 341081037561464566 63404177777692990 335448565961531622 298152976822240246))) (.seq (.seq (.w4 365006247463822838 46098362891308390 103235026076896854 241544347191552158) (.w4 253257112585045446 159808180555948250 120687277772702262 52010230777290971)) (.seq (.w4 132789791219450698 303223052652587026 119002576687269606 119278669970343198) (.w4 192601170575821798 341079212200495778 63404177777692990 159818557048430822)))) (.seq (.seq (.seq (.w4 3877116403452658 103235026076896854 341930826956482718 348923537523413442) (.w4 298152487318267106 363177166888183286 63264526964697246 62701473966917378)) (.seq (.w4 159951306150315762 22454674551056310 15558555860533250 120545316265460002) (.w4 365857591754163310 62983511504784710 63404177777690362 62559727071073634))) (.seq (.seq (.w4 24984054655557862 365003696253243838 357684440680301534 245236660713849967) (.w4 13871896110235662 271271901908500866 117164270455424286 62841210634833214)) (.seq (.w4 159953032561107174 237213150457957682 357685089042891742 132786724475013707) (.seq (.w4 303223052653373458 213570330546734822 62983296767699102 62701473966917370) (.w4 155306969076270834 296324716674091886 34843667396756166 357687335388649694))))))) (.seq (.seq (.seq (.seq (.seq (.w4 135466659516159927 213995321954206538 16959376336686590 92679577024403382) (.w4 114210539938189626 63264526878705406 62701473966917378 155306969076270834)) (.seq (.w4 296324716674091886 64812622044666454 119556610407992878 231733373502426574) (.w4 121533656658543542 117034304879536262 365677698138974366 127725788421228666))) (.seq (.seq (.w4 3737194962816462 363174108971475226 296326490547759262 365006247338118006) (.w4 363219188881365214 299705126474031305 120551814560681274 114781912335589802)) (.seq (.w4 112102145017192770 102951390493478062 63264526879229710 62701473966917378) (.w4 103234682458670834 363181152505236718 365006324832865534 115056363846084534)))) (.seq (.seq (.seq (.w4 133634370821891298 114213207342514274 63264526878705406 62701473966917378) (.w4 103241356675843826 63404177777692990 117034304976658662 357695465764100318)) (.seq (.w4 120260495445622883 168683932274069078 98456745921423514 2045338714186978) (.w4 231733373752642034 118853829003248178 363176643032449122 119561231900021186))) (.seq (.seq (.w4 62983142148869502 63122694207506170 24984505609298150 357691162435456254) (.w4 317857466438815003 123927967761768178 156151252074832698 222164281019403598)) (.seq (.w4 104367188069393862 118012496696118462 365858240086344390 107174700705059130) (.seq (.w4 99151478307884206 95777738547332870 341081037561464566 63546117905648502) (.w4 117069321874900746 186975339073442453 774290272097906 220894358006864950)))))) (.seq (.seq (.seq (.seq (.w4 61998546703946170 220924078962052354 131099755717135997 62983511725774286) (.w4 155314227367315194 296324716674091886 292498198513788222 163617438618946906)) (.seq (.w4 225679303678830142 62983129263968570 63122694207506170 62559727071073634) (.w4 120687269001240806 39199941067738370 77328783574230 34280666012919254))) (.seq (.seq (.w4 61995338325764230 365851664591031550 88598227178071990 317436070231869242) (.w4 236369429993824426 184726240718684178 120269287135843442 163617438618948118)) (.seq (.w4 155166716636632574 107174700578442622 99151478307884206 95777738547332870) (.w4 155314227311609590 296324716674091886 117166967790439782 22452201524760718)))) (.seq (.seq (.seq (.w4 150669881547752210 365003721888573526 365853936529114850 149720418993513790) (.w4 107175306276972713 357693369767233278 213997005485411303 127019536882403122)) (.seq (.w4 62841210611631450 107175104246915302 39198540975508210 150669881547757906) (.w4 119567635387459670 223987284040548794 39241490879156378 213996348347456897))) (.seq (.seq (.w4 129551222731769650 149678354109369882 228066296139154414 149538179457417218) (.w4 62841210611633478 63404177761306950 62701473966917550 98587381815510770)) (.seq (.w4 34270053346774274 223987284040558726 250409288539515038 159670410942812402) (.seq (.w4 335451876339847614 119141132401057026 120268127351281022 3588812408164594) (.w4 69181574711418346 117164433692633174 117202246653126814 0))))))))
def a25 : List (Nat × Nat) := [(2025,1575596247934436063383016966092333552904875900058151936011),(2102,11693094812748649711207162273738341757094599966724),(658,23295425617047419134975627828062295088707458555915),(831,72845381613687662428897404),(1569,17678427294258090573624991288527411657582557944164622383939594),(761,633902378027382638872192483466),(1084,174245509739978160772133345193169896554500),(832,4572866724650284136993600701890125143708426642523198855875692577217355402829312899130392437841926)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 62841210654887169 62559727071073634 365003721988055270 117025113612947906) (.w4 98589881317529822 117210059183426846 185282881451527641 98590516985794054)) (.seq (.w4 130681284258993299 62841210611639138 186513764451557606 124765108439942010) (.seq (.w4 128989762871171010 11756865277857334 150669881547751674 62841210611634358) (.w4 8842193145503974 352656949651902021 152633613625399561 215122222487773474)))) (.seq (.seq (.w4 198091921285254498 269452682809254754 117169012093034778 365850109704080578) (.w4 101684735917886790 192601170575821998 122373155296316066 102954212324484574)) (.seq (.w4 34278621527213838 117025113612947906 365009511513525534 361913015113066422) (.seq (.w4 123648649152500266 365850706628251054 62841210654886730 192601187756215150) (.w4 296324690903501474 118195221618166646 40185155222185857 119566896621224574))))) (.seq (.seq (.seq (.w4 28365906442686910 54961904101688070 100418360785050162 46095382285717074) (.w4 62982248795678502 114917036326192890 192602987442545066 296324690903501474)) (.seq (.w4 318703793115080630 21895595252846010 352382760583962 58478236795469838) (.seq (.w4 50878244917159058 16677398925345350 241157266166579662 363323539535504218) (.w4 151930738058268886 271131456504008930 119567661183077662 34273308689763734)))) (.seq (.seq (.w4 159673516319509758 326409026715849150 343614574402151666 62841210654888250) (.w4 99151495488277358 122380289237387014 82124096830416822 113648792776937090)) (.seq (.w4 348406138895666374 223988448259673374 99151478307884206 95777738547332870) (.seq (.w4 341081037561464566 63546117905648502 118195221781743370 38917834715762257) (.w4 113649157621746882 119278945146181118 122373163886513326 63546117905655262)))))) (.seq (.seq (.seq (.seq (.w4 128609795920037642 160517099209825729 122376874833939770 223706310485968142) (.w4 165156153702420142 125333263998850094 127017561115525594 44270695498326882)) (.seq (.w4 49474220056707386 11758892765352762 120261551763686750 276338064828203578) (.seq (.w4 149823614299217950 121531556535144598 62841210654885766 192601179166018306) (.w4 341079212200495778 63546117905648502 271135648527877898 271276381468561858)))) (.seq (.seq (.w4 34273227329969914 223987284040558726 128953733737024242 303226222360462874) (.w4 233838972625028146 52007138505730134 215120921225269490 62983129272619562)) (.seq (.w4 62701473966917370 159670410994190066 271275191762620862 24141360760954618) (.seq (.w4 318418573898089978 61998014093004102 223994851824174030 40155087323736222) (.w4 119566896761602050 116181861356185047 50883733951947922 117305192725677202))))) (.seq (.seq (.seq (.w4 340800447628122822 19914468715471714 89722371583189274 122380289237124862) (.w4 271135648365742966 271276381468561858 34273227329969914 223987284040558726)) (.seq (.w4 318703793044432822 271274246938365370 119567661183082234 365006247346768758) (.seq (.w4 62040963762034910 129973155921071781 125750923877226482 8377460752977446) (.w4 67772971342433582 62419212890343166 126981488749774570 335452633309844574)))) (.seq (.seq (.w4 26670842931645598 49614957697237006 329406260090047862 27662503744709750) (.seq (.w4 20058762158343262 289294340482859010 365851699003333258 62983511495610682) (.w4 63122694207506170 62559727071073634 155306969076272534 296324716674091886))) (.seq (.w4 24985781227422670 63448338744158342 365713723030578269 184446878862217422) (.seq (.w4 119567661385195034 122233659109089510 159812290776859598 223994851738456514) (.w4 298303102364919734 347135794943694818 365893450459194686 0)))))))
def a26 : List (Nat × Nat) := [(1316,164566526632979126994967638045619151718572326794365099302749192220),(159,279054472086545788009483293830155027726381),(839,40047172057014811659622666531351412752),(323,1718841421808876941720499586260366377344288896251325786853760271908890),(2421,61962540007020236567543812),(440,40047172057014811659622676428365447184),(450,180356611852075894844643908018619640877273913806282757),(2541,22016165668116948923606905876659305258904061337604),(2599,519503611165048199335848148477208950701241119391860554219072163469466904446822342880248553476)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 57 then (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d24fa09f393e627ca4f909f193e227c23fc07738dbb1aa4339058e0b0e151e2a385468a7414c8298c51e0a31145824b847d08ab108c1ca433406650cbe150029f853e0a7a14f029d853a0a720bf816582b104dc07c40c90045 else (if page < 2 then 0x287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa else 0x28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a)) else (if page < 5 then (if page < 4 then 0x297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a else 0x29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba) else (if page < 6 then 0x2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa else 0x2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c))) else (if page < 10 then (if page < 8 then 0x2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c else (if page < 9 then 0x2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc else 0x2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc)) else (if page < 12 then (if page < 11 then 0x2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c else 0x2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c) else (if page < 13 then 0x2df85becb7d16f92df05bdcb7b16f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc else 0x2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d else (if page < 16 then 0x2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d else 0x2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd)) else (if page < 19 then (if page < 18 then 0x307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd else 0x30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c211841308060fcc1f183d) else (if page < 20 then 0x317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e else 0x31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be))) else (if page < 24 then (if page < 22 then 0x327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff else (if page < 23 then 0x330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d32986528ca49948328e6518ca2994432866508ca09940 else 0x338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981)) else (if page < 26 then (if page < 25 then 0x340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1 else 0x34826900d1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01) else (if page < 27 then 0x35066a08d409a8034fe69f8d3e9a7c34f669e8d3c9a7834ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50349e6938d269a4c34946924d241a46348a6910d219a42 else 0x35866b08d609ac0357e6af8d5e9abc35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98352e6a58d4a9a9435266a48d489a90351e6a38d469a8c35166a28d449a88350e6a18d429a84))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then 0x36086c0cd811b0136006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b38d669acc35966b28d649ac8358e6b18d629ac4 else (if page < 30 then 0x36886d0cda11b4136806cfcd9f1b3d36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d36186c2cd851b0936106c1cd831b05 else 0x37086e0cdc11b8137006dfcdbf1b7d36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4d36986d2cda51b4936906d1cda31b45)) else (if page < 33 then (if page < 32 then 0x378a6f10de19bc237826f00ddf9bbe377a6ef0ddd9bba37726ee0ddb9bb6376a6ed0dd99bb237626ec0dd79bae375a6eb0dd59baa37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b96372a6e50dc99b9237226e40dc71b8d37186e2cdc51b8937106e1cdc31b85 else 0x380c7014e021c0338047004e001bff37fc6ff4dfe1bfb37f46fe4dfc1bf737ec6fd4dfa1bf337e46fc4df81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd737ac6f54dea1bd337a46f44de81bcf379c6f34de59bca37926f20de39bc6) else (if page < 34 then 0x388c7114e221c4338847104e201c3f387c70f4e1e1c3b387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f383c7074e0e1c1b38347064e0c1c17382c7054e0a1c1338247044e081c0f381c7034e061c0b38147024e041c07 else 0x390e7218e429c8439067208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038de71b8e369c6c38d671a8e349c6838ce7198e329c6438c67188e309c6038be7178e2e9c5c38b67168e2c9c5838ae7158e2a9c5438a67148e289c50389e7138e269c4b38947124e241c47))) else (if page < 38 then (if page < 36 then 0x398e7318e629cc439867308e609cc0397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4396672c8e589cb0395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98392e7258e4a9c9439267248e489c90391e7238e469c8c39167228e449c88 else (if page < 37 then 0x3a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8 else 0x3a90751cea31d453a88750cea11d413a8074fce9f1d3d3a7874ece9d1d393a7074dce9b1d353a6874cce991d313a6074bce971d2d3a5874ace951d293a50749ce931d253a48748ce911d213a40747ce8f1d1d3a387468e8c9d183a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d08)) else (if page < 40 then (if page < 39 then 0x3b127620ec39d863b0a7610ec19d823b027600ebf9d7e3afa75f0ebd9d7a3af275e0ebb9d763aea75d0eb99d723ae275c0eb79d6e3ada75b0eb59d6a3ad275a0eb39d663aca7590eb19d623ac27580eaf9d5e3aba7570ead9d5a3ab27560eab9d563aaa7550ea99d523aa27540ea79d4e3a98752cea51d49 else 0x3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e3b3a7670ecd9d9a3b327660ecb9d963b2a7650ec99d923b227640ec79d8e3b1a7630ec59d8a) else (if page < 41 then 0x3c127820f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd63baa7750ee99dd23ba27740ee79dce3b9a7730ee59dca else 0x3c947924f241e473c8c7914f221e433c847904f201e3f3c7c78f4f1e1e3b3c7478e4f1c1e373c6c78d4f1a1e333c6478c4f181e2f3c5c78b4f161e2b3c5478a4f141e273c4c7894f121e223c427880f0f9e1e3c3a7870f0d9e1a3c327860f0b9e163c2a7850f099e123c227840f079e0e3c1a7830f059e0a)))) else (if page < 49 then (if page < 45 then (if page < 43 then 0x3d147a24f441e873d0c7a14f421e833d047a04f401e7f3cfc79f4f3e1e7b3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e673ccc7994f321e633cc47984f301e5f3cbc7974f2e1e5b3cb47964f2c1e573cac7954f2a1e533ca47944f281e4f3c9c7934f261e4b else (if page < 44 then 0x3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f5a1eb33d647ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea73d4c7a94f521ea33d447a84f501e9f3d3c7a74f4e1e9b3d347a64f4c1e973d2c7a54f4a1e933d247a44f481e8f3d1c7a34f461e8b else 0x3e167c28f849f083e0e7c18f829f043e067c08f809f003dfe7bf8f7e9efc3df67be8f7c9ef83dee7bd8f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf3dbc7b74f6e1edb3db47b64f6c1ed73dac7b54f6a1ed33da47b44f681ecf3d9c7b34f661ecb)) else (if page < 47 then (if page < 46 then 0x3e967d28fa49f483e8e7d18fa29f443e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c9f383e6e7cd8f9a9f343e667cc8f989f303e5e7cb8f969f2c3e567ca8f949f283e4e7c98f929f243e467c88f909f203e3e7c78f8e9f1c3e367c68f8c9f183e2e7c58f8a9f143e267c48f889f103e1e7c38f869f0c else 0x3f167e28fc49f883f0e7e18fc29f843f067e08fc09f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f683ece7d98fb29f643ec67d88fb09f603ebe7d78fae9f5c3eb67d68fac9f583eae7d58faa9f543ea67d48fa89f503e9e7d38fa69f4c) else (if page < 48 then 0x3f967f28fe49fc83f8e7f18fe29fc43f867f08fe09fc03f7e7ef8fde9fbc3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa03f3e7e78fce9f9c3f367e68fcc9f983f2e7e58fca9f943f267e48fc89f903f1e7e38fc69f8c else 0x40168029004a008400e8019002a00440068009000a0003ffe7ff8ffe9ffc3ff67fe8ffc9ff83fee7fd8ffa9ff43fe67fc8ff89ff03fde7fb8ff69fec3fd67fa8ff49fe83fce7f98ff29fe43fc67f88ff09fe03fbe7f78fee9fdc3fb67f68fec9fd83fae7f58fea9fd43fa67f48fe89fd03f9e7f38fe69fcc))) else (if page < 53 then (if page < 51 then (if page < 50 then 0x409a8131025a04a40928121023a046408a8111021a0424082810101fa03d407880ed01d2039407080dd01b2035406880cd0192031406080bd017202d405880ad01520294050809d01320254048808d01120214040807d00f201d4038806d00d20194030805d00b20154028804d008a010401e8039006a00c else 0x411c8235046208b411482250442087410c8215042208341048205040207f40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f40dc81b5036206b40d481a5034206740cc8195032206340c48185030205f40bc817502e205b40b4816502c205740ac815502a205340a48145027a04e) else (if page < 52 then 0x419e8339066a0cc41968329064a0c8418e8319062a0c441868309060a0c0417e82f905ea0bc417682e905ca0b8416e82d905aa0b4416682c9058a0b0415e82b9056a0ac415682a9054a0a8414e8299052a0a441468289050a0a0413e827904e209b4134826504c2097412c825504a209341248245048208f else 0x421e8439086a10c42168429084a108420e8419082a10442068409080a10041fe83f907ea0fc41f683e907ca0f841ee83d907aa0f441e683c9078a0f041de83b9076a0ec41d683a9074a0e841ce8399072a0e441c68389070a0e041be837906ea0dc41b6836906ca0d841ae835906aa0d441a68349068a0d0)) else (if page < 55 then (if page < 54 then 0x429e85390a6a14c429685290a4a148428e85190a2a144428685090a0a140427e84f909ea13c427684e909ca138426e84d909aa134426684c9098a130425e84b9096a12c425684a9094a128424e8499092a12442468489090a120423e847908ea11c4236846908ca118422e845908aa11442268449088a110 else 0x4320863d0c7218d4318862d0c521894310861d0c321854308860d0c12181430085f90bea17c42f685e90bca17842ee85d90baa17442e685c90b8a17042de85b90b6a16c42d685a90b4a16842ce85990b2a16442c685890b0a16042be85790aea15c42b685690aca15842ae85590aaa15442a685490a8a150) else (if page < 56 then 0x43a0873d0e721cd4398872d0e521c94390871d0e321c54388870d0e121c1438086fd0df21bd437886ed0dd21b9437086dd0db21b5436886cd0d921b1436086bd0d721ad435886ad0d521a94350869d0d321a54348868d0d121a14340867d0cf219d4338866d0cd21994330865d0cb21954328864d0c92191 else 0x44228841107a20e441a8831105a20a44128821103a206440a8811101a202440288010ffa1fe43fa87f10fda1fa43f287e10fba1f643ea87d10f9a1f243e287c10f7a1ee43da87b10f5a1ea43d287a10f3a1e643ca87910f1a1e243c287810efa1de43b8876d0ed21d943b0875d0eb21d543a8874d0e921d1)))))) else (if page < 85 then (if page < 71 then (if page < 64 then (if page < 60 then (if page < 58 then 0x44a68949128a250449e8939126224b449489251242247448c8915122224344848905120223f447c88f511e223b447488e511c2237446c88d511a2233446488c5118222e445a88b1115a22a445288a1113a226444a8891111a2224442888110fa21e443a887110da21a4432886110ba216442a8851109a212 else (if page < 59 then 0x45288a4d149229145208a3d147228d45188a2d145228945108a1d143228545088a0d1412281450089fd13ea27c44f689e913ca27844ee89d913aa27444e689c9138a27044de89b9136a26c44d689a9134a26844ce8999132a26444c68989130a26044be897912ea25c44b6896912ca25844ae895912aa254 else 0x45ae8b5916aa2d445a68b49168a2cf459c8b3516622cb45948b2516422c6458a8b11161a2c245828b0115fa2be457a8af115da2ba45728ae115ba2b6456a8ad1159a2b245628ac1157a2ae455a8ab1155a2aa45528aa1153a2a6454a8a91151a2a245408a7d14f229d45388a6d14d229945308a5d14b2295)) else (if page < 62 then (if page < 61 then 0x46308c5d18b231546288c4d189231146208c3d187230d46188c2d185230946108c1d183230546088c0d181230146008bfd17f22fd45f88be917ca2f845ee8bd917aa2f445e68bc9178a2f045de8bb9176a2ec45d68ba9174a2e845ce8b99172a2e445c68b89170a2e045be8b7916ea2dc45b68b6916ca2d8 else 0x46b28d611aba35646aa8d511a9a35246a28d411a7a34e469a8d311a5a34a46928d211a3a346468a8d111a1a34246828d0119fa33e467a8cf119da33a46728ce119ba336466a8cd1199a33246628cc1197a32e465a8cb1195a32a46528ca1193a326464a8c91191a32246428c8118fa31e463a8c6d18d2319) else (if page < 63 then 0x47328e611cba396472a8e511c9a39247228e411c7a38e471a8e311c5a38a47128e211c3a386470a8e111c1a38247028e011bfa37e46fa8df11bda37a46f28de11bba37646ea8dd11b9a37246e28dc11b7a36e46da8db11b5a36a46d28da11b3a36646ca8d911b1a36246c28d811afa35e46ba8d711ada35a else 0x47b48f651ec23d747ac8f551ea23d347a48f451e823cf479c8f351e623cb47948f251e423c7478c8f151e223c347848f051e023bf477c8ef51de23bb47748ee51dc23b7476c8ed51da23b347648ec51d7a3ae475a8eb11d5a3aa47528ea11d3a3a6474a8e911d1a3a247428e811cfa39e473a8e711cda39a))) else (if page < 67 then (if page < 65 then 0x4836906920c2417482c905520a241348249045208240f481c9035206240b481490252042407480c901520224034804900520023ff47fc8ff51fe23fb47f48fe51fc23f747ec8fd51fa23f347e48fc51f823ef47dc8fb51f623eb47d48fa51f423e747cc8f951f223e347c48f851f023df47bc8f751ee23db else (if page < 66 then 0x48bc917522e245b48b4916522c245748aa9151229a45248a29141227a44e489a9131225a44a48929121223a4454888910d220a440487e90f921ea43c487690e921ca438486e90d921aa434486690c9218a430485e90b9216a42c485690a9214a428484e9099212a42448469089210a420483e907920ea41c else 0x493e927924ea49c4936926924ca498492e925924aa49449269249248a490491e9239246a48c49169229244a488490e9219242a48449069209240a48048fe91f923ea47c48f691e923ca47848ee91d923aa47448e691c9238a47048de91b9236a46c48d691a9234a46848ce9199232a46448c49185230245f)) else (if page < 69 then (if page < 68 then 0x49c0937d26f24dd49b8936d26d24d949b0935d26b24d549a8934d26924d149a0933d26724cd4998932d26524c94990931d26324c54988930d26124c1498092fd25f24bd497892ed25d24b9497092dd25aa4b4496692c9258a4b0495e92b9256a4ac495692a9254a4a8494e9299252a4a449469289250a4a0 else 0x4a40947d28f251d4a38946d28d25194a30945d28b25154a28944d28925114a20943d287250d4a18942d28525094a10941d28325054a08940d28125014a0093fd27f24fd49f893ed27d24f949f093dd27b24f549e893cd27924f149e093bd27724ed49d893ad27524e949d0939d27324e549c8938d27124e1) else (if page < 70 then 0x4ac0957d2af255d4ab8956d2ad25594ab0955d2ab25554aa8954d2a925514aa0953d2a7254d4a98952d2a525494a90951d2a325454a88950d2a125414a8094fd29f253d4a7894ed29d25394a7094dd29b25354a6894cd29925314a6094bd297252d4a5894ad29525294a50949d29325254a48948d2912521 else 0x4b40967d2cf259d4b38966d2cd25994b30965d2cb25954b28964d2c925914b20963d2c7258d4b18962d2c525894b10961d2c325854b08960d2c125814b0095fd2bf257d4af895ed2bd25794af095dd2bb25754ae895cd2b925714ae095bd2b7256d4ad895ad2b525694ad0959d2b325654ac8958d2b12561)))) else (if page < 78 then (if page < 74 then (if page < 72 then 0x4bc297812efa5de4bba97712eda5da4bb297612eba5d64baa97512e9a5d24ba297412e7a5ce4b98972d2e525c94b90971d2e325c54b88970d2e125c14b8096fd2df25bd4b7896ed2dd25b94b7096dd2db25b54b6896cd2d925b14b6096bd2d725ad4b5896ad2d525a94b50969d2d325a54b48968d2d125a1 else (if page < 73 then 0x4c42988130fa61e4c3a987130da61a4c32986130ba6164c2a9851309a6124c229841307a60e4c1a9831305a60a4c129821303a6064c0a9811301a6024c0298012ffa5fe4bfa97f12fda5fa4bf297e12fba5f64bea97d12f9a5f24be297c12f7a5ee4bda97b12f5a5ea4bd297a12f3a5e64bca97912f1a5e2 else 0x4cc49985330265f4cbc997532e265b4cb4996532c26574cac995532a26534ca49945328264f4c9c9935326264b4c949921323a6464c8a9911321a6424c82990131fa63e4c7a98f131da63a4c7298e131ba6364c6a98d1319a6324c6298c1317a62e4c5a98b1315a62a4c5298a1313a6264c4a9891311a622)) else (if page < 76 then (if page < 75 then 0x4d449a85350269f4d3c9a7534e269b4d349a6534c26974d2c9a5534a26934d249a45348268f4d1c9a35346268b4d149a2534426874d0c9a1534226834d049a05340267f4cfc99f533e267b4cf499e533c26774cec99d533a26734ce499c5338266f4cdc99b5336266b4cd499a533426674ccc99953322663 else 0x4dc89b8d37126e14dc09b7d36f26dd4db89b6d36d26d94db09b5d36b26d54da89b4d36926d14da09b3d36726cd4d989b2d36526c94d909b1d36326c54d889b0d36126c14d809afd35f26bc4d769ae935ca6b84d6e9ad935aa6b44d669ac9358a6b04d5e9ab9356a6ac4d569aa935426a74d4c9a9535226a3) else (if page < 77 then 0x4e4e9c99392a7244e469c89390a7204e3e9c7938ea71c4e369c6938ca7174e289c4d38927114e209c3d387270d4e189c2d38527094e109c1d38327054e089c0d38127014e009bfd37f26fd4df89bed37d26f94df09bdd37b26f54de89bcd37926f14de09bbd37726ed4dd89bad37526e94dd09b9d37326e5 else 0x4eda9db13b5a76a4ed29da13b3a7664eca9d913b1a7624ec29d813afa75e4eba9d713ada75a4eb29d613aba7564eaa9d513a9a7524ea29d413a7a74e4e9a9d313a5a74a4e929d213a3a7464e8a9d113a1a7424e7e9cf939ea73c4e769ce939c27364e6a9cd1399a7304e5e9cb9396a72c4e569ca9394a728))) else (if page < 81 then (if page < 79 then 0x4f5e9eb93d6a7ac4f569ea93d4a7a84f4e9e993d2a7a44f469e893d0a7a04f3e9e793cea79c4f369e693cca7984f2e9e593caa7944f269e453c8278f4f1c9e353c6278b4f149e253c427864f0a9e113c1a7824f029e013bfa77e4efa9df13bda77a4ef29de13bba7764eea9dd13b9a7724ee29dc13b7a76e else (if page < 80 then 0x4fe09fbd3f727ec4fd69fa93f4a7e84fce9f993f2a7e44fc69f893f0a7e04fbe9f793eea7dc4fb69f693eca7d84fae9f593eaa7d44fa69f493e8a7d04f9e9f393e6a7cc4f969f293e4a7c84f8e9f193e2a7c44f869f093e0a7c04f7e9ef93dea7bc4f769ee93dca7b84f6e9ed93daa7b44f669ec93d8a7b0 else 0x506ca0d541a28335064a0c5418282f505ca0b5416282b5054a0a54142827504ca091410a820503ea07940ea81c5036a06940ca818502ca05540a28135024a045408280f501aa031405a80a5012a021403a8055008a00d401280150009ffd3ff27fd4ff89fed3fd27f94ff09fdd3fb27f54fe89fcd3f927f1)) else (if page < 83 then (if page < 82 then 0x50eea1d943aa87450e6a1c9438a87050dea1b9436a86c50d6a1a9434a86850cea199432a86450c6a189430a86050bea17942ea85c50b6a16942ca85850aea15942aa85450a6a149428a850509ea139426a84c5096a129424a848508ea119422a8445086a105420283f507ca0f541e283b5074a0e541c2837 else 0x516ea2d945aa8b45166a2c9458a8b0515ea2b9456a8ac5156a2a9454a8a8514ea299452a8a45146a289450a8a0513ea27944ea89c5136a26944ca898512ea25944aa8945126a249448a890511ea239446a88c5116a229444a888510ea219442a8845106a209440a88050fea1f943ea87c50f6a1e943ca878) else (if page < 84 then 0x51eea3d947aa8f451e6a3c9478a8f051dea3b9476a8ec51d6a3a9474a8e851cea399472a8e451c6a389470a8e051bea37946ea8dc51b6a36946ca8d851aea35946aa8d451a6a349468a8d0519ea339466a8cc5196a329464a8c8518ea319462a8c45186a309460a8c0517ea2f945ea8bc5176a2e945ca8b8 else 0x5270a4dd49b29355268a4cd49929315260a4b9496a92c5256a4a9494a928524ea499492a9245246a489490a920523ea47948ea91c5236a46948ca918522ea45948aa9145226a449488a910521ea439486a90c5216a429484a908520ea419482a9045206a409480a90051fea3f947ea8fc51f6a3e947ca8f8))))) else (if page < 99 then (if page < 92 then (if page < 88 then (if page < 86 then 0x52fea5ed4bd297952f0a5d54b9a97252e2a5c14b7a96d52d8a5ad4b5296952d0a59d4b3296552c8a58d4b1296152c0a57d4af295d52b8a56d4ad295952b0a55d4ab295552a8a54d4a9295152a0a53d4a7294d5298a52d4a529495290a51d4a329455288a50d4a129415280a4fd49f293d5278a4ed49d2939 else (if page < 87 then 0x538aa7114e1a9c25382a7014dfa9be537aa6f14dda9ba5372a6e14dba9b6536aa6cd4d929b15360a6bd4d729ad5358a6ad4d529a8534ea6994d2a9a45346a6894d0a99f533ca6754ce299b5334a6654cc2997532aa6514c9a9925322a6414c7a98e531aa6314c5a98a5312a61d4c329855308a60d4c12981 else 0x5410a81d5032a045406a809500aa0053fea7f94fea9fc53f6a7e94fca9f853eea7d94faa9f453e6a7c94f8a9f053dea7b94f6a9ec53d6a7a94f4a9e853cea7994f2a9e453c6a7894f0a9e053bea7794eea9dc53b6a7694eca9d853aea7594eaa9d453a4a7454e829cf539ca7354e629cb5394a7254e429c7)) else (if page < 90 then (if page < 89 then 0x54aea95952aaa5454a6a9455282a4f549ca9355262a4b5490a91d5232a455486a90551faa3e547aa8ed51d2a39546ca8d551a2a335464a8c55182a2f545ca8b55162a2b5454a8a55142a27544aa891511aa225442a88150f2a1d5438a86d50d2a18542ea85550a2a135424a841507aa0e541aa831505aa09 else 0x5530aa5d54b2a955528aa4d5492a915520aa3d5472a8d5518aa2d5452a895510aa19542aa845506aa09540aa8054fea9f953eaa7c54f6a9e953caa7854eea9d953aaa7454e6a9c9538aa7054dea9b9536aa6c54d6a9a9534aa6854cea999532aa6454c6a989530aa6054bea97952eaa5c54b6a96952caa58) else (if page < 91 then 0x55b4ab6556c2ad755acab5556a2ad355a4ab455682acf559cab355662acb5594ab255642ac7558cab155622ac35584ab055602abf557caaf555e2abb5574aae555c2ab7556caad1559aab25562aac1557aaae555aaab1555aaaa5550aa9d5532aa55548aa8d5512aa15540aa7d54f2a9d5538aa6d54d2a99 else 0x5636ac6958cab18562eac5958aab145626ac49588ab10561eac39586ab0c5616ac29584ab08560eac19582ab045606ac09580ab0055feabf957eaafc55f6abe957caaf855eeabd957aaaf455e6abc9578aaf055deabb9576aaec55d6aba95742ae755ccab955722ae355c4ab855702adf55bcab7556e2adb))) else (if page < 95 then (if page < 93 then 0x56baad715adab5a56b2ad615abab5656aaad515a9ab5256a2ad415a7ab4e569aad315a5ab495690ad1d5a32b455688ad0d5a12b415680acfd59f2b3d5678aced59d2b38566eacd959aab345666acc9598ab30565eacb9596ab2c5656aca9594ab28564eac99592ab245646ac89590ab20563eac7958eab1c else (if page < 94 then 0x573cae755ce2b9b5734ae655cc2b97572cae555ca2b935724ae455c82b8f571cae355c62b8b5714ae255c42b87570cae155c22b835704ae055c02b7f56fcadf55be2b7b56f4ade55bc2b7756ecadd55ba2b7356e4adc55b82b6f56dcadb55b62b6b56d4ada55b42b6756ccad955b22b6356c4ad855b02b5f else 0x57bcaf755ee2bdb57b4af655ec2bd757acaf555ea2bd357a4af455e82bcf579caf355e62bcb5794af255e42bc7578caf155e22bc35784af055e02bbf577caef55de2bbb5774aee55dc2bb7576caed55da2bb35764aec55d82baf575caeb55d62bab5754aea55d42ba7574cae955d22ba35744ae855d02b9f)) else (if page < 97 then (if page < 96 then 0x583cb07560e2c1b5834b06560c2c17582cb05560a2c135824b0456082c0f581cb0356062c0b5814b0256042c07580cb0156022c035804b0056002bff57fcaff55fe2bfb57f4afe55fc2bf757ecafd55fa2bf357e4afc55f82bef57dcafb55f62beb57d4afa55f42be757ccaf955f22be357c4af855f02bdf else 0x58c6b189630ac6058beb17962eac5c58b6b16962cac5858aeb15962aac5458a6b149628ac50589eb1356262c4b5894b1256242c47588cb1156222c435884b1056202c3f587cb0f561e2c3b5874b0e561c2c37586cb0cd6192c30585eb0b9616ac2c5856b0a9614ac28584eb099612ac245844b0856102c1f) else (if page < 98 then 0x5958b2ad6552ca95950b29d6532ca55948b28d6512ca15940b27d64f2c9d5938b26d64d2c995930b25d64b2c955928b24d6492c915920b23d6472c8d5916b229644ac88590eb2156422c835904b2056402c7e58fab1ed63cac7858eeb1d963a2c7358e4b1c56382c6f58dcb1b16352c6858ceb199632ac64 else 0x59dcb3b56762ceb59d4b3a56742ce759ccb3956722ce359c4b3856702cdf59bcb37566e2cdb59b4b36566bacd659aab351669acd259a2b341667acce599ab331665acca5992b321663acc6598ab311661acc15980b2fd65f2cbd5978b2ed65d2cb95970b2dd65b2cb55968b2cd6592cb15960b2bd6572cad)))) else (if page < 106 then (if page < 102 then (if page < 100 then 0x5a5cb4b56962d2b5a54b4a56942d275a4cb4956922d235a44b4856902d1f5a3cb47568e2d1b5a34b46568c2d175a2cb45568a2d135a24b4456882d0f5a1cb4356862d0b5a14b4256842d075a0cb4156822d035a04b4056802cff59fcb3f567e2cfb59f4b3e567c2cf759ecb3d567a2cf359e4b3c56782cef else (if page < 101 then 0x5adcb5b56b62d6b5ad4b5a56b42d675accb5956b22d635ac4b5856b02d5f5abcb5756ae2d5b5ab4b5656ac2d575aacb5556aa2d535aa4b5456a82d4f5a9cb5356a62d4b5a94b5256a42d475a8cb5156a22d435a84b5056a02d3f5a7cb4f569e2d3b5a74b4e569c2d375a6cb4d569a2d335a64b4c56982d2f else 0x5b5cb6b56d62dab5b54b6a56d42da75b4cb6956d22da35b44b6856d02d9f5b3cb6756ce2d9b5b34b6656cc2d975b2cb6556ca2d935b24b6456c82d8f5b1cb6356c62d8b5b14b6256c42d875b0cb6156c22d835b04b6056c02d7f5afcb5f56be2d7b5af4b5e56bc2d775aecb5d56ba2d735ae4b5c56b82d6f)) else (if page < 104 then (if page < 103 then 0x5bdcb7b56f62deb5bd4b7a56f42de75bccb7956f22de35bc4b7856f02ddf5bbcb7756ee2ddb5bb4b7656ec2dd75bacb7556ea2dd35ba4b7456e82dcf5b9cb7356e62dcb5b94b7256e42dc75b8cb7156e22dc35b84b7056e02dbf5b7cb6f56de2dbb5b74b6e56dc2db75b6cb6d56da2db35b64b6c56d82daf else 0x5c5cb8b57162e2b5c54b8a57142e275c4cb8957122e235c44b8857102e1f5c3cb87570e2e1b5c34b86570c2e175c2cb85570a2e135c24b8457082e0f5c1cb8357062e0b5c14b8257042e075c0cb8157022e035c04b8057002dff5bfcb7f56fe2dfb5bf4b7e56fc2df75becb7d56fa2df35be4b7c56f82def) else (if page < 105 then 0x5cdeb9b9736ae6c5cd6b9a97342e675cccb9957322e635cc4b9857302e5f5cbcb97572e2e5b5cb4b96572c2e575cacb95572a2e535ca4b9457282e4f5c9cb9357262e4b5c94b9257242e475c8cb9157222e435c84b9057202e3f5c7cb8f571e2e3b5c74b8e571c2e375c6cb8d571a2e335c64b8c57182e2f else 0x5d60babd7572ead5d58baad7552ea95d50ba9d7532ea55d48ba8d7512ea15d40ba7d74f2e9d5d38ba6d74d2e995d30ba5d74b2e955d28ba4d7492e915d20ba39746ae8c5d16ba29744ae885d0eba19742ae845d06ba09740ae805cfeb9f973eae7c5cf6b9e973cae785ceeb9d973aae745ce6b9c9738ae70))) else (if page < 110 then (if page < 108 then (if page < 107 then 0x5de4bbc57782eef5ddcbbb57762eeb5dd4bba57742ee75dccbb957722ee35dc4bb857702edf5dbcbb7576e2edb5db4bb6576c2ed75dacbb5576a2ed35da4bb41767aece5d9abb2d7652ec95d90bb1d7632ec55d88bb0d7612ec15d80bafd75f2ebd5d78baed75d2eb95d70badd75b2eb55d68bacd7592eb1 else 0x5e68bccd7992f315e60bcbd7972f2d5e58bcad7952f295e50bc99792af245e46bc89790af205e3ebc7978eaf1c5e36bc6978caf185e2ebc5978aaf145e26bc49788af105e1ebc39786af0c5e14bc257842f075e0cbc157822f035e04bc057802eff5dfcbbf577e2efb5df4bbe577c2ef75decbbd577a2ef3) else (if page < 109 then 0x5f06be057c02f7f5efcbde97bc2f775eeabdd17b9af725ee2bdc17b7af6e5edabdad7b4af685ecebd997b2af645ec2bd817afaf5d5eb8bd6d7ad2f595eb0bd517a9af525ea2bd417a7af4e5e9abd317a5af4a5e90bd1d7a32f455e88bd0d7a12f415e80bcfd79f2f3d5e78bced79d2f395e70bcdd79b2f35 else 0x5fa0bf3d7e72fcd5f98bf2d7e52fc95f90bf1d7e32fc55f86bf097e0afc05f7ebef57de2fbb5f74bee17dbafb55f68becd7d92fb15f60bebd7d72fac5f56bea97d4afa75f4abe917d1afa25f42be797ce2f9b5f34be657cc2f975f2cbe557ca2f935f24be457c82f8e5f1abe317c5af895f10be1d7c2af84)) else (if page < 112 then (if page < 111 then 0x748ade41c07baba6c36e5199c339206640dbd5d5734d36ff6eb65af0b90e75fec179807b00e601ac029804b008600cc01580230036004c0058002fff5ffcbff57fe2ffb5feabfd17f9aff25fe2bfc17f7afec5fd6bfa97f4afe85fcebf997f2afe35fc4bf817eeafdc5fb6bf617ebafd65faabf517e9afd1 else 0x6e4edd79a70ba416feada29a4fb5466442ea05b56b8706fa2e485c79ba8e6c3cce11920309773a2c9b1b3f35186c02e859a59b89b6ec8cc7d86037146af6d4d9cd8352b6c90cbed8f4b276727cdf85c24b63270c4c925c6ab9b8719ae081988bae36488ea999c1b39c753cd78d8b533016db8cf19b153a34) else (if page < 113 then 0x6daec63d8d6398e74d2d6399fdb71e6fb4e259903b847615cd465c05311a72d6d5318f633747082d71db84b95c749edf8dc11395a7034e29d8df3a5474a6e84daee31f36780e5b1c6dba5e6774de75d60b4f0635ccf81b93365e6ccadaddd4136e87206d831c8fb3ef622ec739d5ab9856bf0c425c59b1d1 else 0xea75d31b238645ce7ad8dcb3bd622ad669a59336f6d2eced598438ac70bee65598db87566a6df2dd79b8236c34d4e1b85b11f6b44dba9b72380d)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<12406 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-12406)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg101 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg102 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg103 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg104 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg105 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg106 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg107 : ∀ i : Fin 64, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg108 : ∀ i : Fin 64, wantedMask (6912+i.val)=outRhs (6912+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg109 : ∀ i : Fin 64, wantedMask (6976+i.val)=outRhs (6976+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg110 : ∀ i : Fin 64, wantedMask (7040+i.val)=outRhs (7040+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg111 : ∀ i : Fin 64, wantedMask (7104+i.val)=outRhs (7104+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg112 : ∀ i : Fin 64, wantedMask (7168+i.val)=outRhs (7168+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg113 : ∀ i : Fin 31, wantedMask (7232+i.val)=outRhs (7232+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<7263) : wantedMask i=outRhs i := by
  by_cases he0_57 : i<3648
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
        · by_cases he49_53 : i<3392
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
              · have h := outPg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
          · by_cases he53_55 : i<3520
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
              · have h := outPg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
  · by_cases he57_85 : i<5440
    · by_cases he57_71 : i<4544
      · by_cases he57_64 : i<4096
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
              · have h := outPg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
        · by_cases he64_67 : i<4288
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
              · have h := outPg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
      · by_cases he71_78 : i<4992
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
          · by_cases he81_83 : i<5312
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
              · have h := outPg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
    · by_cases he85_99 : i<6336
      · by_cases he85_92 : i<5888
        · by_cases he85_88 : i<5632
          · by_cases he85_86 : i<5504
            · have h := outPg85 ⟨i-5440,by omega⟩
              rw [show 5440+(i-5440)=i by omega] at h
              exact h
            · by_cases he86_87 : i<5568
              · have h := outPg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := outPg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
          · by_cases he88_90 : i<5760
            · by_cases he88_89 : i<5696
              · have h := outPg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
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
        · by_cases he92_95 : i<6080
          · by_cases he92_93 : i<5952
            · have h := outPg92 ⟨i-5888,by omega⟩
              rw [show 5888+(i-5888)=i by omega] at h
              exact h
            · by_cases he93_94 : i<6016
              · have h := outPg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := outPg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
          · by_cases he95_97 : i<6208
            · by_cases he95_96 : i<6144
              · have h := outPg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := outPg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
            · by_cases he97_98 : i<6272
              · have h := outPg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := outPg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
      · by_cases he99_106 : i<6784
        · by_cases he99_102 : i<6528
          · by_cases he99_100 : i<6400
            · have h := outPg99 ⟨i-6336,by omega⟩
              rw [show 6336+(i-6336)=i by omega] at h
              exact h
            · by_cases he100_101 : i<6464
              · have h := outPg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := outPg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
          · by_cases he102_104 : i<6656
            · by_cases he102_103 : i<6592
              · have h := outPg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := outPg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
            · by_cases he104_105 : i<6720
              · have h := outPg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · have h := outPg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
        · by_cases he106_110 : i<7040
          · by_cases he106_108 : i<6912
            · by_cases he106_107 : i<6848
              · have h := outPg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := outPg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
            · by_cases he108_109 : i<6976
              · have h := outPg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := outPg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
          · by_cases he110_112 : i<7168
            · by_cases he110_111 : i<7104
              · have h := outPg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := outPg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
            · by_cases he112_113 : i<7232
              · have h := outPg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
              · have h := outPg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2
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
