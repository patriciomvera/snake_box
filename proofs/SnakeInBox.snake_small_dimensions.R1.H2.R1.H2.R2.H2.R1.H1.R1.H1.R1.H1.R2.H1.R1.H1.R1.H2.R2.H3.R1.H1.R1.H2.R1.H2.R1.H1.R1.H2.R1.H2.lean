import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 34).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x2ec0b202c00af02b80ad029c0a502880a1026809502500930248091024008e023408b02280890220086021408001e407101ac0630184060017c05e017405c0154054013404b0128049012004701180450110043010803f00f803d00f003b00b002b0094024006c01a00640180058014 else (if page < 2 then 0x508141050013f04f413c04ec13a04e413804dc13604d413404cc13204c413004bc12e04b412c04ac129049c1260490123048811b0460112043410c042c10a04241080414104040810103fc0f503cc0e8039c0e6038c0dd03700db03680d903600d703580d503500d203380c603140c4 else 0x7ac1ea07941e307881e007641d7072c1ca07241c8071c1c607081c107001bf06f81bd06f01b206a01a706941a4068c19a0664198065c1960654194064c192064018e063418c062c18606101830608181060017c05e016f05b816c05ac164058415f0578157054414f053414a0518145)) else (if page < 5 then (if page < 4 then 0x9e027509c026f09b826a09a4268099c264098c262098425e096c259093423f08f023a08e423808d823108c022f08b822a089c220087021b08602160854211083c20d082c20a08202070810203080820108001ff07f81fd07f01fb07e41f807dc1f507d01f307c81f107bc1ee07b41ec else 0xc002fe0bf42fc0bec2fa0be42f40bb82e10b702d70b582d40b4c2d20b442d00b342cc0b2c2ca0b242c80b1c2c60b142c40af82bb0ad82b50ad02b30ac82b10ac02af0ab82ad0ab02ab0aa82a90aa02a70a982a50a902a30a882a10a8029f0a7829d0a6c2980a5c2960a542940a3427a) else (if page < 6 then 0xf1c3c30f083c10f003bc0ee83b90ee03b70ed83b50ed03b20ec43ac0eac3aa0e783990e543940e2c38a0e243880e1c3860de03770dd43720dc43700db836d0da83690da03620d783510d4034e0d3433e0cf43370cd83340ccc3290c983250c903180c543140c4c3050c103030c08301 else 0x116045711504531148451114044f113844d113044b11284491120444110c442110043c10ec43a10e443810dc43610d443310c842f10b042b108041f107841d107041b105840d103040b102840910203fb0fe83f90fe03f70fd83f50fd03f20fc43da0f603cf0f383cd0f303cb0f283c8))) else (if page < 10 then (if page < 8 then 0x141c5061414504140c50213fc4f013b84ed13b04eb13a84e913a04e713984e413884d713444c913084c113004bf12f84bd12ec4ba12e44b812d44b412cc4b212b84a7128849b1258494124c48e123448b1228488120c47e11f447c11ec47911e047611d447411cc4721194460116c45a else (if page < 9 then 0x15d856d15b056b15a856915a0567159856515905631588561158055f157855d154854f153854d153054a1518541150053f14f853d14f053b14e853914e053714bc529148c5221484520147851d147051a1464518145c5161454514144c5121444510143c50e143450c142c50a1424508 else 0x18005ff17f85fd17f05fb17e85f917e05f417cc5f217b45eb17a85e917945e4178c5df17785d917605d717445cd17205c517105c216fc5bb16d85b516d05b316c85b116b45ac16a85a916a05a3168059e1674591164058f163458b161c58516105831608581160057f15f857d15f0578)) else (if page < 12 then (if page < 11 then 0x19f067519d067319c867119bc66e19b066b19a866919a0667199866519906631988661198065e197465c196c65a1964658195c654194c652194464d193064a1924648190863e18f463b18e063618d463318c863118c062f18b8627189461a18606161850610183860d183060a1820601 else 0x1c607171c587141c4c7121c4470c1c2c70a1c247081c1c7041c046fd1bf06f81bcc6f11bc06ef1bb86ed1ba06e71b986e51b906d71b506cc1b006bf1af86bd1af06bb1ae86b91ae06b71ad46b11aac6a81a986a41a8c69f1a7869a1a646981a586951a506931a486911a246861a10683) else (if page < 13 then 0x1f147c41f0c7bd1ef07bb1ee87b91ec87ac1ea87971e507931e4078f1e3878d1e2c78a1e247881e087811e0077f1df47781ddc7761dd07731dc076e1d987651d7c7571d5074f1d3074b1d0c7421d0073d1ce072a1ca47281c987251c907231c887211c8071f1c7871d1c7071b1c68719 else 0x20a882920a0827209882520908232088821208081f207881d20708142024807201080120007fe1ff47fb1fe87f91fe07f71fd87f51fd07f21fc47f01fb87ed1fac7ea1f987e41f807df1f747dc1f6c7da1f647d81f5c7d61f507d31f487d11f407cf1f387cc1f2c7ca1f247c81f1c7c6)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x23a08e4236c8d923608d723588d523508d223408cf23388cd23308cb22f08bb22e88b622b48ab22a88a922a0899225c892224488f223888d223088b222888922208872218884220c882220487421cc87221c487021bc858215c85621508532148851214084f2120847211883520d082b else (if page < 16 then 0x2654994264c9892620987261497d25f097725cc97225c497025bc96d25b096b25a8966259095d257095b25689592560957255895525509532544950253c94e253494224f893d24e092f24b892d24b092b24a891b24689182458915245091324488fa23e08f123c08ef23b88ec23ac8ea else 0x28bca2e28b0a2b28a8a2928a0a272884a1c2848a112840a0f2838a0d2830a0a2824a08281ca0628009fa27dc9f427b49ec27ac9e727949e4278c9e227849e0277c9de27749dc276c9d727589d527509d027209bc26e49b426c09ad26a89a926949a0267899d267099b2668998265c996)) else (if page < 19 then (if page < 18 then 0x29fca7e29f4a7b29e4a7829dca7629d4a7429cca7229c4a7029bca6e29b4a6c29aca6a29a4a68299ca662990a632988a612980a5f2978a5c296ca5a2964a582944a4f2938a4d2930a492920a472918a452910a432908a412900a3f28f8a3d28eca3a28e4a3828dca3628d4a3228c4a30 else 0x345cd0e3430d0a3414d043400cf033bcced3390cd93360cd232bcca73294b3a2ce0b362cc0b2c2ca4b212c80b1d2c70b1b2c68b172c4cb122c40b0e2c34b092c1cb032bfcafe2bf4afa2bd4af32b40ac72b14abf2af4a8f2a38a8d2a30a8b2a28a892a1ca862a14a842a0ca822a04a80) else (if page < 20 then 0x3d5cf563d44f4e3d30f4a3cd0f2f3cb8f2c3c9cf233c88f1d3c44f0d3c0cf003bf0ef83bd0ef33bc8ef03bacee73b84edc3b6ceda3b64de43788de03718dc436fcdbb36e8daa3698d7d35ecd7935d0d7335c8d6f35b4d6c35a0d5f3578d5d356cd563548d51352cd44350cd423504d3c else 0x40bd02d4061014404d012404500e403100a40150003fd8ff53fd0ff13fc0fef3fb8fed3fa4fe63f8cfde3f68fcf3f38fca3f24fc73f08fbe3eecfb93edcfb33eb8fa33e7cf9e3e74f9a3e58f943e40f8f3dfcf7e3df4f7a3de0f773dd8f733dc0f6f3db8f6b3da8f693da0f5c3d6cf58))) else (if page < 24 then (if page < 22 then 0x45b1161458115e4561151453d13644d513344b5128449911b446510e443110143fd0f643d10eb43a10e243450c742fd0b842d50af42a90a942990a542850a0425d0934245087421907e41f507c41c506a41a5068413d04e412904941210454111043410903f40f903d40f103840dd031 else (if page < 23 then 0x4d193454cfd3394cd53304ca93264c8931e4c713144c413064c092f84bd12e74b8d2d64b492c64b092b94ad12b04a9d2a34a852984a5128d4a1528149d1270498d25f494924e490d24148e9238489121f4865211483d20147f91f647b91df47451c546dd1a7466518b45f917d45d516e else 0x507541c506d41a5061415504d412504140f503940d503140b5029407501940550114004ffd3fd4ff13fb4fe93f94fe13f74fd93f54fd13f34fc93ee4fb53ec4fad3ea4f9d3e64f953e44f8d3e24f853a84e9139d4e5d3914e1d37f4df937d4ddd3734dc536f4d993634d713584d4934a)) else (if page < 26 then (if page < 25 then 0x51ad469519d4665195464518d4625185460517d45d516d45a5165457515945551514535149451514144f513944d513144b51294495121447511944551114435109441510143c50ed43a50dd43650d543450cd43250c542f50b942c50a9428509d4265095424508d4225085420507d41e else 0x53194c152fd4be52f54bc52ed4b852dd4b552cd4ae52b14ab52a94a9529d4a652954a4528d4a252854a0527d49c526d49a5265498525d4965255494524d4925245490523d48e523548c522d48a5225488521d486521148251f947b51e547651d547451cd47251c547051bd46e51b546c) else (if page < 27 then 0x55c957155b556b5589561557d55b5561556554954f552d54a552154755195455511543550153d54f153154bd52d54a551f547951d5469518545d516544950f543950354054fe53f54f753c94f153b54ea53714d8535d4d553514d353494d153414cf53394cd53314cb53294c953214c7 else 0x58dd63258c563058a96285899621587d61e5865611583560957f55fa57d95f357a15e3577d5dd57695d057355cc572d5ca57215c757055c056ed5ba56e55b756d95b556d15a756995a5568d5a2567d59e5675599565d593564958f563958d562d588560d57f55f557c55e957955d9574))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then 0x5b716d95b616d35b396cd5b296c95b156c45b056c05af96bc5ae96b95ad16b25ac56b05ab56ab5aa96a65a896a05a7d6985a556905a356845a0567b59e167759d167359bd66d5995664598d65f597965d596965959616575959655595164f593164a5915644590964058fd63c58ed638 else (if page < 30 then 0x5dbd76d5da57685d9d7645d857605d7d75b5d697585d517535d497515d3974d5d2d7495d197445d057405ced73a5ce57375cd97355ccd7325cbd72e5cb572a5c997225c8171d5c6d7185c597145c4170f5c2d7085c1d7065c157035c056fe5bf56fc5bed6f65bd56ef5bad6e25b816de else 0x610584060fd83960c982e60ad82a60998256091822607981c605d816604d810603980860157f85fc97f15fb97ed5fad7e25f817d45f417cf5f317c75f097bf5ec97b15ebd7ae5eb17a95e9d7a15e8179f5e7979d5e717995e617945e497915e4178e5e3578a5e157845e0d7815de9776)) else (if page < 33 then (if page < 32 then 0x63b98ed63ad8e963818df63658d463418cf63398cd63318c9631d8c663158c4630d8bf62f98ba62e18b762c58ad62b18a862998a262858a0626d8976255894623988a6221886620987961dd87661d587461cd87061bd86a61a58676199864618985f61718576151853613984c6115843 else 0x66f99bd66dd9b466c99ae66ad9a9669999c66699936645989661198265fd97e65dd97665d197365c997065bd96d65a19646585960657195b655594c6521945650d94164fd93e64f593c64ed93764c993164b591f647991b644990c64299096421906641590464098f763d98f563d18f2) else (if page < 34 then 0x6a0da8069f9a7469b9a6b69a9a636985a5f6979a5a6959a556951a50693da4d6931a496915a3e68f5a3b68e5a3868dda3668d5a3168b1a27688da206871a1b6855a126845a0b6829a0468059ff67f59fc67ed9f967a99e867919e367899df67719da67659d467459cc672d9ca67219c6 else 0x6d2db496d21b456d01b3a6ce1b356ccdb2e6ca9b286c9db266c8db226c7db1e6c69b196c55b116c31b096c1db066c11b026bf9afa6bd9af16bbdaee6badaea6ba5ae86b8dae26b69ad76b39acd6b31ac86b15ac16ad5ab06abdaac6aa5aa76a95aa06a79a9a6a61a966a4da8e6a31a8a))) else (if page < 38 then (if page < 36 then 0x6ff9bfc6fedbf96fc9bf16fadbe86f8dbe06f79bdc6f61bd36f41bcf6f2dbc66f05bbf6ef1bba6ee1bb56ed1bb26ec5ba76e99ba56e8dba26e81b9d6e6db986e51b926e45b906e35b8c6e2db896e21b856e11b836e05b7f6de9b796dddb706db9b6d6dadb626d71b596d61b576d4db4d else (if page < 37 then 0x72e9cb472cdcb172c1caf72adca9729dca5728dca27281c9e7265c927241c8f7231c867211c8371fdc7671c9c7071bdc6e71a1c677195c607179c5d7165c537115c4370f5c3770d5c3470c5c2f70adc2a70a5c277099c257091c237089c217079c13703dc0c702dc0a701dc067011c00 else 0x7721dc37709dbc76eddb876d5db276a5da0766dd99765dd8475f5d7775d5d7475c9d6f75b1d6a7591d607571d597555d4d7511d4274f9d3574cdd2b74a9d287495d137449d0e7409cff73f5cfb73e9cf973d9cf373a9ce77381cdf7371cd0733dccd7331cc37309cc17301cbf72f1cbb)) else (if page < 40 then (if page < 39 then 0x7a3de887a1de867a09e817a01e7f79f9e7479c5e6c799de657991e5f796de567955e54794de4c7925e467915e3978e1e3678c9e2a789de237889e1b7869e18785de14784de11783de0c782de067811e0277f9df977e1df477cddf077b9de977a1de67791de3777ddd5774ddcf7735dcb else 0x7d51f527d41f4f7d0df407cf5f377cd9f337cb9f2d7c99f247c8df1c7c25f077c19f047c0df027c05f007bf5ef87bcdef27bc5ee57b91ee27b4ded17b35ec97b19ec47b09ec17af5eb87abdeae7ab5eac7aadeaa7aa5ea87a99ea57a8dea27a79e9b7a65e987a5de967a51e937a45e90) else (if page < 41 then 0x7f79fdd7f71fda7f65fd77f51fd27f45fcf7f29fc97f21fbf7ef5fb97ee1fb67ed5fb47ecdfb27ec5fac7e99fa37e85f9e7e75f9a7e65f977e49f907e3df8d7e31f8a7e25f887e1df837e01f7f7df9f7b7de9f777dd1f717db9f6b7da9f677d99f647d8df607d7df5d7d71f5b7d65f58 else 0x8256093824a091823608a821e084820207e81d207281ba06c819a064818a05d816a058815a055814604f813604a811a043810a03e80e603880de03380ca03080be02e80b202b80a601d8072015803e00e8032009802200680160018001ffe7fe9ff87fddff67fd5fed7fa1fe27f85fdf)))) else (if page < 49 then (if page < 45 then (if page < 43 then 0x84be12e84aa129849a125848a120847a119845a1138446110843e10e8426108841e10384020fe83e20f683d20ec83a20e6838a0e0837a0dc83660d8835a0d4834e0d0833e0ce831e0c683160c3830a0c082fe0be82f60bb82e60b582c60af82b60a8829a0a582920a2828209f8262097 else (if page < 44 then 0x8866217884620b880e1f487aa1e987a21e287861db875a1d287461ce87321c4870a1bf86f21ba868e1a186761988652192863a18c861a183860a17c85ee17985d617185be16e85b616c85aa1668596164857e15d856e15a855a151853614c8522147851a143850a13f84ee13384ca130 else 0x8bba2ed8bb22ea8ba62e88b922e28b7e2de8b722db8b6a2d38b322c78b0e2bf8ae62b68ad22b38aaa2a68a8e2a28a7e29d8a6a2988a5e2968a3628a8a222858a1227e89f627b89e227789b626a89a2261896a255895224d892a247891224288fa23788ce23288ba229889e225887221a)) else (if page < 47 then (if page < 46 then 0x8fe23f38f963db8f663c98f223c28f023be8ef23b68ece3b28e9e3a28e5238c8e1637d8de23778dda3748daa35f8d7635b8d663528d2e33c8ce23368cd63348cce3318cc232f8c9e3228c7631c8c663168c4230f8c3a30b8c2a3058c123018bfa2fc8bee2fa8be22f78bce2f28bc62f0 else 0x954654a952254494fe53594ce52f948a51b946a5109422507940a4f993e24f293c64f093be4ed93b24dc935a4d3931e4c693164ae92b24ab929e4a69282496925648f9232485920e47c91d2460917e45c916644c911a44090ea43690be42e90b242b908e41f9066413904a4048ffe3fe) else (if page < 48 then 0x99d667499b6668997e6579956653994664f9932648991a644990a63e98f662b98a6628988e6219882618985661498125e297725db97665d697465c997125c396fa5b296c25ac96ae5a3968659d96725989652591964258f96365899622587961a58595ea56f95ae565957e5559552552 else 0x9c927239c8a7219c7a71d9c6e71a9c667189c5e7159c527139c4a70f9c367099c166fa9bd66f49bce6f29bc66f09bae6ea9ba26e79b9a6e29b826df9b766da9b526d39b3a6ca9b226c59b126c39b066bc9ae66b79ada6b09ab66a99a9e6a69a8a6a09a7e69e9a4a68e9a2a68599ee678))) else (if page < 52 then (if page < 50 then 0xa0d6834a0c282ca0ae82aa0a2826a09681aa0628079fbe7ea9f927e19f667d89f467c99f227c79eee7b89eae7a79e9679c9e667939e2e7869e127839e0677f9df277a9de67759dce7729dc676f9dba7679d8675e9d6e7599d627569d567549d327489d1a7439cfa7349cb272a9ca6725 else (if page < 51 then 0xa526943a4fa939a4e2937a4d6920a47a91ca46a917a456913a44290fa42e90aa422907a406900a3f68f3a3ca8eea3b68eba3aa8e8a39e8e6a38e8e2a3868dfa3728d9a3328caa3228c7a3028bea2f68b7a2d68aea2b68a5a286883a1de85aa142848a116844a10e841a0fe83da0f2839 else 0xa7369caa7269c6a70e9c2a7069bfa6f69bca6ee9baa6e69b8a6de9b5a6c69b0a6be9ada6b29a8a6969a4a68e9a1a68299fa67699ca65a993a64a991a64298fa63a98ca626984a606980a5ca96da5aa966a596963a57e95ea57295ba566958a55e954a54e952a546950a53a94ca52e94a)) else (if page < 54 then (if page < 53 then 0xa916a41a8fea3ea8eea39a8e2a36a8c2a2ba8aaa29a8a2a27a88aa1ea872a1ba86aa13a846a10a83ea0ea832a0ba82aa09a81ea06a816a04a80ea01a8029ffa7f29fba7e69f8a7de9f5a7d29f3a7be9eea7b69eca7ae9e9a7a29e7a79a9e3a78a9e1a7769dba75a9d4a74e9d2a7429ce else 0xabfeafaabe6af8abd6af2abc2aeeabb6ae1ab7eadbab6aad8ab5ead0ab1eac6ab12ac3ab0aabeaaeeab7aadaab4aab2aabaaa2a9faa7aa9daa6ea9aaa5ea93aa4aa8daa2aa84aa0aa7ca9eea77a9daa73a9c6a70a9aaa67a996a64a986a5da966a56a956a54a946a4fa92ea4aa922a47) else (if page < 55 then 0xaf7ebdcaf66bd4af1ebb2aec2baaaea6ba1ae5eb8fae22b84ae02b7eadf6b77addab75add2b73adc6b70adbeb68ad9eb66ad92b61ad72b58ad46b4fad3ab4bad26b48ad1eb41acf2b34acceb32acc6b30acbeb2dacb2b2aaca6b26ac96b23ac86b20ac7eb19ac56b12ac36b0aac16b02 else 0xb18ec53aff2bfbafeabf9afe2bf7afc6beaaf86be0))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<3532 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 64, refAt (2752+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg44 : ∀ i : Fin 64, refAt (2816+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg45 : ∀ i : Fin 64, refAt (2880+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg46 : ∀ i : Fin 64, refAt (2944+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg47 : ∀ i : Fin 64, refAt (3008+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg48 : ∀ i : Fin 64, refAt (3072+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg49 : ∀ i : Fin 64, refAt (3136+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg50 : ∀ i : Fin 64, refAt (3200+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg51 : ∀ i : Fin 64, refAt (3264+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg52 : ∀ i : Fin 64, refAt (3328+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg53 : ∀ i : Fin 64, refAt (3392+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg54 : ∀ i : Fin 64, refAt (3456+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg55 : ∀ i : Fin 12, refAt (3520+i.val)<11364 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<3532) : refAt i<11364 := by
  by_cases he0_28 : i<1792
  · by_cases he0_14 : i<896
    · by_cases he0_7 : i<448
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
        · by_cases he3_5 : i<320
          · by_cases he3_4 : i<256
            · have h := inPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := inPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
          · by_cases he5_6 : i<384
            · have h := inPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := inPg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
      · by_cases he7_10 : i<640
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
            · have h := inPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
    · by_cases he14_21 : i<1344
      · by_cases he14_17 : i<1088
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
      · by_cases he21_24 : i<1536
        · by_cases he21_22 : i<1408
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
  · by_cases he28_42 : i<2688
    · by_cases he28_35 : i<2240
      · by_cases he28_31 : i<1984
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
            · have h := inPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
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
        · by_cases he38_40 : i<2560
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
            · have h := inPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
    · by_cases he42_49 : i<3136
      · by_cases he42_45 : i<2880
        · by_cases he42_43 : i<2752
          · have h := inPg42 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases he43_44 : i<2816
            · have h := inPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := inPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
        · by_cases he45_47 : i<3008
          · by_cases he45_46 : i<2944
            · have h := inPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := inPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases he47_48 : i<3072
            · have h := inPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := inPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
      · by_cases he49_52 : i<3328
        · by_cases he49_50 : i<3200
          · have h := inPg49 ⟨i-3136,by omega⟩
            rw [show 3136+(i-3136)=i by omega] at h
            exact h
          · by_cases he50_51 : i<3264
            · have h := inPg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
            · have h := inPg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
        · by_cases he52_54 : i<3456
          · by_cases he52_53 : i<3392
            · have h := inPg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
            · have h := inPg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
          · by_cases he54_55 : i<3520
            · have h := inPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · have h := inPg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6310, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<3532) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6310, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 496601163488114477 70025165510515998 376695056645555666 189222233882568830) (.w4 164174976886837718 292818490431058854 344319528752848158 496879159826258414)) (.seq (.w4 337292546087663406 376734209714238314 164174977064572161 283239961526216250) (.w4 481957871920291970 388934880424309626 497029603675413790 463106998784832994))) (.seq (.seq (.w4 376691930371264898 160656818701770259 26959495133076786 64395782897205254) (.w4 27937063943864322 2615139259987254 212026290152477658 344321281304238426)) (.seq (.w4 283239961434724846 481957871920291970 388934880424309626 337292546087656734) (.w4 497019253069002514 340946287363929899 377251710343391354 263536541316352342)))) (.seq (.seq (.seq (.w4 304077570823755010 465925622527898102 96905768774214966 158555944161840882) (.w4 135327738851309358 157711510946259074 129835283161749654 137152730494601578)) (.seq (.w4 90712082621728886 224279895881224454 344322269295089882 233567994977527154) (.w4 321947481574323066 183315429809136478 27092570238943990 351850414805462))) (.seq (.seq (.w4 56933156811776062 494209150177052246 361354627821021146 477741034587632962) (.w4 226383154385719734 91975910898604118 387382262550564538 211887309040457890)) (.seq (.w4 229901694680373594 166992157745948218 283239961434732322 463674363573637382) (.w4 134627276962470118 153902218252983582 496043410441966846 321937006822720247))))) (.seq (.seq (.seq (.seq (.w4 183315477053778046 91974897422895666 224277057197115510 233564155135465634) (.w4 463100813716960122 262266777470833918 360501286191670815 16396980405338374)) (.seq (.w4 491390586646893274 186414923111927202 316603168913036146 226383154204319042) (.w4 481957871920286226 388934880424309626 211746571552103710 166995323036703062))) (.seq (.seq (.w4 189226563325867810 463101415040946454 316603592751560466 2330211220660842) (.w4 154324113088912338 226240522753873154 228353041144027426 337287898695145854)) (.seq (.w4 188955233064655342 76776979696000882 223849819691365762 154368978210204462) (.w4 160656685766095729 463533613256219970 129835283082973474 221884472360636218)))) (.seq (.seq (.seq (.w4 164044697625765234 463105349230857990 463674363573637382 262276178900752614) (.w4 460155856643798802 337287898632101186 463666783316162322 189222753889990007)) (.seq (.w4 153902132215625118 316603125963101042 154323919907927414 153340402228728374) (.w4 223849819708393606 344321238384978734 463666783316157810 154368995607777930))) (.seq (.seq (.w4 186418041340892121 6689933442088962 482955687570255122 90708882657968582) (.w4 388934880664291462 229619674244257674 233567994829678138 405409490155156346)) (.seq (.w4 224273191572410658 317124360001884966 188948116324550098 387382262563286994) (.seq (.w4 405401463026428718 224273191572410658 463664579779177642 213247486400862) (.w4 71900235497666 463111843359555774 186411139461591927 378944073357006074))))))) (.seq (.seq (.seq (.seq (.seq (.w4 223857683416157166 405401463026428718 476614348552343842 262271922825660714) (.w4 496597323801113974 228206041379187882 228353548167746026 65105221416199538)) (.seq (.w4 427891338477371414 183311688861680522 160514758360498530 263820060697498802) (.w4 189225657066393910 10358351035446174 12879544251778970 775192251542698))) (.seq (.seq (.w4 6825993671081990 76213952152142014 228353539508218626 233564369777269122) (.w4 221877360201380730 172488337095073054 166999162837604702 463559112812214034)) (.seq (.w4 258748911127307289 364733302292812938 101966692076946466 76775579466139766) (.w4 344326134611916162 405401463137052018 82549381157425442 481541320311649578)))) (.seq (.seq (.seq (.w4 463674810334253862 464966376026084530 65938440582665353 67070761583710938) (.w4 183324767007342954 186407711823696802 188947716892465738 155308124249201994)) (.seq (.w4 76213952130911982 481957871865768706 229901699124762842 224271958853889282) (.w4 249471811812921098 263254482496462110 6128529866166714 228492576271184758))) (.seq (.seq (.w4 230042432418419338 463111843359565370 364700206630771182 185000362638114818) (.w4 278735451457651550 365430654640525222 219205477885487718 107464894327754346)) (.seq (.w4 388934880664291462 154331027852437050 228501857460492450 82547405697131890) (.seq (.w4 481541320311649578 463674810334253862 306365465556226490 160516871803185765) (.w4 122238151742394310 464932067650639026 76775871263216602 405406204558128514)))))) (.seq (.seq (.seq (.seq (.w4 476614348552343842 478861823275899230 172488487454317490 344328410965414330) (.w4 496597324072294894 496039570811328906 7535401368531818 334890817274320298)) (.seq (.w4 195982134657357242 196545904887794342 197398606220563938 198234737569633742) (.w4 198797670343841214 199079128141075886 199360594528120038 199642060915152282))) (.seq (.seq (.w4 200204997983933838 244112255377544582 448181785204427994 129837245964160402) (.w4 76213763127576970 86626816949824258 230049664751962238 212027943432295810)) (.seq (.w4 233564155027592574 107463210761916854 129412254814640238 223849819708393606) (.w4 249471811812928302 496034373847692662 262278442571872034 460436770080459575)))) (.seq (.seq (.seq (.w4 100984836691133626 201191165425817154 202316305124234846 203723718663673470) (.w4 204990399009855146 206257070765840074 208230943247242994 158828640272586538)) (.seq (.w4 59467986206660418 381902833535883846 40747903134275402 189087530959054410) (.w4 392874628255651074 176844692282085706 29344644876279798 159673129865515442))) (.seq (.seq (.w4 226249658235289774 111959143820368162 76213952136547682 76776249220344578) (.w4 344321285747586434 221456899894876654 203865083225511646 228352873632569686)) (.seq (.w4 129837340435749090 221877360201373254 337284364166830310 478861823558618890) (.seq (.w4 172488487454317490 463674810640700042 263395983153664570 5289173081593082) (.w4 57220743374635050 360218368097583162 36532474276283438 1943678))))))))
def a0 : List (Nat × Nat) := [(3528,1990801),(2439,2765623190983425566196049779546318399259238455),(3421,133602339954705),(1096,17114751168),(1772,133603548954655),(1425,1157558707783172128),(14,63163739476412936759433310033210084410850329190514199979192225534469736408840661717057547)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 39055952266985529 150805907466430474 211751420733491318 344321234058286982) (.w4 154331028066736622 476614348589963426 166999162837604702 403388889811728146)) (.seq (.w4 7953830943597486 633342366646650 25122425527009282 344320727237076318) (.w4 496597323857995122 200626299873602818 189222796631807230 387382262563282238))) (.seq (.seq (.w4 224273191728001914 496034541622073506 296887868703679839 358963241263104002) (.w4 212035176127342674 228353539343325058 463111843359562078 67074064198181111)) (.seq (.w4 115759661516399918 106611896706214114 336578576047087346 137010610022195446) (.w4 219912850410506066 392874473503529070 163193155911618890 162206644952045794)))) (.seq (.seq (.seq (.w4 144611954835000938 107464894327754942 228212303638629982 344321281304369498) (.w4 228501857395354882 448183361506846066 164175925902904722 76352421828171934)) (.seq (.w4 405678445364196302 94793469507735966 223849819708393606 200621815942163246) (.w4 166990293864483114 249471811862214434 463110855664934174 275213161710518331))) (.seq (.seq (.w4 335734009554215870 64389396139678742 364585439304166334 188947725658435538) (.w4 129835257338855482 344320731531775582 154331027852436850 405678445318967866)) (.seq (.w4 90719443961057694 481957871865764002 82554406270998758 262271922825672054) (.seq (.w4 200621815942165370 496044432655979302 275213161710518331 189226284176319422) (.w4 496039570794813314 221877360201380714 275252353139154206 370915615575452841)))))) (.seq (.seq (.seq (.seq (.w4 211329362678323518 361353747002366058 494585067803186 161360480688744934) (.w4 211887308963516010 229901694680242518 154331027852437050 164180573268423914)) (.seq (.w4 158693898444280970 221875418929893130 224279895881222790 481535835768297690) (.w4 463667659290522922 172479914471396058 496035044164440714 323530173406288191))) (.seq (.seq (.w4 1488225532059757 57069062267273886 388935318558026414 229901694665039134) (.w4 211887257515927114 364017829359982466 463111843359565370 240284560367884782)) (.seq (.w4 402309262597358722 215409207855480834 65656192311698410 393999574708322318) (.w4 156580701592164458 163899330346157522 156855893029622274 211743500813797494)))) (.seq (.seq (.seq (.w4 229620181048694662 476612214124517766 164175148826040670 158693898444280970) (.w4 221875418929893130 224279895881222790 481535835768297690 463667659290522922)) (.seq (.w4 2045957079634650 166991968458183930 227402719748503314 414553402425804657) (.w4 186408815689532602 263818192360115530 134478975972613066 388939871038410942))) (.seq (.seq (.w4 337287898695145858 463666783316162322 262271080709827842 291929467354159334) (.w4 71968790218694 87057267296384806 10204767170005426 189087526665391926)) (.seq (.w4 142079247241915282 155028118328121662 86348094842409946 158682044631945946) (.seq (.w4 129835283110499910 107464894327754554 76775192678828562 211751420581197186) (.w4 344321234058286982 154331027852436850 463100839548098722 262271922825660714))))))) (.seq (.seq (.seq (.seq (.seq (.w4 496034373847692662 264346311484847906 244396418975731378 388939871038415094) (.w4 496597323853280490 228216362338162246 10350667369748826 52438864399640122)) (.seq (.w4 463106998498306154 262271080709827842 264425694020442342 183316267380841153) (.w4 274798014147658846 76213763453818106 481957871886478082 463106998684555482))) (.seq (.seq (.w4 224271958853889282 496597323801113974 496037281612248362 64387789803959162) (.w4 159671523344031067 220049774064114570 282254799022533534 6686995890639834)) (.seq (.w4 144611954851648002 76776249481037942 230047294067389826 233564155135465854) (.w4 224271958853889282 478861823558618890 172488487454317490 463674810640700042)))) (.seq (.seq (.seq (.w4 275780504231188038 499296414408378 188945053902384030 251428212344429582) (.w4 144611731430387666 76776249481037942 344326134611916162 221877360201374190)) (.seq (.w4 82546671270303974 481541320311649578 163894928128152202 161362495063524998) (.w4 52431683209606010 264375374069704702 496034541622076786 159256861375765187))) (.seq (.seq (.w4 365436208050406494 178821085951502570 72102138157762 161362443360083290) (.w4 117035043535917070 463674363573635602 228212303803652314 463106998535133530)) (.seq (.w4 262271080709827842 166990293864487142 264416679185954578 248061559372192597) (.seq (.w4 178813689868649606 245389918133490594 73256102690493690 137152644660665690) (.w4 129419942511185934 388934880664291462 229620181033490826 154331027852437050)))))) (.seq (.seq (.seq (.seq (.w4 228501857460492450 82556669636453746 481541320311649578 496607365429531430) (.w4 459973365673964410 158693542048109082 248055589424795562 189225657180295354)) (.seq (.w4 249471811922894170 226383150045148534 150804404339282434 129414891919444086) (.w4 224279337912830086 337285394877323482 496607365429539690 160523915497870119))) (.seq (.seq (.w4 230049587599709042 188947094159956314 233564155135459394 172481366320815058) (.w4 496597323851307290 150815356561202494 388942199200483446 463103476658019614)) (.seq (.w4 135468613854080667 5995957029114238 185010627883375446 65665031542877342) (.w4 364591980539741598 250591140733850170 188945535098748994 221456212755946382)))) (.seq (.seq (.seq (.w4 129837022630189338 76213952129601210 481957871865768706 211887309205215450) (.w4 233564155135465854 496607365429539706 224271958853889282 262278442300673778)) (.seq (.w4 344321912824698115 463666783316157810 405409490461594250 224273191572410658) (.w4 370886114603373826 162913893056841414 210905372163509822 361351015686279582))) (.seq (.seq (.w4 76776262156227046 76213269310551426 211746571716864770 229901694680242054) (.w4 166999179920877114 364019186646202146 221885022476772722 250588554847918310)) (.seq (.w4 163893785637491570 172488929735415042 61021019745787166 43009538535237935) (.seq (.w4 154331028096881110 172480636254099618 102255107616060363 186413982472014278) (.w4 335774708646358322 0 0 0))))))))
def a1 : List (Nat × Nat) := [(2109,343045003753135889144658304491226654785548),(2298,945862961526514566075438055479),(1225,16309026972),(1344,16309026940),(1780,1094480270150967327),(1763,1094480271158157360),(2635,4686036006805235638314),(3314,8965982407170175000607),(2385,759796797158389035352266496741336532386072649956381039797934278048597029540903043639764140605980343796096553287172571541309957193752)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 16400803347637573 368532798029238686 466486119828883142 29771375844725850) (.w4 250588555003761082 54817580636773698 465071074145023630 221736893257421154)) (.seq (.w4 129835283168303386 156856412674656722 76775579466139766 76493468681975170) (.w4 212032895783995514 233564155135465350 496607365429539706 224271958853889282))) (.seq (.seq (.w4 262278442300673778 465107224897851954 178807857278427753 263533986069156770) (.w4 335311968752184074 54817580592338058 77338726774945422 76352421828167826)) (.seq (.w4 230041895447245774 166992157752498558 405400110112257826 224273191572410658) (.w4 70573093361538 463664579779177642 57069062333208926 337283857129482202)))) (.seq (.seq (.seq (.w4 71956086138418962 287743440738387130 355587478775469234 159530077045721386) (.w4 72694956894008618 221461392294346762 129835257338861654 387382262550564538)) (.seq (.w4 463674363573635718 172477900477896922 228353539322226250 262271080709827842) (.w4 337283852819175654 188944830674440762 248240883130250146 59462737794249065))) (.seq (.seq (.w4 178811877367817170 460428287637009294 23156962716353722 220189489484082554) (.w4 82554561115135482 478863640024648346 162206644947334466 137152730494602858)) (.seq (.w4 94790647990519926 77060606468884614 344326134838003850 496597324072294894) (.seq (.w4 189232078071729906 154331027847584086 211887132993591458 189085825998854018) (.w4 463110898328605002 461105811155269394 464368799733841986 228216362346161694)))))) (.seq (.seq (.seq (.seq (.w4 221877360201374042 167000026009114502 266064546203252514 76775068450230682) (.w4 388934880424310146 23165367990689054 248204710701901370 189085825860964814)) (.seq (.w4 337291583738941770 178782273691792234 388932853066181826 463106998643006750) (.w4 496034374118873582 410850828250986274 16405613344524298 465812372909922178))) (.seq (.seq (.w4 414544413057288053 466057649615348654 169810257447039898 229901698823959478) (.w4 405409490155152754 224273191572410658 189085825860965158 463110898328605002)) (.seq (.w4 465820515941431058 296052364158763405 14988798107136474 344321238353254274) (.w4 233567994977527154 36496672650244986 464791149661979730 2334553262590338)))) (.seq (.seq (.seq (.w4 356002118963106170 775196501411870 91972410363805702 76775068365031542) (.w4 344326134611916162 134620242029386222 228353539322226250 262271080709827842)) (.seq (.w4 164176742142122214 158548355240236282 496597324086457998 96631423682287498) (.w4 36498695592817514 464791149661979730 2334553262590338 356002118963106170))) (.seq (.seq (.w4 352984036345874 296041566609014790 76212157087023502 481957871861967618) (.w4 344321238502938842 134620242029386222 228353539322226250 262271080709827842)) (.seq (.w4 164176742142122214 158548355240236282 496597324086457998 465785855638312842) (.seq (.w4 172487924659327374 50456449079881083 47364803039004662 463666783205535098) (.w4 228353539322226250 262271080709827842 337283852819175654 248195571225278226))))))) (.seq (.seq (.seq (.seq (.seq (.w4 160525276884544891 172475924495533886 228211612272890418 221877360201374042) (.w4 211746017512725790 155731801306637682 496043410731373818 186414961787712399)) (.seq (.w4 59467046018949706 387382262508499854 163892913688228730 228353539322226250) (.w4 262271080709827842 337283852819175654 188944830674440762 96623860392735650))) (.seq (.seq (.w4 409595447965070186 464373206271852850 343329105040050118 344319215361266062) (.w4 154331028066736622 158406887418566818 491392514920354598 212036181154936106)) (.seq (.w4 465784850763818354 183314880256455607 67069966884869082 410887969893843134) (.w4 169800280153338750 466619104957903798 405400797348043246 224273191572410658)))) (.seq (.seq (.seq (.w4 189085825860965158 166999644017463626 463106998519805730 465072796695596998) (.w4 302661562263123730 176841836023329726 2323983274290370 186412449227680522)) (.seq (.w4 160653155110433738 77196872553542582 466617472733088158 344321281304374062) (.w4 166999179920876914 221877360201381666 189226816785030430 188944830674440762))) (.seq (.seq (.w4 248205698758161314 104054403980661146 461692408008477990 226523891840126090) (.w4 77338726742428578 28223263476222098 421865494204190722 43423289972295394)) (.seq (.w4 344318975070507578 87048814594562542 478864142557195534 481957871861959222) (.seq (.w4 137151631024920794 188944379646253582 178809446535082914 166999244373301994) (.w4 128438096050599714 224277057197115510 172477900265822370 463101655814839582)))))) (.seq (.seq (.seq (.seq (.w4 67063623029273411 123252867919185918 275083960214947697 123229760853443026) (.w4 176850713864636222 80857988618584866 43419407257251542 491399155032333034)) (.seq (.w4 155731801384891690 212026036719785210 166999179920877114 189232078071740194) (.w4 154331027847584086 211887132993591458 463111843359561602 144051985604064163))) (.seq (.seq (.w4 178815365055057830 64395434919930498 410887969893843134 128426920381723518) (.w4 388939871038410766 344321272697657738 154331028066736622 262268417895241890)) (.seq (.w4 337283861669418242 496597323655754602 465081193087961754 403110266692768550) (.w4 263545182780981314 344326134492366034 463666783316157810 154331028097405578)))) (.seq (.seq (.seq (.w4 175154648532850850 496034541623915398 261565013888371355 178810198126173138) (.w4 185013664354737390 42996623640433842 138562746847003858 481957871886471182)) (.seq (.w4 77196872553535706 154331027852440526 136733645112284018 134618356233998002) (.w4 137152644942730022 388942199200483446 162206726554328350 496032192001815402))) (.seq (.seq (.w4 72278954824602803 211887257515927114 496597324098115458 136731415906162570) (.w4 189226262902933538 136449034553331382 137152644634970810 388942199200483446)) (.seq (.w4 162206726554328350 175150718551667562 496034541623915398 321379647954195634) (.seq (.w4 140960979292588418 274795712318216330 186406805534083014 132369378154974902) (.w4 176134682 0 0 0))))))))
def a2 : List (Nat × Nat) := [(2439,85407827671665569589695222295182901262),(875,345768093456005714184943052814680089673783),(3304,17248968896),(678,16309026841),(1343,36913294002473468962611344465325959270927915621100965388701062366227114746808892498104675718637281308)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 96620458492759845 464087213027431130 158404151456379810 224129160015057702) (.w4 137151489284313602 90712082621728886 224279337912830086 337285394877323482)) (.seq (.w4 311632694527473426 2330211205583314 405821613668244202 226523887520391994) (.w4 90708727977151978 211887120313288838 233568999852025402 221028992131479330))) (.seq (.seq (.w4 154321630452059942 387382262550564458 224273191728001914 405443652320565410) (.w4 171925837919231773 496039570794943086 345128770838016874 344320731337000070)) (.seq (.w4 233567994977527154 189257504135263098 263541480502141593 114917186727116866) (.w4 387382262539555622 221879494666824494 496039570918152070 6700185920805358)))) (.seq (.seq (.seq (.w4 463099679721456158 286054568428802338 317305039277726234 226101614938885874) (.w4 111960634245060902 463671477355089722 221879494666824494 158555918558632326)) (.seq (.w4 172513686214478546 156153867885417297 59471396564177702 111963584947094146) (.w4 262276179053054070 233564369769797862 274792082903741306 463111843359557414))) (.seq (.seq (.w4 317297977449746986 111963584947098742 388942199200483446 154325427206429982) (.w4 178251204042593063 226098883474558766 111960634245060902 387382262557511482)) (.seq (.w4 224273191728001914 463101470790195362 109849407863755042 171916071259409602) (.seq (.w4 125331997008276738 388942199200483446 496036048933166366 405434229442546386) (.w4 125330085713087953 388942199200483446 496036048933166366 15988442301305122)))))) (.seq (.seq (.seq (.seq (.w4 496606360713635186 156151750437417891 465081751427420782 337291540857564418) (.w4 463099680160560914 160664716425924898 124623963066015042 109849911328846674)) (.seq (.w4 129835472089977174 387382262557511146 221879494666824494 463111843359565370) (.w4 154333811205544430 161927612634075702 124489483342647086 129835283059909502))) (.seq (.seq (.w4 144611954847462250 388942199200483446 496036048933166366 302945562513215778) (.w4 177968230089165858 91975773739881298 90712082621728886 224279337912830086)) (.seq (.w4 496037281742133466 156156971943301410 154322163255546818 228353539467186586) (.w4 496039570794682246 162913827319559018 160515278094932506 110132313876664050)))) (.seq (.seq (.seq (.w4 165301546780406690 321941894540104682 405396326221557634 162206795155710894) (.w4 76213535506763370 262276179124103938 229901698969180390 344882216847882018)) (.seq (.w4 211746017516525910 70018947037200574 496039570657451650 237187661034763114) (.w4 269737589309771506 163617137924051698 132649045086378134 463671477355089722))) (.seq (.seq (.w4 221879494666824494 274790150168459042 463111843359557414 2323047167337391) (.w4 319694174996075210 97042606608685594 170799134984049346 219205396397626098)) (.seq (.w4 144611954854268522 262276179053054070 229620232582404326 463111843359565370) (.seq (.w4 154333811205544430 10771320993780471 305199107006993630 263538658640858138) (.w4 242420394596707598 333764432071295618 136450623734096766 174166750271442734))))))) (.seq (.seq (.seq (.seq (.seq (.w4 192754986614067542 170787916628693686 226523887581602734 125330695638815206) (.w4 144611954834999862 221884472360636494 224279895881222674 212029030241081562)) (.seq (.w4 496606377649055290 344882216851804450 211746017516525910 274792082809749694) (.w4 463111843359557414 160652167657071535 109010498483852510 40474412685789630))) (.seq (.seq (.w4 221028915030065218 235111730626630638 317296840184894586 491399133474262770) (.w4 97468727399486822 321379064806970102 224124654276779650 129835283168565530)) (.seq (.w4 137152099134410218 387382262559608846 481957871861962914 262276178900752614) (.w4 463666783205529482 344882053639124770 211746017516525910 321423372083340658)))) (.seq (.seq (.seq (.w4 179525662277707809 212029030241079990 10781572863956870 337287898527770622) (.w4 463666783316162322 124637569469682811 354311529885142042 76213174821519758)) (.seq (.w4 76775579312007938 100282291807532418 388942289105914006 362329121332469022) (.w4 50183907577501570 233568999852025402 463101470790202234 121249148350992674))) (.seq (.seq (.w4 263536021550730414 296041734108952206 235252467975923022 162204720723073562) (.w4 144611954847452778 344892370219636618 8380346843076950 161924942468548614)) (.seq (.w4 10767992008809142 321374056853612542 233568999852025402 76213831987432146) (.seq (.w4 262276179124103938 154332788778146022 117870865692136571 260583502191074538) (.w4 160653167995063470 73264117243122854 168397715723728526 76775871279862906)))))) (.seq (.seq (.seq (.seq (.w4 77338726835762562 212028154140100754 228353539467196194 362343814335240070) (.w4 211749358788478354 262689496742045042 463671477355089998 221879494666824494)) (.seq (.w4 176384887053431658 226523887532319546 463671477355089006 221879494666824494) (.w4 99579724233937186 466617498503679142 262276179124099566 178393758174586399))) (.seq (.seq (.w4 76212766755202590 262276179124103938 176454335663773926 354030050517257701) (.w4 29779677749649854 315745111612133818 7811516873507350 358669929338570698)) (.seq (.w4 364448760560025618 319124456212862838 42996623455094582 384435769074323926) (.seq (.w4 383734967861061866 226238486967814182 387382262539555330 221879494666824494) (.w4 229620185345365898 158545786560395042 228353539467186738 31455084211935110))))) (.seq (.seq (.seq (.w4 496453695700665934 10767863312885818 321374056853612542 463111843359565370) (.w4 169344400856259054 388932853066180642 344321234043084062 50183907999291886)) (.seq (.w4 184485795913606514 319266684087378509 76213660060824426 76775871369784066) (.w4 223849819691365762 154333793838115630 263531649505997743 266069193245406126))) (.seq (.seq (.w4 184448841672502542 491387902224046606 161920496993112770 360219046711990966) (.w4 71899948070686 161221482528842670 128425764965387882 387382262550564538)) (.seq (.w4 481957871861962914 262276178900752614 496039570918152074 496606377649058666) (.seq (.w4 321414240668553506 109849245432876497 192745468678838870 242430578085535018) (.w4 298480738935842106 0 0 0))))))))
def a3 : List (Nat × Nat) := [(1096,1990848),(1344,1277627567398226468195726082077),(1225,8966198567853567148060),(3304,1225112691388162065),(2439,73449254128591682411896886),(3307,76171292820797939179184288),(2283,8965689645702175776792),(2120,1271098886230242465830805267395530126165844621350398644935749111592477898566312075300026571849031197832847005859377774606)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 162214581881086241 146863754661138026 224277057197115510 158545490261383330) (.w4 10768090946152010 6692158515783762 228218114532246030 15276990797779434)) (.seq (.w4 358952705659832338 337283857129481134 463100813716961042 336016230883368222) (.w4 228353539467187150 496039570794682246 323490791869363050 469716579702867702))) (.seq (.seq (.w4 87753644511661066 137015961623267754 234686928208727854 120978077074656830) (.w4 221734715617780594 161221705871595746 125330695638028802 117027703493561922)) (.seq (.w4 77196872553532194 233564369777144782 344882216856916258 363174761787890006) (.w4 57069062333204226 337283857129482202 158545614995928850 76212157136834290)))) (.seq (.seq (.seq (.w4 76775068210899714 223849819691365762 136769696879815470 43287032198272221) (.w4 344891365202011706 211746017516525910 188004233122489714 184869211796870045)) (.seq (.w4 160653155225375826 162205691534061670 363173417316988706 21322294491555386) (.w4 161362495063523330 72692057358539102 633587186204682 56928320500598366))) (.seq (.seq (.w4 211887257602697178 262694564803454322 463671477355089998 221879494666824494) (.w4 335277618780779370 178681237658338502 262692258097992686 118997182204030310)) (.seq (.w4 405825655278080466 146862375939938454 90712082621728886 223849819708393606) (.seq (.w4 154333810971192110 211746515841257882 344325348434445846 354062503320046) (.w4 228356382748640854 158415181070276486 298477032532414194 160653168274775361)))))) (.seq (.seq (.seq (.seq (.w4 336020475419104134 178249241402476578 496598698183955438 228353539467186586) (.w4 496039570794682246 262688263624787986 463671477355089998 221879494666824494)) (.seq (.w4 289819113689265002 159672412346191126 125336992198499582 388939871038410766) (.w4 230042195941596446 496039570918152574 496606377649058666 318564344137617698))) (.seq (.seq (.w4 168538208539183138 43003345193734774 296054610566251730 18507184192164354) (.w4 8797834631774642 157419714764537874 178248511045048458 226101687936426810)) (.seq (.w4 388939871038409838 298436311722825958 402298112673651998 10773390888868182) (.w4 54831401701680698 228356382748649554 463111843359561606 263538916436640271)))) (.seq (.seq (.seq (.w4 336015896897463634 262696205184991758 144611186142550298 388939871038410830) (.w4 229620232582404326 211750076191684386 344325348434445846 72415302326766)) (.seq (.w4 463664579779177642 57069062333208926 211887257602697178 80867820111996274) (.w4 178287217323612298 336159533506171633 178249047829060330 144616876838557834))) (.seq (.seq (.w4 262276179053054070 229620232582404326 154333810991244858 321386331823472830) (.w4 228501462264912214 463111843359562074 164465948019958051 318564550274299682)) (.seq (.w4 172336093471904514 160653155312803138 296051539675260758 465072345360442702) (.seq (.w4 113930568299787918 212035266243266710 10768090946152010 67068541020219474) (.w4 57069062333202866 57350545879400698 158553169662781402 223857683416156690))))))) (.seq (.seq (.seq (.seq (.seq (.w4 70572908289322 161362494988168362 496039570810149214 463671477355089998) (.w4 221879494666824494 166673622399791978 166004770260329150 166290252598419810)) (.seq (.w4 336012353570021598 172056722891147298 226388639005875498 221884472360636494) (.w4 481957871861959934 262276178900752614 154333810991244858 211750076200587674))) (.seq (.seq (.w4 70017104805955094 161362495063523330 51862230675698554 8797834631776274) (.w4 321385009026891794 496039570794813786 97047604924756842 321413948894421934)) (.seq (.w4 105497021947910861 120831081859977638 224130190539436846 481957871886470634) (.w4 77196872540821722 496039570815005646 150814351606090438 388942199200483446)))) (.seq (.seq (.seq (.w4 154325427206429982 363596746757944111 211888292752729442 337287898502601050) (.w4 463666783316162322 343329981329483107 2330211172814198 266072891294554858)) (.seq (.w4 91977629163786702 223857683416156690 337287898694883722 158404881642108690) (.w4 150814351606092474 388942199200483446 154325427206429982 355584720510629666))) (.seq (.seq (.w4 2323347820979554 284084102996763986 160370692586806666 76775068089913834) (.w4 211746571563120002 229620181048694662 158404881642104378 150808196831590030)) (.seq (.w4 388942199200483446 154325427206429982 496039570794952482 465497211009348458) (.seq (.w4 242430582466876778 344321272714694670 97045626181199218 150814351606092474) (.w4 388942199200483446 496598998886587678 307835470703824150 104783825578036446)))))) (.seq (.seq (.seq (.seq (.w4 117870608339504618 463101415129417978 387382262508491158 224273191728001914) (.w4 73829943864694946 263545152729318190 188103051435383622 460986963871728714)) (.seq (.w4 223857683416157438 496597375642051954 184581698021037422 111963572062593850) (.w4 76213952433167622 262276179124103938 184617109988382950 53129847120665269))) (.seq (.seq (.w4 51592566696126462 6825770332915090 261425101029703870 162204875362078450) (.w4 387382262563279338 221879494666824494 228494281141852034 463111843359565370)) (.seq (.w4 321378764522854894 8382915034256511 14849125723996586 465067518149591230) (.w4 168679199568494870 228212299360704394 337287898694883678 463666783316162322)))) (.seq (.seq (.seq (.w4 184587023683499810 430164384689324455 158547788085666294 361767335175324074) (.w4 161362495063525274 118016301970823518 150807118782602038 224277057197115510)) (.seq (.w4 233564369706883362 211891346284163962 71900235503778 162200408573804734) (.w4 53560422121279974 337283852628197382 482342814021400338 53128657561530322))) (.seq (.seq (.w4 360228658902542378 212637763044850 161214996928331778 211886750647521794) (.w4 496599200753850710 259458500002778862 321378802974002458 387382262563281178)) (.seq (.w4 262271080774970158 344318974706784546 233567994977527154 57456336417272698) (.seq (.w4 378092420303486998 360641126091793502 482382828883608186 211886750930375346) (.w4 263405364461771094 352166022 0 0))))))))
def a4 : List (Nat × Nat) := [(971,40379113861160574228894770220025364511),(1168,10036123236579554877464),(2283,1094444536828256280),(3307,8966203090148986691628),(1311,1094461029636890648),(105,1135040705283219480),(59,1229616297457999896),(2686,1712068520380337798826967504404494346729926532249748286326605292453899)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 118016301907651065 226104582745561910 344314718591193278 262693649975420274) (.w4 146865201956196930 388942199200483446 463103476658019614 336156719138836770)) (.seq (.w4 8378899379852114 184577669342371974 388939871038410942 230042195941596446) (.w4 496039570918152574 496606377649058666 370917822219391266 405828910903265826))) (.seq (.seq (.w4 171350853577940230 150803025613887638 90712082621728886 224279337912830086) (.w4 337285394877323482 158545490495223570 382845326504956302 174308638860969158)) (.seq (.w4 309561849018654602 226384923951435566 387382262563277366 76775068113246370) (.w4 388934880424310146 280283546484022558 229621246185518734 318284266070677898)))) (.seq (.seq (.seq (.w4 344329420225315282 233567994977527154 73261530406695802 431300295940313942) (.w4 128294476484514298 163051546453017378 462256582210559298 174308690376331606)) (.seq (.w4 144611688563675622 228353539343325058 212036022233272886 184577716803675506) (.w4 226380959882486366 463671477355090110 221879494666824494 465498234480798871))) (.seq (.seq (.w4 408920892201050994 97042606735171466 85934369437068438 387382262527101494) (.w4 76775068113246370 223849819691365762 158545490308180782 237049371697287566)) (.seq (.w4 405125339489962530 97042606735170134 136738725785965546 157421316930474426) (.seq (.w4 280288421373352790 221457205105721810 85924061430224982 76213535513578038) (.w4 76775068210899714 388934880424310146 229620232573230366 463111843359565370)))))) (.seq (.seq (.seq (.seq (.w4 154333811205544430 318318647284535706 226099656380324741 387382262527105318) (.w4 224273191728001914 360049246387378338 311004154646824970 263532272389128818)) (.seq (.w4 221040331070575034 166012252070941050 475205169806781798 319692796603080866) (.w4 221737051977620054 99152367387482338 76775068138934114 211886759295661442))) (.seq (.seq (.w4 233568999852025402 150808196831580570 221454546314795546 154333810927143622) (.w4 463103394965687994 388939871038410554 158125339392023838 166675611257738366)) (.seq (.w4 159245148925660526 224279895881223150 344322269295089882 233567994977527154) (.w4 263535656839492474 9077982471953311 425239066272400278 40475168554949882)))) (.seq (.seq (.seq (.w4 262276178842425506 229760411732611586 364017842367959438 59890929114089510) (.w4 211891243086446610 402298112634585358 463664579779176750 496039570810149214)) (.seq (.w4 120968957594153834 118997048986766822 25122876629132882 370925927724548638) (.w4 28926357931760542 401736988138344890 161221624505770574 141233988838953450))) (.seq (.seq (.w4 228494281141852038 162064223843067450 270012033486756378 132648044361092850) (.w4 158122753816989290 383728804479046782 164741208178760278 463671477355090110)) (.seq (.w4 221879494666824494 496039571059970338 319271111114601322 383728804545634186) (.seq (.w4 164741208178760278 76213952087532374 90708882716961538 224279337912830086) (.w4 337285394877323482 154333811205027602 39348421561913754 263541901556781698))))))) (.seq (.seq (.seq (.seq (.seq (.w4 76775871520513666 211886750705726850 337287898693704022 184577699379361554) (.w4 168689030291064614 226380959882486366 463671477355090110 221879494666824494)) (.seq (.w4 402905958320255906 263545573496926165 168397170513873970 76213763171757242) (.w4 224273191727999746 154333810971187362 496039570918146326 465081180257465194))) (.seq (.seq (.w4 402901877935243714 59462278484797009 382043566546158110 211895439254028290) (.w4 2609276398932374 262279464717464974 496039570918159266 318291979902858090)) (.seq (.w4 80940961398859 245099307796598042 263394958005572274 402875781419963066) (.w4 318282664334393794 150805143163574554 262276179053054070 344320731541215462)))) (.seq (.seq (.seq (.w4 233567994977527154 184581925872153466 168681917981958999 159392367882743762) (.w4 387382262563279338 221879494666824494 463111843359565370 85523968104942)) (.seq (.w4 237185015478943934 309557253618212482 150807127446196826 262276179053054070) (.w4 154333810980362470 228206041379187882 228353548167746026 65105221416199538))) (.seq (.seq (.w4 234724659280019478 245665405824471841 387382262508499818 76775068113246370) (.w4 223849819691365762 245697179972217646 179372890398595913 274797443038778326)) (.seq (.w4 387382262539564830 221879494666824494 161362495063527714 65098057161585530) (.seq (.w4 43000205404602390 491396994458787138 158546413700448722 360224063561209738) (.w4 463111843359557010 318278033926586794 178675688422815519 405957330406411490)))))) (.seq (.seq (.seq (.seq (.w4 496453111671108842 162204875425519906 117035043535917246 224279895881222674) (.w4 154326660015397082 6825774677557294 68479828449101122 228492236737424554)) (.seq (.w4 233564369573189978 160658614170891130 16410913639564486 212025864659868174) (.w4 50183907764676666 15002675561702770 318322727362428930 318290133925309633))) (.seq (.seq (.w4 262276178864183822 463111843359565370 347240202499856878 94800831123360430) (.w4 224279337912830086 154326660015397082 162905560830486159 29357804459065978)) (.seq (.w4 463242783958710042 150807819040789378 90712082621728886 223849819708393606) (.seq (.w4 154325663465024302 2327118679586114 463111843359565370 263430228246600174) (.w4 175723143154710293 481957871861962914 388934880424309626 162214594869271838))))) (.seq (.seq (.seq (.w4 459980439760221034 134486694064099866 96202257574336618 17248380816920330) (.w4 76213312258249110 76776249326906114 223849819691365762 337284402621917998)) (.seq (.w4 162205588625887522 263430219686818666 174308599986072737 137162815113073154) (.w4 388942199200483446 154325427206429982 270009005479334747 174306340833402118))) (.seq (.seq (.w4 129837022625602878 150804404341912426 388942199200483446 154325427206429982) (.w4 282221887776822398 175431519405812034 120973283891155374 125333646341115158)) (.seq (.w4 117029992944175222 224279337912830086 211747555264370906 479708735157639046) (.seq (.w4 97053635984299134 320642685223383914 175403882167994406 22313637449112830) (.w4 298691834 0 0 0))))))))
def a5 : List (Nat × Nat) := [(2209,15895748342944856480720602816351909710869718745100),(2864,41710634204018495461662731),(1311,16308494367),(2467,133602408128666),(3525,8965959879825048961054),(1871,8965689645148259164177),(1746,4929088571020411369684869996453905),(2278,33905824249784103063871021193650488529102959697910407628765452824359968076101509289486824884744060939)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 245806143346905965 134623647657561866 219205396391987910 132647889616047722) (.w4 387382262557511482 481957871861962914 262276178900752614 162205588625887522)) (.seq (.w4 496039570918146114 158132718154494826 162070257209810238 220054056271676882) (.w4 78338188314002 263260014129254782 22590181850160926 17241586072234514))) (.seq (.seq (.w4 76213763144225534 76776249326906114 388934880424310146 496599235115162910) (.w4 162205588625887522 463666783205523522 228353539391301194 496039570794682246)) (.seq (.w4 58593545030021994 59461591174547078 381898658862400130 230042268763227270) (.w4 344314336590764414 233567994977527154 82645190161274 29354875314973854)))) (.seq (.seq (.seq (.w4 381896485447606102 161925191606145562 268185882116166034 245809587738184366) (.w4 221736738544887370 387382262543749610 481957871898007714 262276178900752614)) (.seq (.w4 228353539343325058 344321277009271134 154332805968897394 463101655554929986) (.w4 82645079799570 29354875314973854 161360510482325334 229620185343793494))) (.seq (.seq (.w4 463111843359565370 296859162375952878 67074064188114054 228210761922838530) (.w4 229901698975340890 192744992254010738 387382262559612202 224273191728001914)) (.seq (.w4 245837917647607970 67074064203715365 496039570811591042 76213831987434854) (.seq (.w4 262276179124103938 154332788778146022 302666442169816323 332777611761224630) (.w4 198657019005963482 5283688279250430 197117118358689254 195842200266282458)))))) (.seq (.seq (.seq (.seq (.w4 404415123648091574 194153298864706974 87330272437278090 219908254885153194) (.w4 361489214927214706 50174708083006442 467887554620883502 198516276970853866)) (.seq (.w4 199219990183482898 199782957317297698 226804589442045494 201894079773873746) (.w4 203160755824825970 204568173659494042 205694107927123646 207383005033338594))) (.seq (.seq (.w4 22590181698115346 209071910729620298 65941902253430586 192745666294515746) (.w4 461551460099365450 96197782318554410 308995518804330794 226242412559536882)) (.seq (.w4 137152099165477158 76213831874318178 94790647836388098 224279895881223042) (.w4 466617498503679142 229901698976787246 223849261120034454 224130748981909154)))) (.seq (.seq (.seq (.w4 262268271871334018 212027943432295810 159530652695205246 159390155684132162) (.w4 463666783205523522 236656484175912254 228353539467188042 496039570794682246)) (.seq (.w4 209813024533459818 460423275145930321 22318022474792962 160516446410706294) (.w4 311672674989049890 97468727511421822 109006345268433430 268180049570500550))) (.seq (.seq (.w4 224131281614214986 138559882075117654 387382262559608846 221879494666824494) (.w4 479708438704887686 344314336279336062 233567994977527154 401988292169380730)) (.seq (.w4 463245627161382638 76213952129601130 262276179124103938 479708438697416934) (.seq (.w4 463287765337182722 129835283082849441 387382262550573930 224273191728001914) (.w4 383134897466841250 414552096688768842 73818825174100454 262700607540237482))))))) (.seq (.seq (.seq (.seq (.seq (.w4 146863278177456890 221879494783338614 466617498503679142 262276179124099566) (.w4 229901698959873922 162214594869273970 184591353324843882 73817493750977275)) (.seq (.w4 162909000905986514 496318769703623478 175715914858303814 224138587118047994) (.w4 226383149886676286 387382262563278926 221879494666824494 496039570918152574))) (.seq (.seq (.w4 154332805968900970 72421714094429310 161357474246362918 229620185343793494) (.w4 59890929114093958 168684172751349866 164882151825288354 496034227830076738)) (.seq (.w4 496606360395395962 317297694056881470 414555408262694354 226523887435319238) (.w4 59890817338248302 168684172751349866 461553667626577058 466617498503679142)))) (.seq (.seq (.seq (.w4 146867585812208110 165158962427269586 121535005411836726 164876903369487682) (.w4 463111860397219134 387382262539564818 224273191728001914 154330920409438370)) (.seq (.w4 402309357069708447 161362374482658950 228494281141852038 73405709327738426) (.w4 168404673548330354 184591855527599558 154332806213341698 251470745812677482))) (.seq (.seq (.w4 239751287337724861 72334065999890 168397552403815402 135462768401919138) (.w4 129837099974070862 129414891919444086 224279337912830086 229761953773852890)) (.seq (.w4 479708438953272690 496043410449306750 459863379007413567 319265859323894694) (.seq (.w4 96197782318550014 164879012173515050 76213174830314446 117026500981631746) (.w4 481957871865760274 388934880424309626 159530652944899358 463101655554929986)))))) (.seq (.seq (.seq (.seq (.w4 310507129442088722 292525667828702434 117026500860645782 248056542779476866) (.w4 76776249487202410 154321591800247682 387382262550564458 224273191728001914)) (.seq (.w4 248099140339308706 412160534410244069 179512266333954074 160380111273792462) (.w4 461551249729592230 157986070701219114 93947103317923946 96197782318558142))) (.seq (.seq (.w4 219205396370622762 146863754667953770 117029992944175222 76775192678828562) (.w4 113933828177999234 233568101961631894 154326660015403898 162205588625887670)) (.seq (.w4 228353539467189566 496039570794682246 175546857337729898 244399708920028458) (.w4 146874114054358110 262276179053054070 154325629067663590 337287898491327026)))) (.seq (.seq (.seq (.w4 463666783316162322 11056562386665787 174594597685891950 91976924513774526) (.w4 117029992944175222 463674363573635602 262276178900752614 162205588625887522)) (.seq (.w4 344879261778517310 353426613541206 493618473272918 56928320500598362) (.w4 337283857129482202 171032198449018642 266069562537877386 91976980356998002))) (.seq (.seq (.w4 117029992944175222 463674363573635602 262276178900752614 184591855517775650) (.w4 228216362430829058 337283852819175770 128252069323028242 125193565857061394)) (.seq (.w4 247776588225644970 161221482528837362 128426782913532418 387382262550564538) (.seq (.w4 221879494666824494 96208223186794258 347274462061605738 125190894578731443) (.w4 167220206 0 0 0))))))))
def a6 : List (Nat × Nat) := [(2856,16980533407),(1871,16308494381),(224,1277627567508992541167507554395),(1171,703223390387385242736965533787),(620,73450951197521265627996311),(1275,12368778793802191975153730074165934734589665439329552237678533701439537164)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 125334750044296173 388939871038410830 163893514828060902 496606948874990826) (.w4 496039570841744250 114071188784132970 262698868047809294 171362613100745606)) (.seq (.w4 158261970914714482 96197782318549614 162908674451638570 31597514125283770) (.w4 344879455296104554 117030134528022686 481957871865760274 77338726835755238))) (.seq (.seq (.w4 76352421828167826 388942199057232846 228212303638633758 337284406886472026) (.w4 184591855517775650 263405347500528130 496629376993268254 119142523868613165)) (.seq (.w4 158404151510894842 93947756300278694 96197782318558370 219205396370622762) (.w4 137152730494602858 117029992944175222 481957871865760274 388934880424309626)))) (.seq (.seq (.seq (.w4 184591855517768990 263405347500528130 175719694348627107 76213952433171618) (.w4 262276179124103938 184581925616294118 319268332426599742 481957871886472034)) (.seq (.w4 388934880424309626 184591855517768990 263405347500528130 459863379007411055) (.w4 108025765545712550 76213174830314446 117026500981631746 463674363573635602))) (.seq (.seq (.w4 262276178900752614 107070912755480338 241862603010812049 93945539966214718) (.w4 82545472643737230 159245174759165706 496592230183938350 117028145958426914)) (.seq (.w4 224279895881222790 228213841401944282 337287898693835098 479708438922598894) (.seq (.w4 496043410449306750 91667559313644862 80857323001416106 249039819755821954) (.w4 347272619574502258 82545472780307838 129837022625599242 76213535513578038)))))) (.seq (.seq (.seq (.seq (.w4 90708882716961538 463674363573635718 262276178900752614 162205588625887522) (.w4 402024673980265322 174589620001476203 263402478151996282 463101655554929986)) (.seq (.w4 463671477355089934 221879494666824494 466304117360375570 174027133500729966) (.w4 460849881584579958 283238917892939190 485342164673302278 337287898624758910))) (.seq (.seq (.w4 76776485486278418 233565684272007286 262276179123581818 221879481748363554) (.w4 359137844728666342 208966361934830146 207981169425356578 207277460507957002)) (.seq (.w4 159392032850125193 76633905410673578 227227145497818062 482949365137580427) (.seq (.w4 251858954840117662 76774776143548930 212026921484486786 70573198874938) (.w4 157701263016408126 159676139337521382 302107344764744250 221875612053084374))))) (.seq (.seq (.seq (.w4 229620232526827954 76633905410673578 227227145497818062 470555794469762278) (.w4 224270000354829682 412298381488724131 303504480517689722 478170269118828286)) (.seq (.w4 162202916990425302 473096074542651786 76776369465268574 212026921484486786) (.w4 70573198874938 160802873787102270 61302838213449958 363173576339559226))) (.seq (.seq (.w4 478160489478305502 211605834074633606 6692004016888190 251854715864678402) (.w4 76774776390226306 212026921484486786 173290719664085306 301680029879711134)) (.seq (.w4 221876737288124122 153339951197533594 193176442803128454 6699571520280458) (.seq (.w4 485338041542443010 221914678944408946 157419818064360501 460149127698256702) (.w4 98319891145894514 221877660616429870 473096074542651786 76633905400060254))))))) (.seq (.seq (.seq (.seq (.seq (.w4 227227145497818062 70573198875110 160802873787102270 154746719472556262) (.w4 160802873532158294 494063276037158319 76776721865838198 212026921484486786)) (.seq (.w4 160802873778837818 159676139430058214 302107344764744250 223716890240033334) (.w4 173039703593792826 181627581044035334 157703127168394154 230040374815045090))) (.seq (.seq (.w4 228501750091290494 76776979361237930 212026921484486786 70573198874938) (.w4 224270095008478270 158967805911013539 26252414384014166 23021757023067570)) (.seq (.w4 478160554090366690 160940144993835254 78045910613038978 466617464142891858) (.w4 30617338139448690 476472309920497666 382846572082435966 162767748196794674)))) (.seq (.seq (.seq (.w4 344882633776111998 181627576766891218 211886750694314498 228501750090111318) (.w4 227227145497818062 30089482480465126 10781044410755713 212027999527315538)) (.seq (.w4 165592393501551235 158684496770837122 162215033093165586 193176442928828894) (.w4 6699571520280458 160802873773326338 322785597195131110 167973299838847310))) (.seq (.seq (.w4 177685930655561042 267472397779403566 43418217410144798 50600678309442870) (.w4 363184081925637830 224842729949695742 494065779926440170 159399939746890582)) (.seq (.w4 228501750074511874 76775463269108650 132648194551384194 77338310086297718) (.seq (.w4 212026921484486802 72334135466298 221877557706437694 65937709546182886) (.w4 211609922970129742 354062409732662 177514824421279130 345309093682161226)))))) (.seq (.seq (.seq (.seq (.w4 479282841612912354 228212303638632318 476473740146973018 467192452818732838) (.w4 77196872576080362 363179559249064910 50595142121488950 227235267251742718)) (.seq (.w4 364023064097560806 478160554047116330 224279728503068986 264526750305133355) (.w4 160948314009571938 105067508377261950 126314234480101950 193176442802604150))) (.seq (.seq (.w4 276872278440744842 109707443037741102 211603725191548538 76633905393372658) (.w4 466617464142891178 476473701249127794 224268780584117618 160230538897429091)) (.seq (.w4 160801821184693134 125615224383281546 193176442803128454 484603598686984074) (.seq (.w4 5991692130521466 302801578952435018 117730046637052290 335311968751784970) (.w4 336016249224763258 181627280137070154 228212299343534474 64388051616340350))))) (.seq (.seq (.seq (.w4 305344337353310210 76214261390579926 227226570226862194 10768090840511718) (.w4 212027999527315538 57069062333203906 156017171817375706 482804964027208022)) (.seq (.w4 211887257451829410 305372009539118450 191619934019985041 228212303638632318) (.w4 383730495648930138 479282841903764806 57069062333211110 363184043066065202))) (.seq (.seq (.w4 156153004596466194 221887384430383430 159399566229307394 228501750090110854) (.w4 224270095008470922 85079804172874983 193176442803128454 160802873546708874)) (.seq (.w4 192608124225888915 328566013903832870 224272147885789662 184162204342981987) (.seq (.w4 65246177865700078 321941941839659474 192469598917566350 192610963398669794) (.w4 5475 0 0 0))))))))
def a7 : List (Nat × Nat) := [(1593,243),(2551,802),(1680,2867),(1484,2831),(1480,2795),(1477,2759),(1474,2723),(1472,2687),(3435,9482639875966006968432),(2720,4685950416418056175647),(3510,633894217187799919018023837727),(1361,519993332367693051606406895544660904042543),(3385,68009715174659804036841503),(2212,8301958177207392280718),(1368,863438099555683787683260027820152364796122373128786301899525331048320014513070091)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 88460484490114181 77057805772195958 212026921484486794 67061617416542522) (.w4 160943344973316098 192641281429149566 134617875348788333 317720173570101990)) (.seq (.w4 192182901260624830 98311013435520226 155590058787148114 92260396936925754) (.w4 193176442803128454 72415507715978 211603725343339570 224270095008471378))) (.seq (.seq (.w4 184016733761473259 479004124145324774 479149148058102994 76776489724350978) (.w4 76915389003794562 227227145497818062 211603725343332442 224270095008471378)) (.seq (.w4 97041472643043035 321946700562239194 328566013903832946 337284351035118046) (.w4 474611821126554074 321942865257369330 328558137113647418 337284351035118046)))) (.seq (.seq (.seq (.w4 115056707740078554 303504433169640806 91702884347481906 80857323014528626) (.w4 125613158397316850 76776489753578046 76070938260867202 466617489913482922)) (.seq (.w4 337284325265708402 136909236032311770 492517581660698289 140963079605396350) (.w4 136872501094452274 144892450526791830 76212375820241030 212026921484486770))) (.seq (.seq (.w4 160943344739883322 160802873547495294 134629891442841830 321939240322143046) (.w4 193169137145155378 211603725343332234 160093800318441810 236240293281435443)) (.seq (.w4 284093242903433618 92258373657104114 76633905456941586 281688430214581930) (.seq (.w4 466617472733089294 219345846149912890 228071557513028730 192359806389790066) (.w4 173886460512515605 193176442859230554 160943344747091850 160802873547495294)))))) (.seq (.seq (.seq (.seq (.w4 161788825081321702 382181018429762770 163193791461134750 473094017484787506) (.w4 77057805829216606 70572959402122 311384693061006386 76633905391673562)) (.seq (.w4 227227145497818062 228071557513028730 224279728455755122 430872663414449087) (.w4 130678110291165462 485204201489895218 228501750025888702 43150666763143294))) (.seq (.seq (.w4 83255254820915946 193176442803128454 160943344747091850 160802873547495294) (.w4 159680726455792870 382889215683138066 473096027248724690 485193807709935966)) (.seq (.w4 164982496212886898 276061456198606506 76495732233276894 160092649070069882) (.w4 466617481323285946 485197497100998002 473096027256062598 164561082659445086)))) (.seq (.seq (.seq (.w4 10629453589973714 134478310556111486 228501750025884334 98306452470042826) (.w4 76774840646574738 212026921484486786 211603725343332666 476471674141219154)) (.seq (.w4 173428905941869502 97047172069275234 76633905462579614 466617498503679830) (.w4 70572966745458 211603725343339570 228501750305986898 224270095008470922))) (.seq (.seq (.w4 159678257784984191 402164195842924426 309555745753735266 76352421960299654) (.w4 223998330779535934 360219145486677298 137297789010383350 219344325622958214)) (.seq (.w4 228071557513028730 466617489913482922 337284325265708402 379331618092028378) (.seq (.w4 501482707944238 161792361121121694 479149148058102994 321942139674759806) (.w4 473094017096420074 77057805829216606 295910072086497418 466617481323284798))))))) (.seq (.seq (.seq (.seq (.seq (.w4 476476793639736690 479288476785643998 224270095008470922 120837460067781355) (.w4 493499814910040186 164179396340954418 28640579538719466 162204819531964302)) (.seq (.w4 219483276461411826 134629754950189246 284091030664186106 228501750305985354) (.w4 132084471502670398 193176442803390606 328558360483665802 337284351035118046))) (.seq (.seq (.w4 474611653622829530 134625065024819542 193169137165472586 228071557513028730) (.w4 212027999527318294 256605298371667314 76494812943683494 212026921484486778)) (.seq (.w4 211603725343332666 156188335016581458 61999736602042709 303511477113394386) (.w4 164030867996742134 162208324252413138 228353539343325058 137292235312793726)))) (.seq (.seq (.seq (.w4 77057805772720262 227226570226862218 80860157874739290 119140741526004858) (.w4 337284350983476034 192359806683779546 360369422147986745 212035652915758818)) (.seq (.w4 99014437989614802 471129911634887762 114080204924195318 159667541845680546) (.w4 476327354671640278 158265174881276206 156153910701137802 76775068090174962))) (.seq (.seq (.w4 76070938275809410 328558600970122190 228071557513032934 228501750305983210) (.w4 156188335016581002 414546380365042801 358815533152802142 66362735983006034)) (.seq (.w4 57224140650126962 61302259676156406 28640579390614126 163196828241042630) (.seq (.w4 211887308994056534 229760957191887190 76776489724352902 76494688506546306) (.w4 193169137426958458 72415302326362 160947858852099122 460144218424809342)))))) (.seq (.seq (.seq (.seq (.w4 337283861424583814 187645273461428698 488579092185679038 134484117048997218) (.w4 76776915054302370 227226570226862210 211603725481092218 460144218658773330)) (.seq (.w4 337283861424583814 382848169810268634 487177846341964306 173463827160043430) (.w4 158684479765289814 229620232804309382 77196872660235398 227227145497818062))) (.seq (.seq (.w4 470133582004688990 211603725481092218 224270095008471378 19915186000009599) (.w4 469012617359065102 224266512843211406 358952637252282811 227231672563476562)) (.seq (.w4 473096035888207746 43423985972222302 9789924985444699 229628019364139410) (.seq (.w4 92260396936923882 76774840646574738 212026921484486786 160947858852092218) (.w4 160802873547495294 109286033842149727 102817757273722310 233701800182091674))))) (.seq (.seq (.seq (.w4 159399557632437598 90709501083456002 113930057059207302 193176442803652758) (.w4 160802873546708874 484671569758459994 293232125669348409 363179924578574942)) (.seq (.w4 161792120550136018 64390564306815914 80856648877932546 160943344695451530) (.w4 76775115461302142 212026921484486786 224270095008471354 182334240338780595))) (.seq (.seq (.w4 180219364063644706 484637910026232018 303514745708293470 97040965790670730) (.w4 105065485155504914 76775068132117054 76494688506546306 193169137426958458)) (.seq (.w4 72415500375946 211603725343339570 224270095008471378 482976363591934387) (.seq (.w4 154753287564637489 97047167782556050 165733130878656946 70573045127518) (.w4 281695113316217906 275620986 0 0))))))))
def a8 : List (Nat × Nat) := [(2560,391227439904458908170707001370),(1622,4158324819639519425809888802234394),(3431,10035677334578592456721),(2102,944968849605180027434057219104317517159622040100536098211976469073599608643985439)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 126597402046177497 92256191800873222 76915380362086542 193176442803128442) (.w4 227227635094067070 160797530709890954 266773279157885158 181209418548318930)) (.seq (.w4 154603899935986714 322364137167065658 76633905431119210 228915424127431630) (.w4 223149962157066022 153340183421728346 76494688315574406 489597382081054842))) (.seq (.seq (.w4 469017977397384225 366552719159926034 15423431571079182 180355415610687918) (.w4 324485219596569970 55955819828418566 181482647157150182 472948460630377834)) (.seq (.w4 193308835533239430 476758079594633578 219205108685936734 10631183684311270) (.w4 324510366593253782 415538083775065537 354880720422764850 154042706649220810)))) (.seq (.seq (.seq (.w4 324485219599847722 50174489040988230 473101735112540586 160798475729048950) (.w4 54261287738216934 4293010983818278 219494662592074770 415147095885158490)) (.seq (.w4 452546296521894685 105065214697214182 410465602881402598 163058672200133878) (.w4 346571002308526082 385139619485651474 4305161642781278 228632862389502434))) (.seq (.seq (.w4 322364755606575462 212027720118252782 323884814366349398 92262496904222794) (.w4 76777241306139562 422850721264638666 353379219876054 219199099836628998)) (.seq (.w4 96759490753536970 224270155022145438 475769816138295511 92256449642570046) (.seq (.w4 76774625720471026 159390112998700102 224268823459338334 75230812734790871) (.w4 175997759003756134 335600659278792394 77350383285769242 351072484434577550)))))) (.seq (.seq (.seq (.seq (.w4 494060885712086 8105309967549854 14285286859669814 160804308005759190) (.w4 109708508031157766 160664511117724350 121110112843404282 219494662592074790)) (.seq (.w4 224271658266728534 287048626795488579 237501239815113614 85219583710797626) (.w4 92537250160249774 219484977290349122 96760371282249978 210620070356521566))) (.seq (.seq (.w4 220326864134119391 351078802683796694 50172916755013598 10918449357853202) (.w4 119136751498887558 219203686937594926 468269228172185982 479565587974391942)) (.seq (.w4 224271898785816826 485903482577139007 91974300205779146 80868322438089282) (.w4 312346307416230590 76212560870969242 224268007425902734 220336892579053839)))) (.seq (.seq (.seq (.w4 86069557700270686 76774685831269870 160795782441928830 85049388088367190) (.w4 140535447087419482 9508540340705402 119136751798130762 287076135993281582)) (.seq (.w4 237501240108977037 99434877529169722 77335496909850998 92396985301534862) (.w4 89449967793285334 157556037240426998 54259165961200962 109719438665517306))) (.seq (.seq (.w4 415110270728213522 179937781763085066 181484687221525882 219205336558937034) (.w4 335630569583220826 84660323394062893 83248606201847610 125751288821127774)) (.seq (.w4 76633883919583810 475355837463201934 96763713100386778 89449386584807654) (.seq (.w4 470844141529638651 281696758411373970 76212161118671098 125752770585102478) (.w4 219203545229757934 36638157524113498 10909240554488874 38925540203890262))))))) (.seq (.seq (.seq (.seq (.seq (.w4 181345740718146418 218363986709388502 119136751678463966 171493678385138734) (.w4 180358795904225750 281238460582006130 246364149697812602 99434877592483026)) (.seq (.w4 77056135057049974 169528078008126022 160798990997193178 80854106162008498) (.w4 109707825131369726 119139822639714910 219494662592074506 224271658266728534))) (.seq (.seq (.w4 452542349466970327 179799659774945102 323631028072166610 75258595182134) (.w4 99434877698644574 77056135030049710 160795400178174518 476749897813791154)) (.seq (.w4 119140977803466846 228915424143808354 86071137181866214 76774685831269870) (.w4 325880856282728574 218360881398880386 48627626494730206 154042706649093154)))) (.seq (.seq (.seq (.w4 164174998303084838 13726704920635606 165440265578820862 180784289725754902) (.w4 322364450606483706 219346065217762542 333031308000434058 76774685831268750)) (.seq (.w4 219201840109389950 102959416965173634 85089299068063642 76774625702643882) (.w4 333058090570036294 96767737142384726 470812248243375418 76493150743628358))) (.seq (.seq (.w4 442028110699236842 224277623989679537 218501627644915007 337960654788563330) (.w4 162908635727988070 293236089814193178 468306335553233910 219494662592072262)) (.seq (.w4 80860668733757526 193306288335818042 323949358005164394 55804443891402689) (.seq (.w4 71853520871564286 181350778907329990 180784285474689510 51305310841676746) (.w4 72505546835510 219205336558938318 354062224267354 61444542265919062)))))) (.seq (.seq (.seq (.seq (.w4 155454947712242714 344882216829655802 380917305903349770 485910547479990802) (.w4 104782274934540438 367535953043858422 161219657111245370 193309436540949046)) (.seq (.w4 109719439004997994 219494662592074770 224268140688382042 220336892571986127) (.w4 86063699565157162 76774685831275826 219201840109389950 333060169044920570))) (.seq (.seq (.w4 119144998100340178 244710260770017754 220749085079184689 244674947737660734) (.w4 333060169348491470 119136751678468370 180780652163961398 219346074047292362)) (.seq (.w4 333097294685476950 115911647965293917 297310742698855910 84660327517201454) (.seq (.w4 103655542013370170 76774625720469822 76071243208134134 490554755698329730) (.w4 80858594370467014 109719438701432122 322364450585646098 219346065217762542))))) (.seq (.seq (.seq (.w4 43009112530720998 162905861425399798 48629799738081290 132928445436725310) (.w4 312659624391676954 161780472441150506 484067525413509274 92534901177263922)) (.seq (.w4 133071450948187634 137997473301739126 77056100670835630 477314011488782910) (.w4 160797393058990782 119139800828809650 219494662592074506 164036013250648150))) (.seq (.seq (.w4 179912262154397910 163750294954909726 132926577247726846 155870558777576118) (.w4 236376869058588218 134207894755812194 467051612457472502 164032010187387922)) (.seq (.w4 133351585670050946 113930160201994018 159246798165051806 73540571181162638) (.seq (.w4 77339465817855010 473102001569073298 466617481323287014 419192504122152310) (.w4 165442434462974074 476758079574717694 212027720117983326 435005654))))))))
def a9 : List (Nat × Nat) := [(1506,8301904123566503477279),(3478,633902378211841071859270500486),(2305,214033902670320986962834057152064407068257587162103819),(2949,280426735725181191293379117331598924832785),(3407,2431060290251847735899681761544392147279675402),(67,1022604366470904948076194381964),(2039,23295113405251517106607123982983516907001029459978),(97,1563299617911541206653541061341361952239478524467432620048),(2494,124527440017552378221011083),(2613,34231779263327782140305050985843384348),(657,1059747705584222243092367024267),(3140,1111736049299474852464137740427),(2895,90059943338073988016092944070788350091),(2450,2176332257280137339735514780361221301046736984827448623109),(3391,34231779263327782140305061431203848220),(3318,329432215277029133527271212149415879106588)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 306153475676517337 260012834054941182 162771927220818950 489842362354578394) (.w4 77338602171076438 77200038060689542 473103307465230466 4305286134830454)) (.seq (.w4 477316240536568290 159390439055370454 54261287738216934 219494662592074770) (.w4 224271658266728534 158121564023466199 179941913401177606 285348850476327594))) (.seq (.seq (.w4 14431096706630862 8515080053268122 473089073553277206 159390112904063154) (.w4 180778959715506530 367817922032903114 219346065217762542 30303535971768202)) (.seq (.w4 647735059219310 48765671068870850 159390009558504030 219494662306997194) (.w4 337534886148380758 4307038633265162 16256835828122986 385562424818706315)))) (.seq (.seq (.seq (.w4 269869307589107446 97187291224675362 165445651499656070 295624598331008906) (.w4 180782167992641730 322364742684185106 219494662340417482 367155766981630038)) (.seq (.w4 356138548747514493 319981628563590986 164172524455791934 181068569346648258) (.w4 322364734111814106 476759466715845014 212027720117983326 398509765997598950))) (.seq (.seq (.w4 381750452243334722 16257445557503334 181062131289860707 476758079594637922) (.w4 219205108685936734 397909855555889366 212583978764145110 472961031990088250)) (.seq (.w4 381624794726208882 181060266979308778 159670028568433246 54261287738348006) (.seq (.w4 181485958706430414 76774840651293598 99153608689792350 104782884821601006) (.w4 475355326376642678 219494662592074770 224271877303244890 232294322058606315)))))) (.seq (.seq (.seq (.seq (.w4 280565038876528706 104082255760536566 349526146003706118 181203156697293954) (.w4 164172567306638370 104783348809798066 76213952096832258 480691234525099402)) (.seq (.w4 181487685109101722 349563580937085898 163762977988744225 216388864506404646) (.w4 70731542472628130 383580043893212982 162769886797571790 473807424080515334))) (.seq (.seq (.w4 476758079595287570 224271877310060638 365145572008437455 378513477466783762) (.w4 476617805831024378 328838190445166714 342771081569570442 180370186315437082)) (.seq (.w4 300976909394846406 76775068081794322 132649495990571198 125329115031472898) (.w4 410475554688928674 162777622429632630 228632969866711514 158401699067009382)))) (.seq (.seq (.seq (.w4 180791810387018190 219346074047292362 83288252968802186 165438405771864769) (.w4 219205727136854310 362722781993968586 84806635816670 476617806188457486)) (.seq (.w4 165442456090902650 164174998332838382 471133442240225230 181066065397494734) (.w4 54261287673729498 322364734406066638 144622082414286934 224271886150994038))) (.seq (.seq (.w4 365150056052464075 154045531832952902 219204172289871786 39346030367383503) (.w4 55955832864440322 181489733964990546 473089210996961038 228916502134460890)) (.seq (.w4 161788967776617990 482661567950173202 322364734008658238 219346065217762542) (.seq (.w4 32686426834540426 40886269801337282 43006424844410258 71715622312284710) (.w4 217094196757858306 181483256881030598 348823399220841790 72692933547206118))))))) (.seq (.seq (.seq (.seq (.seq (.w4 41026685165045090 6685419419927466 492591946858514 50455925073444866) (.w4 359247447847142814 210760880853428198 4721124884551522 159390112714524006)) (.seq (.w4 180778959715375458 367817922032903114 212027720117990638 77058394548670966) (.w4 224271885773256086 181062131207405703 76493361379606662 322361757987845130))) (.seq (.seq (.w4 219346065217762542 83288253107214218 161929250302661637 165440914490209570) (.w4 352060628870630 422847327851315214 16261878057209386 193309363454419130)) (.seq (.w4 238772782065326442 322364742655611314 248306579801315414 161923379224451154) (.w4 180355394371394962 13028635270129454 50454404608098506 294775165576480158)))) (.seq (.seq (.seq (.w4 228915424143542506 181062131139549826 76212547751715786 381192454659454022) (.w4 247633143830255846 380211479682691646 104781596602085106 109856074787653750)) (.seq (.w4 228637887659971610 212727163943063958 381192454553277814 104782244044445926) (.w4 76212990060606014 52157608417634870 219203502314561870 16260014103667658))) (.seq (.seq (.w4 228915424145639658 300023985186869778 221599918112583545 485910547820908750) (.w4 76774651516358430 397375504662333558 159390709984470830 322364751274642750)) (.seq (.w4 219346065217762542 68611712912169190 322364755507348678 97193754962207415) (.seq (.w4 274091749695230674 104086047929601402 99434907553435906 77057625383963566) (.w4 147567875919122626 219484977290354638 154041486820707374 169486332117849122)))))) (.seq (.seq (.seq (.seq (.w4 75234063919155914 326172115265850466 76212547688008590 154040391931474194) (.w4 161919663783748278 136163823027821970 348823399065128874 15271733338114066)) (.seq (.w4 299994860705611786 48626668544134190 162777995969898830 217937899930593874) (.w4 367822259817482558 160798097544644102 219494662592074162 224271658266728534))) (.seq (.seq (.w4 377675640973732055 401039962441063942 55945000664629694 396117770636427286) (.w4 74240337374024174 268603022121043466 141103726783960102 161219657130385358)) (.seq (.w4 127299508646519754 219346065457349070 128709048480371190 219494370362460294) (.seq (.w4 401073501480229354 59040877796853689 181025397362198610 370327640058047514) (.w4 216104494697881158 52851761163343866 216393274340246622 470703528453682134))))) (.seq (.seq (.seq (.w4 447481267765974390 386822525474900050 401036474607141982 161365368172118298) (.w4 476748738019922294 469294092190029910 467182299587481622 401073501688371294)) (.seq (.w4 179797138606196665 220757129323024066 104362218640970262 330245389093904646) (.w4 181486516778772634 90147410256927262 486744196454884874 133361008893964862))) (.seq (.seq (.w4 76775506164518142 469303412215451470 161365368172122546 16259064777742826) (.w4 219346065217762542 216392020166678758 378802683042803286 52851928514372554)) (.seq (.w4 378832271038548050 322364029616465065 151084894962553374 130114297246721074) (.seq (.w4 99014194303275614 39341614984012834 161221482472080514 140533509771305930) (.w4 352865308059568210 76777348799859626 325494652771436438 0))))))))
def a10 : List (Nat × Nat) := [(2712,554635525164064723181580312605),(2577,699654776809546227699524412087534486650891),(2035,84411150289070790881828598931027197998),(2613,510093260755058856909051641887),(419,20771662167917747241167071286583885841),(2822,82417308265682856129623761742222393390),(3178,174245343221412647765820995836733064192026),(2849,318541518020846781155253765366275836731421),(2691,10466032874649816698595640265146397),(2965,2819571881713372670065171071500305),(288,175866787467176317425641565114617285220826361261981725),(2312,23452698912612699509749783078790857359406870781455522954018862)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 403707180014968157 213151863229459178 71818343688290 159387492670319118) (.w4 233277311429186022 162763401470218614 476749854937386906 224271881604896862)) (.seq (.w4 403707819784701059 181491451936706578 490408799920925426 181066546338532402) (.w4 322364137111356546 219346065217762542 127299508713492970 401034614967964054))) (.seq (.seq (.w4 490407355608045798 80295657140194354 12889683362683110 6825770332924002) (.w4 248366978791309502 76211710149080513 105384038534024114 165441790247902981)) (.seq (.w4 248334513072186030 181343893832930330 162767193903662210 476758079441415302) (.w4 80297431017396318 142230095023615111 181345792231673950 322365906559240254)))) (.seq (.seq (.seq (.w4 328875170075580902 134203213376463489 76211753101241554 219344239749434274) (.w4 140530266995497446 330214818771569518 159670028620202466 109851135443018370)) (.seq (.w4 322364137167063918 453079195763675626 417367100022395322 128286526509484114) (.w4 493921567823434778 127301982547546546 165441760257182634 408922610243144382))) (.seq (.seq (.w4 76211972348906166 76775115663281990 233419822873907022 469291884497538362) (.w4 493960243989776618 3729747455712729 391754126813369718 181482303410079430)) (.seq (.w4 163053629622652686 74955887632783986 220469581364794402 176001212574011926) (.seq (.w4 161219657007301454 129411326882288106 138278432840813394 299564917406503326) (.w4 408915154193287870 76211972348906166 76775115663281990 233419822873907022)))))) (.seq (.seq (.seq (.seq (.w4 469291884497538362 493932026054641898 322365906649162882 490098193295675834) (.w4 161221482491222658 286476695056259302 493928293593581630 96762072200712734)) (.seq (.w4 92258038886240670 467182187975215238 171492265557046298 161219657036278918) (.w4 219205336558937034 224272311047755866 74951343454858375 372998160624456250))) (.seq (.seq (.w4 60589454049618962 43000132752179202 474079768009049610 161360394618740686) (.w4 161500337520841206 140541283665904098 328136603454870534 282819101829957774)) (.seq (.w4 127019678750938138 171492557383864806 76633905454982090 219494456350946254) (.seq (.w4 224271877310067794 366979420175379335 431720382652951042 161501235381873542) (.w4 488293764598670446 278032433984769946 80858607063469798 151232269020106314))))) (.seq (.seq (.seq (.w4 233568101961107590 219353757504189486 366105335023474774 55943154226640526) (.w4 161784441065381602 224265705442063442 63122668588277475 359373187504613890)) (.seq (.w4 378241837925083498 179937592906131431 32592730869273630 181482002741790586) (.w4 56226703214837770 214702982306793018 161227894908983258 179793329083060714))) (.seq (.seq (.w4 219205336558937034 36916351150528602 152353822409950066 181486495384546290) (.w4 169519862035688435 123501860006859806 395869208163068914 37940832860056009)) (.seq (.w4 384987401544206194 232013693293897714 431713433423124926 153337326973030890) (.seq (.w4 409481226588721646 365713482471245966 165437435246092134 159252952950584886) (.w4 294357943812821410 158265995511145418 105063719985811138 80857322898395034))))))) (.seq (.seq (.seq (.seq (.seq (.w4 328136603197706742 127022281679900390 128709353190274130 401045713103947910) (.w4 181305588199922158 158267794674229246 175999120737504962 391325459040111510)) (.seq (.w4 161503417029435238 488298729823998558 171491097130634982 476758079576412594) (.w4 471263356116473942 219494456264300634 128708502723300266 401045713103947910))) (.seq (.seq (.w4 224276412808763274 398640909575295755 272268270182400014 13448683361479018) (.w4 396817837421439486 181060438843131254 324907440670970462 161219657130385358)) (.seq (.w4 471264416973005770 128709048481026578 77339465433024646 76352421865392274) (.seq (.w4 367824553688380366 476753475236467094 212027720117983326 69325098530085094) (.w4 237360360714993666 238916431737325110 322364222912929286 74954255675885022))))) (.seq (.seq (.seq (.w4 132902917193008502 135615312710806746 181485331717230710 49202396130257406) (.w4 161782667344679298 469997809931193882 76775068134084302 158407171076720770)) (.seq (.w4 219205336558930002 320086877865711706 8097892559030986 160657334086869938) (.w4 181207730526299602 159250882837818094 37240070576607614 142228948253475242))) (.seq (.seq (.w4 386829715049218050 223005351547700318 80720678640752822 479849515402726446) (.w4 161219657111242834 471264416973005770 105074878231417362 128708687390248434)) (.seq (.w4 466617481323286790 158411268258475142 219494662451560910 286477628119783510) (.seq (.w4 386822490118396134 181070901768164390 322364137229727046 219346065217762542) (.w4 76633905449079274 233560332667401166 224270421259397334 161919981666344911)))))) (.seq (.seq (.seq (.seq (.w4 287320631262119998 181070905778313754 102818294143190582 180355093928676626) (.w4 158259604165047362 139405715648749518 76774625731612366 162767193879152754)) (.seq (.w4 471273823235674614 322370442192432262 219205108630107374 212063054814189658) (.w4 229062312027302181 338837677634820466 54396364315887318 418882124891230774))) (.seq (.seq (.w4 329688949599601454 269477756569591274 79458632407781037 130114297140949482) (.w4 224269072709392474 233417464918618603 102963793643542758 490402228892279046)) (.seq (.w4 377648832725586406 359245622492212222 72076362851742 164030038815354478) (.seq (.w4 359210018264385034 43422521273430006 137856864668133251 219494435093683750) (.w4 116996325617375722 467188136504922202 224272311101895706 358957460368303243))))) (.seq (.seq (.seq (.w4 244817969186318874 15974201311171822 244854734925529546 167523226921281009) (.w4 162910512796083126 107458830160171194 191197717115244746 108159884798629179)) (.seq (.w4 158545133730206186 445052907007707434 492591958799006 455960756904461722) (.w4 12175366915686761 454270262034379374 416944208940435185 69561414007591442))) (.seq (.seq (.w4 413277715467143110 52570453602150334 491681424509535703 224271679741696090) (.w4 159526091548702363 217237961939026694 444248801948407826 338545718664571158)) (.seq (.w4 228629757130507110 159668336400079206 44966149403909646 33573889590920346) (.seq (.w4 37788477653976086 633325158728458 159539199855110570 68189127934157594) (.w4 338551065757297322 315331002 0 0))))))))
def a11 : List (Nat × Nat) := [(780,596749668410752717875871826059),(1764,10072548322874245767197),(2208,581894387939305629981875609739),(1976,281787864482891463733929314824544994934801),(1506,61964569482183650612461599),(2834,32155533919821659310913870589279012315578369302557),(2976,26254545069221245091062305996006367242),(1914,47135301240762974413544220706231890087631449825316),(3194,5172596343319115196170440035885066),(3180,42373929596205043071676591182808563851),(3484,626470505296909591060782882955),(2971,20462572997308152284047387478349808335830143705098),(2528,11693429364764998210697952138323272397700007845919),(1929,5192923327529963396797048089436284),(2338,5172593867439036715500026606076043),(3069,19259995163644033548378),(1739,8113478886480842356023238978691101),(2428,708130115142849762892699656221),(1358,123942886873562249462930662793107938279214367277293363290572599893659413381131),(1346,631420149833731667574245171339),(3239,2078243561005906406354783879178409828477215202181650923532),(3227,17780331217934466189083309634687836172),(444,273906784798645690580244581706068026025843562312450074),(373,174245343241695053439873384645182754119687),(3494,10425752809460643154878395704737797),(2405,158851363411827321506060639158909571028310217177249370033843837439033376949476542860446613595952823563790414088552453)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 38493062737632781 44966561883034162 160375275194095970 341360433731667098) (.w4 341394166584776542 364306988017066205 222026201104626 50455925358002186)) (.seq (.w4 51300187082137514 41452084487980526 70299515005403622 356284393107685806) (.w4 41448562878383166 356312821206815194 76776223811515977 84796933113055350))) (.seq (.seq (.w4 466728138071804270 341649120393366406 78886478315332582 221595068889108298) (.w4 407366994431248502 84656191337990506 219344231134596134 217934468265480602)) (.seq (.w4 407406688522668510 491286231583372937 85932986456550649 78579453706049626) (.w4 224269987393517042 223991441729039611 50145460244125782 422846851294365706)))) (.seq (.seq (.seq (.w4 190071387573650206 181064386023068914 34980847715981626 420734723756987314) (.w4 228922429219210642 28500602114611514 363738119911026359 183452383601950722)) (.seq (.w4 28512181361513762 161221482534208662 18367588020752858 353327674229266) (.w4 34979165040880758 422857077437052418 181345625018407274 308579783192155126))) (.seq (.seq (.w4 469153315913927658 227225612133408834 470982963468110186 246084337125760598) (.w4 352210556571956214 219205289017159266 158402948835784270 76212547751971586)) (.seq (.w4 80293449454267642 420776749990482354 162204119453208929 86773198112496234) (.seq (.w4 84522553432541626 136306656416045162 158555072207456454 146863754623399510) (.w4 405115186344694122 81278805217064526 88890715940262274 224271885899864114)))))) (.seq (.seq (.seq (.seq (.w4 33003909861644395 492583357317738 50596658266845086 228922429139129718) (.w4 182894080736168062 420749038982599866 219907262738927334 273256206961545690)) (.seq (.w4 138566423337055830 468030027526771230 104782086342520122 157709105640575410) (.w4 157289070600067122 219486806944189074 81288262659543086 420776749915507166))) (.seq (.seq (.w4 134202882716406957 479569701553805398 246087716938261942 99164552509076470) (.w4 417789982486891426 489139830393475458 219344209676145014 405115186091333726)) (.seq (.w4 224267638055831814 74954934058661183 422857077437039974 188804930704185706) (.seq (.w4 161787430333519082 246092338508150078 407379033588437514 159391903775536778) (.w4 104783898817011286 76222099882838786 219205289017158906 81290826758818270))))) (.seq (.seq (.seq (.w4 163189951822369142 134205514415970534 77057638320643102 239338416295446654) (.w4 219344175430700590 80303100241055298 424549448431671526 160513517262014598)) (.seq (.w4 317442272263610442 479567928754507494 407372170230701038 158129316714722954) (.w4 76212547639914082 489148076905012822 158545593218828946 219205572484601906))) (.seq (.seq (.w4 158402493571209310 112917399471327710 166145722537413818 71376172297338) (.w4 228922429219210642 167834559587750506 485443874678706810 411874098848926726)) (.seq (.w4 237921627002307210 219205572485778042 224267638119544406 86913935479573115) (.seq (.w4 358672368929540522 491259293683494010 236093834921711666 405115186092380682) (.w4 162523458966980842 181344379434243377 162487093602493526 219346309974138570))))))) (.seq (.seq (.seq (.seq (.seq (.w4 491250854067516490 76787235851016278 79167188817479878 127583332894836922) (.w4 72692057688971618 71375960997898 50313658591151506 50595142102754510)) (.seq (.w4 210481909795073778 331549182436644214 420458733430978021 130680360739613794) (.w4 331512761032052286 50454400323626074 158547766790395254 76776219205638458))) (.seq (.seq (.w4 166848740134684870 79307934876251282 76211972402776250 219344209892027642) (.w4 127592850538826906 290842886795758918 489142562085342950 161784505741021558)) (.seq (.w4 491250901308749542 219209386343860702 28370485312461030 5137144032198830) (.w4 370350724444920238 210479405876718270 385023135945922874 224267638073931237)))) (.seq (.seq (.seq (.w4 21181007050094055 21226112794559754 238058838155527085 163749281395836134) (.w4 318140642388545982 21186642140538682 109568981720040430 186691892615515026)) (.seq (.w4 80295601307328698 28361316284436390 293232306130064018 158864129604258730) (.w4 3870498270555869 70375187098174 44263312371811594 219205572515529906))) (.seq (.seq (.w4 160795030873248230 147436483068265254 224269506492436754 287177690478064335) (.w4 77057625455659218 157278384968765314 141516550477256926 60740240409467110)) (.seq (.w4 45106367165564874 38502335622874366 147427048272499898 162767825372123694) (.seq (.w4 383017077054286759 186701169683531006 161642814615917014 457612751690080226) (.w4 407226321557723642 132086816557305358 77057625383963274 138993063895830390)))))) (.seq (.seq (.seq (.seq (.w4 162766803097562022 227225474778601694 159528393534019674 140953574628856282) (.w4 422285546234778010 159390125651602138 407232685729356006 76493167968456358)) (.seq (.w4 122515533512641790 219346065187212582 285172886853063222 416970691861884490) (.w4 285498444162741345 416936422190158098 190496718297305582 397658706317352214))) (.seq (.seq (.w4 45952424189691462 37226481108330546 211121265508674 45107750187237378) (.w4 41317085045130494 157703290073323570 158545082194002726 161221482682068706)) (.seq (.w4 216109004148511154 145185555375954150 469296969688223442 178539426277690914) (.seq (.w4 219205572504785894 427601144919038046 255373294588333794 127303747840587274) (.w4 76776369452954650 219487236728491854 130125536227072230 227235529268466298))))) (.seq (.seq (.seq (.w4 469293039868909654 467182299587481162 486782632083790314 373881307616706973) (.w4 158545649128385614 265899710741808302 270714256184770842 219065685402783018)) (.seq (.w4 470839593137147454 161503924060105090 3729747494244078 227924364715827478) (.w4 364164051832215882 424112548253873286 157278955763598118 159530863139952954))) (.seq (.seq (.w4 159386492052771290 386014590348364010 130960131043171197 75652200645856310) (.w4 190356831193074986 329402789896067386 329438119993741818 497509730813313)) (.seq (.w4 331239777116697514 322223879867435094 35994710043989278 379498639944002013) (.seq (.w4 169941614594950398 134489576267254478 16115728909144502 190069974621948126) (.w4 224270198079559994 450862596483878639 21749639671389218 236029426))))))))
def a12 : List (Nat × Nat) := [(2425,25912844604881887367486006841631436310634149021723931170619397),(2531,14245736971384773349539277419219715594874688633398170291100345319657947142),(1732,8133872720059455612772996267204684),(2894,2609467614963950063141109011213285344381329424),(3490,579418507860653795291660648587),(2968,49330274492493645618379978704783886445945048580112),(2878,162608086668934453493072011),(1799,9331032538267948953940272023216262),(2989,39050413319444793645324437402829308043),(2502,61963831594398607073222795),(1185,180195405171900379148027811434046967844663793404460734482171265040),(3475,175119594755063670054478636476782655463481408513122363),(2735,167629854847018604828574430930705238603332458668761093),(3449,11074792401422472005518782171963531),(150,2141100230078477120083676568030321129493364744),(1128,27520291487802831297054731164291352471408885895961528141873177),(27,190084184051251779426855654367560953152021145363644433),(3251,42374274424413263138386659421722329258),(2793,12806728240163470805291039823291821221498086157945835993956369),(826,190836492476325706211527669231592270182676459067867194),(2962,260433200847254306623590596548671362843820220131541002),(1881,154166228111496972721143865486885015276161861647859729),(1273,38884381514428997695932308401531748382),(3458,579418507860667295093412544528),(2742,344404639421550419873738896825016314486801),(3282,11419241639932123634460984233635228883430523772944),(955,12706233312575192246001034505704819437137946620783388799524893),(1800,35957256114173478545271408320147022063139919640545495898249250143135575688638813485276120345880010767)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 9933501305920545 70375187087646 44967004108828054 158401329634283958) (.w4 176987418282361290 126175377278212410 219492721339479714 470955429568122506)) (.seq (.w4 257490189410701842 227227325749724750 346819441510783430 178956184188028938) (.w4 277505639014273958 299144199881696769 219482550586519006 224269184292295198))) (.seq (.seq (.w4 110564241550254391 186692785985228066 385280907142435218 25123040049829798) (.w4 364158253278757470 299142992808588598 34978916056633398 253399215880078290)) (.seq (.w4 217940953877648294 42155716192833974 140672129894908362 74526313628372618) (.w4 134480466252207390 75547781276701214 407942627488376073 134056660426372854)))) (.seq (.seq (.seq (.w4 493639074792016006 75510080011178006 134480466251289894 217936980863815306) (.w4 227226484198938718 175257462498333242 399916394505646802 394141841080790122)) (.seq (.w4 46374576857350510 70375187219782 157275515521139982 400086767111049746) (.w4 42857166035031057 386404229823924366 219344725059242666 224270090605758686))) (.seq (.seq (.w4 74240255984315111 155166046763815646 112103008081354170 116605838959777050) (.w4 125897979315822446 107175160435256102 85359612483537046 118018350768130414)) (.seq (.w4 81419959435202670 180783001238965110 386396099317007566 189930989423628758) (.seq (.w4 140248804976436594 161925681085094042 113684174478055542 176982908568154857) (.w4 386965564987736858 215970373501594 216392446226931938 12314902106276270)))))) (.seq (.seq (.seq (.seq (.w4 64396568877018054 7670581833303606 418342186724294762 157279063326403578) (.w4 235953586929865090 54400045238915578 337283187062800846 67484090986238426)) (.seq (.w4 377715760198134298 151226908812709973 183455755140533446 190211450761323602) (.w4 189930173525072422 49444027659789682 49752267953876594 323074992705175914))) (.seq (.seq (.w4 214284622158043782 161641818037103086 54401763226227194 134761417187726522) (.w4 238941978169513238 51300324491200045 157701305663817094 51339799536930442)) (.seq (.w4 125057720270787493 8942480652569778 49470925864108262 774719804999094) (.seq (.w4 13446862067400718 257485134297366902 46384403776216686 235530949463179690) (.w4 162204789465750062 73963354931922442 16266976081287114 328555663135412610))))) (.seq (.seq (.seq (.w4 188380729562830106 224267431991904326 144753117846216303 180779788666212286) (.w4 297877398898157102 212560100787646 227933530369360302 333343242043201862)) (.seq (.w4 274086260731348246 221595975215287166 16256840028852722 73541146739544634) (.w4 110410997057263562 328555663101990122 74244825612364178 300404175350967331))) (.seq (.seq (.w4 333343242043203858 214273322101572886 268041548641568202 71784003217786) (.w4 54399972225652646 40326888107382730 51303433909508686 478577831371548462)) (.seq (.w4 130968364305037070 188382138293619778 219482370272593990 74244825766760350) (.seq (.w4 52149778591847714 186693275512941290 224269987597584290 127723598137436907) (.w4 150955213633299082 454795528063225718 180780995412823066 190071727161806106))))))) (.seq (.seq (.seq (.seq (.seq (.w4 74241299652610018 158404881642230330 328558364582154754 186690350802342446) (.w4 157285570274985890 15410770224552418 54437067702477146 454801072808988533)) (.seq (.w4 118013291098738622 139123678150830483 180749999852031998 258187898239526566) (.w4 190070271017553454 353574871024998882 125751963209764206 80294355713821435))) (.seq (.seq (.w4 419620659864376286 188379402385949498 162204789462862586 419648818562929850) (.w4 89722655053786497 387984915202512946 118012075604905441 143777464446161370)) (.seq (.w4 144891840697665654 77490974756374662 130959332936060418 167268942761636374) (.seq (.w4 353614778733375126 158405049166269298 161221486791430658 495890891831708298) (.w4 470984767384129438 142922198730217522 126173522818435206 219487322627837786))))) (.seq (.seq (.seq (.w4 450720569353410790 190501940964300010 235669131242965642 236242247747573914) (.w4 219495203607876794 495890891857532978 333585930012267802 468282559679369490)) (.seq (.w4 107466848538398250 25275287030700262 163890182093602822 451561416854176882) (.w4 44129859138950238 160797474598497210 178948620608803302 151085556026415334))) (.seq (.seq (.w4 223987610618246166 160657192752455426 183452383616641930 76212157094638114) (.w4 29637604817965470 157277289376451050 393855083227453490 160375288032592702)) (.seq (.w4 471133324784802022 356572113052046706 161221486826164754 40040706795442718) (.seq (.w4 491505078552954534 76493713386576610 219494697088398346 264206840788881846) (.w4 410052289689486506 132087731634646378 118152009920088642 482673967451015310)))))) (.seq (.seq (.seq (.seq (.w4 242141999510664202 95212641127565794 393860559368164214 160375288032592702) (.w4 242180877145411990 89581762918812209 219494426518163174 113050208450056598)) (.seq (.w4 406522595418639526 466629520117017922 356572113052046706 92400996697312118) (.w4 121811236186688582 34978916044051550 392169901154436078 159532636784892642))) (.seq (.seq (.w4 59885023366025758 161220253989153722 21287450486968782 210198768658745354) (.w4 17533719953904042 88601999269997391 85653830628214958 18930181207329994)) (.seq (.w4 229439905123468258 44978415794717990 214173825076762526 229202302194227937) (.seq (.w4 466618267563896455 107457940908879138 77056122197051526 224271881776729770) (.w4 141796148501059963 229479572413295862 403709511950601198 224268492820125786))))) (.seq (.seq (.seq (.w4 74521872641338615 189925242847822330 281135599167015730 120405484843244930) (.w4 172760096817746386 342353473201573742 80294635013867706 108301798851154294)) (.seq (.w4 162769667926725598 105067224644261050 144893498554779846 104607329243303270) (.w4 144049219833760562 163191837429796718 104680351146250150 281129839889289069))) (.seq (.seq (.w4 312370044511784962 77338310450940830 149397034064349330 163188324070920214) (.w4 233700060565802918 185145133267491318 137331448497247526 193304312565541437)) (.seq (.w4 189925792771671282 281128237680103994 140953574838702082 185145914776950054) (.seq (.w4 379504535650277462 169953464700830962 167275664188572146 330808738832262034) (.w4 442699096282697886 85512431867988562 4556025574422 0))))))))
def a13 : List (Nat × Nat) := [(2935,675162756439647948255667201162878334935182),(1971,21011628602010266471954463028857651297030089605125),(955,1477479867165796884331647585629145978350845579369711394845),(2842,10878234107086289219393803890127380607241381831565543119026564915740024892),(807,224624078368968247284447597694948839017786084367503581013430501405),(2683,1550076036973386430093483616945063553600315421),(1697,6985409892210323680288798353091020807828644872216561202279680139514560543),(1513,386136954890012039607336607176640791195016352598540298),(2116,19640344515028028450690780283498844301764908498954),(2746,10797877910861778477567013320292670584044449009791589838725146),(386,160894798471431051816823113476239268437501538717614087),(2660,12857055419918448287188246481984601821996135414916985681698848),(1834,2854839791215064922726587252147012179399368816),(1656,26415613567279543620619356725614946083867629423910599378026503),(702,6155350080597313087462070764021721377734262816),(2512,39097990164130053338422545924757638846281901735980),(2756,585354463074886268993207500507854245453963),(721,109245921725134665098234896731745624916222309307333459391754750268808121024528),(674,12857055418421687599470068359647307446118931457936817951866909),(3201,154147450979886024495915195),(3207,1067175043588452589589018804363),(2798,436951140124852311210434220635548585164845),(3395,792033187127925070736773231594420477039548419665590857465777701109805),(656,579417902770631251214570979466),(210,10345920455935610842285343794834173824539888773560414696382505),(1720,3911164656671175024647),(2771,188188649034410272619344486404),(818,186344018796314997367630568203054679711078991994601496),(608,3434595186478409832667614382250481084994494484),(1521,6510970433204938645034494677549116),(2977,2069028634169861997987971293585415),(1630,4422095194200121963131534314823814),(2877,596752993288856607574013091999),(743,1705420693871248421731048370524572488084024725302490755660101769601068),(975,123940733498369642298441852036252223842397717095564647978314781427554725642284),(1802,1671621195006440819055286223189226209506358227801754104151314738405429),(1060,318267970238601857080269709826627694644175775668841003134179380164535923893593183597523475755452051133359987039995323637390796149907287198618378449273307025776351882284966831649093768801629413386)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 126173484108812433 144752941461866622 100700741704162346 104503183743191858) (.w4 140953574921282222 235953595664763910 86066723116881038 100008255642339802)) (.seq (.w4 80295536950450674 480692789364593630 221596078248495238 30157498551048282) (.w4 44966986928292338 34699893335458662 284642740754384954 240877208799220526))) (.seq (.seq (.w4 78747175692341266 104782262049638526 467604202891579478 137291762888422750) (.w4 160657540409136362 250452748237083790 219342633668119510 108302365766128158)) (.seq (.w4 233842468899722206 138950222749571226 144194136221885626 104647855369423666) (.seq (.w4 224270154955166238 60740241685384095 45106367165564874 34692342824371454) (.w4 163753872526607430 390908727078491426 164044191083601982 282395420452785054))))) (.seq (.seq (.seq (.w4 162767206844666342 407649397124960914 144610967265417770 149397098493315190) (.w4 471133411801764102 138281276348762398 108300029627010562 186693146865243102)) (.seq (.w4 480027232642471146 219213681441840881 479958527051503710 407649397146334890) (.w4 144610967265417770 76776979403837306 487870353950717278 471402543230552374))) (.seq (.seq (.w4 219346468816761934 178951021569714102 144165021716518998 295628622880770866) (.w4 464618656216846878 190352450347934998 220614695534792702 140953574752589938)) (.seq (.w4 219204451503246342 281127121012563863 100559184105771010 104503394297908018) (.seq (.w4 17523099612945510 295624843140989898 487731364546155814 185154814157599634) (.w4 153337528944500570 145738151136399226 126178346035908622 404984563186206854)))))) (.seq (.seq (.seq (.seq (.w4 480693996500618206 81700644312265814 219486807013132574 159536858841420318) (.w4 224271877272439814 89863221066502507 128145346617084138 232575702669276238)) (.seq (.w4 357689113495542262 219204099265204662 160514183049548139 342353473201575006) (.w4 122939893787068650 250449458111384958 140951852654201814 137854712883645354))) (.seq (.seq (.w4 77480185741123314 156866188044733954 108302365967980638 77518015946232798) (.w4 77483080555378217 156866188044733954 108302365967980638 357726355261690846)) (.seq (.w4 156894208359085005 235953587002739145 88211213235163535 227225754099192481) (.seq (.w4 220894220462500303 137162974002230870 94508116162054278 235672112085147222) (.w4 224267693954109850 212865453558370107 380911911424169822 13268690713516394))))) (.seq (.seq (.seq (.w4 390202423872652874 390236856729146742 351819272212649333 76494026911725233) (.w4 219490380311890286 305613335251290887 180781854516647206 149153397532202266)) (.seq (.w4 465348520325875073 185141216362693898 190068269527806430 176982298757106438) (.w4 175291426077217238 221605544655918370 235529982976790150 219205757190085162))) (.seq (.seq (.w4 351778813325940966 218783106638349086 16119791882015930 189929233134719910) (.w4 17526651441709562 219346030873352742 218354743770026398 162769839724894294)) (.seq (.w4 180819332401280070 272545475562504813 81636973813106 68048824452717342) (.seq (.w4 190352970183021862 279298513198191062 158264225628632134 186695470432458830) (.w4 176977883543833078 17809088457159402 235524721633596050 158688212030265906))))))) (.seq (.seq (.seq (.seq (.seq (.w4 219205301771375326 218396241797388774 448331804085394205 158404963206367118) (.w4 190524635638076706 42155712130522637 154891972099091863 160230715148931114)) (.seq (.w4 177017057906332582 222206587513957 158401415427981314 23302545131482215) (.w4 386083920864416118 12741542673720578 431970058635247618 353392110152278))) (.seq (.seq (.w4 23855723683840022 229201961639051938 358957460386289014 23891741332548182) (.w4 16265790632828181 80293174925492687 278035105347056295 60418502293526842)) (.seq (.w4 5008220859765270 350619808901700462 300549414059708670 189649510254316826) (.seq (.w4 32586317557109942 268567903237901594 167869761161596450 187396297340691725) (.w4 76211645673313474 150241708120937670 322364931684769906 150348632161458666))))) (.seq (.seq (.seq (.w4 76776803306508490 75228394620916934 186984053808760894 164180117920092050) (.w4 150420034862782558 142219288783435217 138007364595552014 233556209559869930)) (.seq (.w4 315152166601036278 74244731344851374 25123490830161102 166422082295628566) (.w4 486895705724883922 162766812006650358 486332648590355666 128849429171998406))) (.seq (.seq (.w4 77056100727851146 233278196033196222 219486807014054382 210055703159968950) (.w4 299002511863421158 187112786497311938 35788217800008650 20626140223056182)) (.seq (.w4 21463568687244422 403575942904479750 212871943176787802 26119037264173286) (.seq (.w4 60871182130806962 359520994263761618 401460229276893194 36104163007861714) (.w4 159671759502377462 115062644416517126 186977259033137150 187394239999448238)))))) (.seq (.seq (.seq (.seq (.w4 145456787892539486 151226853080896042 131664887557589110 403719785601240742) (.w4 190354176896732918 186695401723859514 428344383605774426 212871874456916530)) (.seq (.w4 150347704448520642 233278080077076610 322372288984717802 174870472004251535) (.w4 23855027913174154 161787580660913526 471967782413446283 466617481553578118))) (.seq (.seq (.w4 233558781958237322 129975582510878234 322404239246430138 76927530956567501) (.w4 161219412601931918 401214239091268078 459309207991291921 303087798980547102)) (.seq (.w4 76354337423176654 144752919923591286 141656248583526894 3038610085024195) (.seq (.w4 166436483301704182 135605451537453054 163190085095199206 178530759003147886) (.w4 160802873509093470 163893549121081810 233276263294643338 322364935029886866))))) (.seq (.seq (.seq (.w4 155449810998206718 180359998641607870 140249419130283002 264630732551163418) (.w4 71135452268214 210479345747175410 160520994799427838 155453453053137874)) (.seq (.w4 162767842497991218 147856974442598942 186695397342252570 285633392257441887) (.w4 76354011015099342 147849698765249006 282113978853461614 218253640230306578))) (.seq (.seq (.w4 218225710141085045 180359229702866130 163189977599779238 178529921484525166) (.w4 458035492499436638 25125891612806746 27525279316510394 162767842370060310)) (.seq (.w4 346860903051008230 291543391554437946 285631811490616094 139121333083643346) (.seq (.w4 178530840757866350 363750433663811586 127020520455737906 147849011603771106) (.w4 129271706060001822 458071037628319870 0 0))))))))
def a14 : List (Nat × Nat) := [(743,208181237044830129605840865542550352549319424475401703571789766700),(1980,10953097945010410274903051606507688),(2100,371190361659819843823203689231543149701983540513923116),(2541,585325718925110756676864070917933123567660),(1114,212217489514639),(1123,15053511539232217399432),(626,8113520976442030566104928655343632),(2675,41874738809706428364969481659660607504),(974,4564074537002423895245243599118432),(973,344179370850112239813674639386),(2772,25922765400545613421435867423828058138),(2499,2819517401772362514500567139983389),(1551,732323380774524065161604133636750935597085),(1353,104502195289924859803880341948058055292922132087538876996005371930),(2917,15895592254062518392856497642731645545257827016730),(1257,6021551055918288347267911104667396035442122809),(2841,97021425696361371488477213),(1351,10425502715647292124743546893099052),(2682,12697977545852421140878661800031951343803617763357),(168,164386317353050),(169,294678445244506),(115,479170744340901369122917647131308959440923),(3241,923347884237217836),(1614,5129492661266951707326572854112032935253737488),(1190,110016824881924623630630988),(1755,10551929449170115747866),(1347,348483043097836368833238952331021858111546),(1301,3434659159563573686584148735516328196223303700),(1192,626161430603587419666513113917111442931728),(1337,11156498926243906709115928391147727),(1329,89727920334958217206086697816544780346),(3043,42040648920271854261818487664210821125),(2850,84577202430974619560981890868992123082),(1136,1230588872832216152117517869261),(989,163818783695780267716894925),(1550,45309372129597355052049727537286221363010204983341),(3254,2821373700993063577394051756674012563957678138)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 85195344080745177 96062791439550606 224271881476442334 6263017953337959) (.w4 397618789961635674 46797446135881154 25966707668518178 774281692119226)) (.seq (.w4 144472419984672034 163752614069083834 163194113705316206 187398462079440046) (.w4 431577205447660050 224270266807162046 319685958963204107 163893549243893430))) (.seq (.seq (.w4 210760812087677414 102954919880529826 187260555208898002 71135452268214) (.w4 144893803504151002 162061560817586042 139967755176840874 469301475461239314)) (.seq (.w4 129974955370690038 431577205532989930 186270985927727194 224270266807162046) (.w4 326588791735496683 79879114005482526 223010882547058954 253835073766754846)))) (.seq (.seq (.seq (.w4 109151889014327482 217936813303467658 103375583029956982 79449600053676214) (.w4 224269459171772954 57071110979095067 380911911770456470 351597867509809274)) (.seq (.w4 186698403897609990 161219622804849046 490927980977263122 409771755514171610) (.w4 172205410384419302 14287254012758246 238634681708773854 491953527840247170))) (.seq (.seq (.w4 217942087548210138 162769740927668598 79449600070323758 163189462260189990) (.w4 180357868178706314 23584044585818342 193304682278748170 100456182152768074)) (.seq (.w4 25404974542433409 358917638523126430 352503051527210 397628530949686978) (.seq (.w4 57080624541149490 229332396595414318 134758497037091431 40052135725174442) (.w4 256922978773837030 162774229298517174 46133555958061542 331934702798582169)))))) (.seq (.seq (.seq (.seq (.w4 387241645502566910 172199315825824950 155317013922552038 16819351939519690) (.w4 411738927893386430 240178653708877918 46093260455739998 11611562220004930)) (.seq (.w4 21603215214182598 227649886403760926 186690793310066038 178530892170201894) (.w4 108300815253312686 157280794142641178 163190621844869650 99715781538124987))) (.seq (.seq (.w4 130536449564149878 141796174380079154 16825475419179302 424819872486494842) (.w4 106612669781315394 452965940658374798 84937679199472822 253825238259406014)) (.seq (.w4 158682022795215266 160797659366364166 372286364193067882 445237829987930514) (.seq (.w4 174866851488272854 128005072934998390 166425123038628134 370216442244830394) (.w4 406386273134777718 233277307036972526 57069062279731414 17141633389242674))))) (.seq (.seq (.seq (.w4 17102317195699277 485767842983647402 103378512250474982 180357606149921254) (.w4 224270266567168406 444101253066686951 103377378306499814 130536535272132542)) (.seq (.w4 14400552032209110 169664378724746754 327013125675616734 357545380086194) (.w4 227790572219865258 406381239549367470 371065685976225142 332358062154397166))) (.seq (.seq (.w4 217936834778041106 186691433108412630 180357606149921254 389599596406575738) (.w4 178527748137092782 84808353601885386 321798592984585422 459581199957298690)) (.seq (.w4 423977020280485410 212317325312726390 223990363672221582 141797999628849682) (.seq (.w4 128007864741336070 99717765547232894 224275480757343406 79879255926412463) (.w4 180365384389956790 186308094395749562 387531405233433997 186551812234355926))))))) (.seq (.seq (.seq (.seq (.seq (.w4 166426063714323322 16125919816816870 387560804339487594 90578891265617117) (.w4 129271323758102646 157280794354851562 212449137960096542 84797173853760263)) (.seq (.w4 129128979951727638 217941842895113818 351671782686790006 158263573030704329) (.w4 157280794430878390 13023472910140878 371056129658389954 93382576062173714))) (.seq (.seq (.w4 76493417033835270 277611222182466762 351637560437314766 186829559499920234) (.w4 141796174379821830 166426063639088694 485761125540500254 56231110031120434)) (.seq (.w4 186558864549412874 217972152387966138 448612789439367529 176569097132905174) (.seq (.w4 215688617214412790 74528971918481338 136028484239032826 130538944780504842) (.w4 174867546953422738 71674701085090890 74522147215448050 76217066027155962))))) (.seq (.seq (.seq (.w4 160659125189152342 174870463487876842 79733235356476490 19080446102540666) (.w4 13018937103550482 229331748012492350 355575005991863758 212313825210078582)) (.seq (.w4 186271759015285222 166425123086078750 103376652535009654 161361227805561374) (.w4 166462768429600310 238660498951969405 172619629815603913 43009314110411790))) (.seq (.seq (.w4 180395779868267558 278419690835481837 468448670755130934 84937662011476086) (.w4 224267676749339114 479705054441541207 161496454030135734 484493659270357050)) (.seq (.w4 157284303405646686 193309887517630650 141666152773392278 82406672168848950) (.seq (.w4 455079614602064503 148421552228602090 468449413929832978 107596144234138874) (.w4 442554733986515946 144616013692213734 154603844339566710 142080247704917302)))))) (.seq (.seq (.seq (.seq (.w4 337290419803722774 30756061382906398 157703302818241210 6096206995593538) (.w4 290286104416293242 107314669621940110 30332053612859818 240740783597102326)) (.seq (.w4 104786183501058434 76213763274902274 154605068136557962 142080247704917302) (.w4 227507070103654942 82402737888893254 337290419803722774 145180006060234982))) (.seq (.seq (.w4 426790709537878698 333482944098011998 47785181220777482 10063170802489322) (.w4 478723843159698130 96765856106218874 30756250190809770 84797534485023014)) (.seq (.w4 144616013615271430 161781456245688438 188521192282067242 426932967152750534) (.seq (.w4 161224368692602226 49892906565310794 234546528770562278 154605111103398586) (.w4 225116478459388603 6127486110211770 312794533218681650 153343288391969150))))) (.seq (.seq (.seq (.w4 162765243964132334 6967972850250702 154604973946110386 121680076436344846) (.w4 142080247704917302 161783264195060438 227512443213124886 313751564880910662)) (.seq (.w4 170056222738687214 124628322574860778 364361431720494 193304682021196302) (.w4 370221287214227294 189367008734156694 162766811960517334 138560470674519006))) (.seq (.seq (.w4 76493150774169066 108025314574404582 142644567826959746 337282912100750646) (.w4 160103334041589990 454374569640928414 444665370942185818 297730622660357514)) (.seq (.w4 186842903568781434 371068271710635606 285913986670209306 84798749931016458) (.seq (.w4 110834339167931882 76493150717413518 107315605588610034 442552358729489774) (.w4 142644563531992450 246912310 0 0))))))))
def a15 : List (Nat × Nat) := [(3254,344405803084271282175783666721831252459578),(2201,4888600518301750552204690775433246),(46,82212268832963565505855493),(328,729588492591086937652338630593425783193662),(3066,1477488847089189241536113775063646044171390875054629052421),(2465,45311345961992598682234707685744887775466487947403),(646,6222255038452063460614516114908937804984705070),(1011,50972713274999303869354116013370898474129477287982),(713,344181184755350485924894326829),(432,87067922575694425236695761250326495237),(2314,1918092775435546498176064759480659750972112901),(153,10587833802973455141745179238932487),(1326,4888642606751670667640923771846702),(3210,3033173603801173257666377383360275545684295688),(1325,2687559696245677104133031976666884437583544336),(1182,40047760251845078231719815916439322640),(1695,47523957804162652318360730162981765127),(1226,4393528591809754730418114695115657624674336784),(1281,42207126972962461090319545897513762847),(1339,900825485033406528),(917,992900757478843032984318255243),(2937,5801083612431933494267470399258628),(2363,10060706582049905068493562746306624),(2163,4198954016262780390558578166464558),(1883,99565129410792235095013790111772186247720079169304994581146091565)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 304491021479386477 337282912120279570 76503238697261286 106618489446668410) (.w4 127161189151214458 436226606356278571 177129010542611106 39197218434788478)) (.seq (.w4 172905674566206274 254247738164712638 347415131160646126 449458434168397866) (.w4 133353449712193598 77337769027374062 297594429350152326 314070258832967826))) (.seq (.seq (.w4 135605095157281742 159539448949182966 233277311304535426 223708068291746282) (.w4 219349668668445202 224274763442229734 382742212028182595 400754858072942486)) (.seq (.w4 57637703087097510 190915331590000494 347419228293767218 154463188217049574) (.w4 139404431526662714 76786853471391438 161781881203532042 466629524632569986)))) (.seq (.seq (.seq (.w4 162767258345615650 127161240818357546 108021487807308502 337283144053232554) (.w4 328275467294578918 478722417093707986 279442197010255746 127161249409341566)) (.seq (.w4 103374200117334678 161788843207491774 306751964258079250 473659449678566194) (.w4 129274119841187966 74631758556542 161360467590588514 161219141717006830))) (.seq (.seq (.w4 82408909906316830 307726974495141247 24251424541837386 216676305005904026) (.w4 356570742910551958 39202385147800618 136028608798602534 140258241307546110)) (.seq (.w4 484773523816256022 139404431581186846 132084475797900270 409769517871599270) (.seq (.w4 233560980984238518 142501674297793002 127161240818357546 232996021002636674) (.w4 224268342424441206 368945230903553407 214426888825411958 307018833053296738)))))) (.seq (.seq (.seq (.seq (.w4 162767829611521942 59889206664302546 62459370953577778 161926436926328381) (.w4 70375413318350 216253211838710370 436643957103597582 161219760190986190)) (.seq (.w4 157281253722230302 403709511950601802 436680086242138202 229191766727660917) (.w4 436649158341230594 179095147790277094 295034286383503838 214279378332354570))) (.seq (.seq (.w4 478731819168896926 152212539529301786 164172558824312886 100137968248096494) (.w4 77057054155673862 59887827950045318 186834842290816090 224973404316307574)) (.seq (.w4 82404954467144238 108873952934302634 434672605526428682 233277255447154050) (.seq (.w4 162768658609019374 337284501339443154 313778110941304922 307174176706369766) (.w4 363740976130633978 191055021096899050 434709808585054686 356713528950466161))))) (.seq (.seq (.seq (.w4 471274484376739390 167416611869896770 232994208461034466 161221486769150166) (.w4 307060859402261038 121529340293221333 314058044151761030 233558730585224142)) (.seq (.w4 459690237164983534 126177890908442214 121541701512670350 233560972392603914) (.w4 129731624054626518 223154073417753549 233558730644854994 401355023810760658))) (.seq (.seq (.w4 193311846084192225 149366566358165962 403710031693025370 120969573082272246) (.w4 157276658061225102 161366411984967510 142501674265024998 163757643481159770)) (.seq (.w4 190631167955376402 337284501275219254 310824018658433254 186830211976729570) (.seq (.w4 160518216161365358 441811361913311606 39234455598990426 179091750356195157) (.w4 232996665395053658 39237466446303186 148974658093125781 212735792667897042))))))) (.seq (.seq (.seq (.seq (.seq (.w4 71766821248422 434539242545950118 210195396817520934 216385716021693438) (.w4 163891045051738006 162768658608886250 161221486795100114 232994625149412054)) (.seq (.w4 224272079121753458 441425050271131543 363076531610657386 37518358312069485) (.w4 193312937005881718 254253351778058922 409346832799044078 129704475473686582))) (.seq (.seq (.w4 162770032931443126 163753898269675474 232994792886573330 76494860160403750) (.w4 76776249193860770 233279081031470758 373134813507557382 229332882244437886)) (.seq (.w4 24001641207241074 388229290441250654 161360368720097334 191056060460110354) (.w4 127169800694207022 79028122019629350 219351695838349446 232996021037373926)))) (.seq (.seq (.seq (.w4 436080383367026918 434254602439570622 232995458296517270 225817180720667118) (.w4 403709516245832054 149012660043847770 441437741616801869 172908745691173526)) (.seq (.w4 216388434591679574 441711498656158226 82406599274991134 403709511950600390) (.w4 149012660043847770 158682018762527457 62848730240749974 279434487140528382))) (.seq (.seq (.w4 441318891439722986 366973003231998017 470674611664126142 34275231951331866) (.w4 214556472196401006 369095430007756762 67071487106686222 229341111041197862)) (.seq (.w4 190779125327140214 311668178186743874 298720509673157846 441286039165665746) (.seq (.w4 478723396707747014 220612737171793778 233420252085817838 163753898269676050) (.w4 157278024151404654 90708118122864826 309274661559405342 403709511950601198)))))) (.seq (.seq (.seq (.seq (.w4 225817648937769050 434813935758412070 474089070855391594 121678440160628842) (.w4 232996665373168938 486360419561186674 441156155318014769 233568703546724762)) (.seq (.w4 127160669535016174 82406599268306306 76494855819703458 190914915193130658) (.w4 219349668707903382 486360419631571670 254245595325213465 126173493078200982))) (.seq (.seq (.w4 403708000173756066 356564253009065122 233560980982539634 219343724473160942) (.w4 225817013357579806 29353925325592806 388233688386449478 131803000820666518)) (.seq (.w4 232998031256522406 158544661339508690 401316639779917414 224270060481087782) (.seq (.w4 45812189454574063 72608606136778 161782255066354994 401316639743615470) (.w4 210195396817520934 163754959308526010 142501674265022954 191060716222092586))))) (.seq (.seq (.seq (.w4 356603904226430338 160516382126052321 376410562594680346 191056060477671310) (.w4 363736040867038486 68088870488052242 484489699238285973 251149739578430434)) (.seq (.w4 159669835339076022 193307783083505099 39069043713323126 223286830812437974) (.w4 142503834605390318 774535193235942 167412209679008422 15734258571091002))) (.seq (.seq (.w4 193303243087620509 158684471317041970 254247677944870526 157275038764700310) (.w4 103376557958173174 127158835883611326 224272298230091730 190912642842788663)) (.seq (.w4 186829898574278726 233558734686860746 232996742508777426 224270124855396646) (.seq (.w4 190912642842801611 191054437234708070 108058050811468254 139695230863740477) (.w4 76213269352223382 259348097864634226 0 0))))))))
def a16 : List (Nat × Nat) := [(1883,40047760251845076497667339387664859182),(2890,41543202663663211610797600106133971083),(864,631421964255622873929101148224),(921,2620642488226042142795211241853302164783955998),(2122,37636165144214703078810442441980714170407591338001),(2182,699662751974778554873203748919125452513290),(2533,621518443941339831729908154432),(3442,23203959135118303751214504210602985660577108000817),(767,190086833234872810443786581019094751095754602035347515),(1842,468782922854769459336055739505231629815485973032532912346012705633265334377381919)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 161221903360007369 376415084075126302 161363444054427686 70018298646565350) (.w4 484493771131650050 232995849137755106 220894220561714175 161364612344393758)) (.seq (.w4 250842616165243358 80155108642980294 307554511126071518 73435610740885158) (.w4 214697278442120065 239050464614361334 251148799063437582 433404391951640130))) (.seq (.seq (.w4 363736040825238986 162767773779034786 191055021095456722 484526502885136862) (.w4 352765260212280129 139404642012313042 131945426231429262 233275542053661906)) (.seq (.w4 142503534027676126 484530832184121434 311276906744193677 177121438460218321) (.w4 183604154647521078 462116553353930206 356700991945119026 159533345699201722)))) (.seq (.seq (.seq (.w4 39064151338845218 179088546301285566 294887626135245286 266920524730140410) (.w4 633342332307258 470703932204450526 311240957698193046 132927453288665490)) (.seq (.w4 254242365204010174 138986106069129334 286338917818503986 139404431729960594) (.w4 145738271349477070 76211692962253098 76636499751541814 466629524632580374))) (.seq (.seq (.w4 121673389433370058 190635621833969182 188524993464312534 142501674297792990) (.w4 2330472117541094 161782551518717090 219344300220686126 1619930819138022)) (.seq (.w4 4022410006730982 189932226621145154 76633905434664750 330000915645150158) (.seq (.w4 471133223045508445 167422143909660914 76633905398614386 224271877518209998) (.w4 190770754280928823 108728156100563514 398357488857453482 384142980914675890)))))) (.seq (.seq (.seq (.seq (.w4 170082420788111618 158684428049519854 76352421960562414 76633905402419754) (.w4 2326981481149390 183568142579728498 170087007803745750 16396430788329502)) (.seq (.w4 230190582563410334 373165461113339946 161228908635953098 76212049544419682) (.w4 2326981273007226 345018075313804258 25121845683493226 415210847169873594))) (.seq (.seq (.w4 150204321204078626 190915146870885698 278877163771856930 28786569642325674) (.w4 45812189208052538 478718891217977346 4022604253440258 228914990305977934)) (.seq (.w4 235536627312955274 471131148502243882 150804700705790174 189930208105400438) (.seq (.w4 76633905456945242 466617498503679830 472708883248001322 158684428220445989) (.w4 334998909815297882 478723460933813446 138982597064209102 218789665263784466))))) (.seq (.seq (.seq (.w4 278600572080829438 281691011540128406 485910672033387798 92679654458460390) (.w4 76916909419204478 126173492696254598 150945558459385998 119420343888056534)) (.seq (.w4 219344377235967734 219212152378169438 470805956116287894 77056101048846830) (.w4 224271885812829674 16397813969882703 161501376755479510 495480877174297314))) (.seq (.seq (.w4 455790676442953470 292256003975747662 119426451645734498 219485037483200246) (.w4 125753238815052338 132094543270449202 219344076905318542 71374983764198)) (.seq (.w4 160376864458873454 482661946204792967 151367770855377014 373981957151987806) (.seq (.w4 167412115043591958 161500264498279662 410464799789626010 88879651783128358) (.w4 469010022923442254 310120052993635326 219344299980036718 119419871453321310))))))) (.seq (.seq (.seq (.seq (.seq (.w4 155451039317954462 151085616271825126 130965980730036242 495928468514476574) (.w4 128577188327001661 144752919923591286 163190896830779390 235806162508885287)) (.seq (.w4 219346073811891342 365358033343750 57350545840342614 167413738749765594) (.w4 162774095998158350 76494653030373606 297604058977870742 230747614052031022))) (.seq (.seq (.w4 210337006421612942 6971412878006110 353482300392898 212872432941074006) (.w4 172900117073826354 163753176762881286 147991170785024258 366696025065981454)) (.seq (.w4 320509339438879250 297604058636561742 230184664098609710 160799003765452226) (.w4 219486948971452570 51861977472243802 57069062315509222 163895301540882394)))) (.seq (.seq (.seq (.w4 189367567074924446 225255347463067542 54540293069805842 162774095957529910) (.w4 320500865468413486 479707437852208462 408110376038506762 408068680350242649)) (.seq (.w4 172900520776644142 473377304660748470 189368984493037790 224270296970237846) (.w4 405112991304300079 80152724871525670 131673413376353350 76211894798847242))) (.seq (.seq (.w4 150802570384836734 186833635170259138 167422135315931786 119419871453319658) (.w4 221595919337853746 219486948971452970 442836990539536474 358952705659830470)) (.seq (.w4 224271684045312530 77339873673262639 415683305294862594 134761147044138634) (.seq (.w4 189366583562931522 151202140883326870 225685918068312198 163893772773953070) (.w4 119422242298990326 482638925960123186 150802570338317810 225714591184654542)))))) (.seq (.seq (.seq (.seq (.w4 186838188002060081 421722093623615839 476749545753084694 333768125686690458) (.w4 96488027430521950 158545889662669214 85929185290826086 117027583486796454)) (.seq (.w4 235668130523318846 218641484289350130 407929953106466898 468318305917940806) (.w4 225681481366182094 219352889921050738 119419871453321310 155448848860255026))) (.seq (.seq (.w4 158692935489657062 119428212212695162 154041817538538831 221603628756308102) (.w4 163048763712418774 219486807209089594 167412170959293930 193309436607139466)) (.seq (.w4 80164957018855786 163751712130929126 150805220393165422 143664635430113014) (.seq (.w4 476749090387601797 410466350138208922 88882546725041446 219486806879836234) (.w4 189932226479854230 426373503674325222 136308816722726898 61859956896633878))))) (.seq (.seq (.seq (.w4 53135765749574026 212724921955190258 228639803161915286 6685033186788794) (.w4 478718697992560366 218779228262304406 163892002933383790 193307868842232374)) (.seq (.w4 228772783944571242 161217239351366934 224270464187043742 385133074385408090) (.w4 158684428406816890 119425223033686578 150803025631449650 228632046456213998))) (.seq (.seq (.w4 490124099468989814 134760438070184166 186797476981969714 191062747733758054) (.w4 6690006474096642 16829775667997066 294789279073763450 193309432295135590)) (.seq (.w4 224270296734701930 360923129623390603 212731691230767434 437378782738192290) (.seq (.w4 179089620042849209 210486260614765246 25267488236574070 54541606489392830) (.w4 437347446887878758 211452025439730 10584066 0))))))))
def a17 : List (Nat × Nat) := [(1842,370264437752252213276663237155917358424078),(2211,85736747369538452644726870553313624076),(2396,72544220078933730547793984),(1995,5731920397884200330640555643782476632797954065),(2344,3150991191098604311522322610203962769116227009651765551108),(3469,22016500213327151928473603377795313209574962036752),(16,14245959427149945471845174375446739347016648269430715004017757279412690948),(520,63144901614969640478952120254590197764),(3358,102855987874992997807697295948088174829196462795244071712909828100),(915,2022244889308405915),(2593,2068959302273406032647562016800773),(1691,2292460866950635675),(3523,42041724016742935188973343343977308236),(2889,1569455793199172373891996616977642470923019203920148398152),(3467,344405803084283660064760586232309626404869),(1603,279841414422731),(2076,2821372338700298256159830783141134785101135884),(848,404099359536817671971944307570676950136794664395145244),(2658,25612144545151053365591006526948391133878068455603856948658241),(80,1313979656584603232096476802116065996651955272057568768041242657222166831756224598055714631914837260178077151650686025733)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 6685239046635841 163888992376269506 210479895517667514 158545889709069686) (.w4 47116871582419422 160511313840647917 306458683365463010 294776106174578870)) (.seq (.w4 228915424143546726 47117150677045910 177121786675663969 409902777511774770) (.w4 122934958848551766 186833557755200314 159247592758776802 157555753731429398))) (.seq (.seq (.w4 163198632015103290 210760812082174042 490124099468989814 134760438070184166) (.w4 130961341982904814 149395736623254510 172898717152512134 108729627951601894)) (.seq (.w4 273255455295616142 277187291535844958 21464234374135978 211705794461890) (.w4 346860440133763074 186834008718256982 118720492146332642 150670062085803346)))) (.seq (.seq (.seq (.w4 158543492947976842 219344355769002378 99152367380144314 494485767529630546) (.w4 210479895509152042 228915424145774438 161217239351366934 161501544380567454)) (.seq (.w4 94790695030298726 224279479269396742 41167925444785771 160516759971636866) (.w4 288024280141730786 94801655916333618 470839610268387902 220329518187492350))) (.seq (.seq (.w4 231166133052708214 443539896524937638 220610812627063830 129976866558517514) (.w4 17527093672481182 130961341794947810 360642001408071910 164174972596192414)) (.seq (.w4 179093314143166459 71707092884980750 228774617778432010 37511383396325282) (.seq (.w4 359233978773080082 193309432312041974 151086368083515754 147567403648103574) (.w4 352198360639498 473381505207174554 172905356942184950 219344355621274098)))))) (.seq (.seq (.seq (.seq (.w4 442845597682833510 193309432312043614 231027641765796202 157274278697054526) (.w4 189925371809175678 224269154218480278 38211115289575575 487457676351050158)) (.seq (.w4 180927123103625258 5282764681052282 161362262965292682 210063730329983070) (.w4 153341822583412966 468316441536567850 224269880076997150 135891234530434639))) (.seq (.seq (.w4 135924073552746650 356427685796840497 88880566633038914 93804403032002962) (.w4 212737742645305954 179062721857001378 92962387739357046 167420271358314974)) (.seq (.w4 634472201357907 384706244726294438 210620074844952930 38362707141924766) (.seq (.w4 92959986627973938 41307150912133026 161930387163681430 159671957025915966) (.w4 158262018131301346 158689857112967518 167409680081029750 476748377116443798))))) (.seq (.seq (.seq (.w4 186831367409315658 467192341407010642 85079739546669318 76779431910513202) (.w4 158544927859354954 219346357223100978 164034351092273054 219493627665256722)) (.seq (.w4 224270112271832326 493639083771997515 167412763966640150 407942219333173386) (.w4 426932949935395358 443543275566373094 186829151087170582 220610009468965526))) (.seq (.seq (.w4 426932949954669898 478695832513877842 426235911127892090 144614974312751062) (.w4 76223727470448906 482674135320299662 161369044974513482 189366583606319194)) (.seq (.w4 224269880098762598 130960646381022539 152916390130157686 478728747864621194) (.seq (.w4 437486801279464590 442835199741728990 140673817816928798 140709148411237638) (.w4 79871679445938869 128577188704892490 144752919923591286 224270155000256602))))))) (.seq (.seq (.seq (.seq (.seq (.w4 127721708501775859 358250551932946558 215260000727803702 190771853818139838) (.w4 144054416589004794 42436680020342258 140667267965457430 228632858264410526)) (.seq (.w4 212731411854856682 366693194635221214 57069062333203906 212872432758368218) (.w4 426932949926351390 12600185333061862 134761421753876766 127721708501668346))) (.seq (.seq (.w4 473377304850665362 442837201020983518 358952705659830642 130962729265730066) (.w4 12638034007889158 441569146392483005 415709135238671910 441603892607003297)) (.seq (.w4 339001929767789985 338972960436196065 441569146400216034 190771248569462310) (.w4 289571636631770422 153760432737291842 76211693001969986 475355584033142162)))) (.seq (.seq (.seq (.w4 223998159046382058 45260616825116766 358952705659830642 130962729265730066) (.w4 224268518838965510 307445886129059211 161922592928773678 81417021838398702)) (.seq (.w4 109156639043946718 221602366083371394 219346073811891342 57069062277640490) (.w4 212872432758368218 426932949926351390 147431080444926182 76222645158090038))) (.seq (.seq (.w4 319411609074603198 155448823090460042 228915424402017838 161790269548997954) (.w4 158545704963877142 188521235175774298 33708807186127078 15843462393307358)) (.seq (.w4 435654220531312694 476754072226308382 110413535466426294 163191944745393782) (.seq (.w4 228632849609332826 10064399211762154 188524851596310062 23574356094953750) (.w4 57069062333203850 57350545879400698 186795380980656714 128290512273354790)))))) (.seq (.seq (.seq (.seq (.w4 454795528054706370 159671609163583994 6135122697982422 4292981151705414) (.w4 13018430321005206 488007251757040050 193304608903993182 228914449334610506)) (.seq (.w4 139827661963336034 188522609593487770 436191955594453178 159672085935489110) (.w4 282116741867836386 90709733290222462 214285146257557638 219343642803376630))) (.seq (.seq (.w4 258330778929271270 158405839334216222 27801118480111846 159679958887243118) (.w4 276771371193802902 161219631343276494 370075021929288942 403678748116980254)) (.seq (.w4 487024430360235690 147999442778132350 127725964519215666 324623336357992678) (.seq (.w4 474921006072664270 161221486743062758 139583248324038190 76494916000230609) (.w4 167421186144810702 186833274412801722 233280270493364950 139827675040257302))))) (.seq (.seq (.seq (.w4 224270940953057370 319690008936877959 141667394297603082 219344355856954450) (.w4 344997881456038210 43418002983693886 476762881204225770 191056605936946202)) (.seq (.w4 223717199557107538 76776979335809150 77196872576075906 228916506691711950) (.w4 128427560642876694 155454303472650494 76213763175290094 224270155028181270))) (.seq (.seq (.w4 9933639083795319 376866790916817350 158693164278031949 297599124066734462) (.w4 76775192709900758 228916506529826946 126600511378232598 442844747145218174)) (.seq (.w4 179061480619710686 138136183501960802 489878856695089302 228920053926013477) (.seq (.w4 48906447177689639 12744952574975582 10484945205534874 212876642004185638) (.w4 160371560212671014 1111 0 0))))))))
def a18 : List (Nat × Nat) := [(3482,3310381953325610368794167950170577040115467683767886815260),(2046,19184398498096799007692408403625038640941198704433430998294587),(1939,2843689419446627950793304676729980274540404870),(965,23295503717300297945290636537252073653733941698565),(660,1348096486256952088175539051168457830099842397323269456306849467072528),(2733,14251023755835417731720424481018978608064458104837),(2408,6490846480833710754190716637011993),(3426,23112682204079189259048900721820178367855846481925),(991,626470506329936272985983000715),(993,344405803084283661576176308831757854572575),(3518,380176041543686228376540022866162213656085921658568776),(2269,23112682204079189259068716831421722570611292110877),(3480,64306536342479835569856533186503835692),(2697,195617498454259645121529257988),(277,92730622356103789770973346559346818973737007588044774538534181758196059873292)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 76775068155839573 442844884947634306 476612338467805406 39095633662251670) (.w4 158682006060212489 117598645189450282 106904645954380690 159532778623274010)) (.seq (.w4 458736537755683702 117598645261666758 77901509193573266 406242468923907122) (.w4 297604058698945250 15974239667814698 76495933932245406 406527435846387834))) (.seq (.seq (.w4 426932950008673358 76775192642786582 224278702243383426 120967180630262251) (.w4 70757671406959 62286868058931478 191056966923126298 237499521823740374)) (.seq (.w4 314059066366954982 120978420889878666 228916506426805518 188530894611617886) (.w4 102540542858661135 478725814682981686 159388540735393074 186841413251184366)))) (.seq (.seq (.seq (.w4 235672056219766030 189369276790280690 104786179165728614 320401367120416234) (.w4 78041624031594662 170083954283712898 162767739348654642 442844747145218174)) (.seq (.w4 480691234470562322 77940228413135002 6697918068626729 373318525156144878) (.w4 10205802304965254 379641704929755782 372898215809197646 158400908992260686))) (.seq (.seq (.w4 233695134311449666 228775979450701966 167414228606845054 233278183404934406) (.w4 455651930661165286 426932950010368530 186835778434962710 221210991508783602)) (.seq (.w4 314204704187297673 37648663312148146 41320194580611446 428172366806323606) (.seq (.w4 414269058743470166 44967145850220726 353743679134826858 41307318464223074) (.w4 167407777157812630 22729416173858303 6945064139424550 473100640126173194)))))) (.seq (.seq (.seq (.seq (.w4 17522682883027454 242707697152013578 450294561143862318 161356065149224086) (.w4 134065880924395750 297597173868595490 11483533916186486 44967146130571614)) (.seq (.w4 214983065435570538 357273416421539842 158401303917959890 17522682883015746) (.w4 2186235435356650 229338731841126486 180922978765059306 224270966777132078))) (.seq (.seq (.w4 270710498429151147 399625470473348954 466910183470989314 38352226587453354) (.w4 161356065149227394 2186235435358698 476614503176405078 189368988734271998)) (.seq (.w4 477568386418807830 27100228277962510 353216009283418 162777270154231810) (.seq (.w4 3040401118275498 477747146116628542 28363416450172054 219485037286462486) (.w4 78566770670769414 457337203829715622 76774711672243350 219487236728491854))))) (.seq (.seq (.seq (.w4 242011178017200358 53417666014289422 158400247196747142 190882604868243842) (.w4 190642566954421986 127024081222439134 440164377478531362 161929030276191494)) (.seq (.w4 151927495632814086 191064573211911366 72101830797514 271000923933448926) (.w4 98735124545476606 76776369499867782 433836624836497230 414269878918908194))) (.seq (.seq (.w4 210057124692174610 161781619074471758 38355799600992730 17527338507112834) (.w4 189368988800979434 433830610375514342 395407439157332258 279447389596885514)) (.seq (.w4 7108770389891022 492600550565986 44967012698882050 127724070458691970) (.seq (.w4 79038421431563346 219351695838349446 45570606102680838 239329998425625569) (.w4 157274678108041330 469294122489417262 403709511950600390 239366127567968346))))))) (.seq (.seq (.seq (.seq (.seq (.w4 49761519067934637 193302942743338374 180918168377305878 218085977847575846) (.w4 157279067563954578 162769599428370618 45536839028913178 293479503927378418)) (.seq (.w4 478731810538719242 235390607050740758 157558132993759298 218086054975575414) (.w4 161356065270334734 469303536737786346 219351695838480526 45570606102680838))) (.seq (.seq (.w4 103516939137001161 179102376246456218 39900304335909514 471264386907440194) (.w4 131662246518264338 131943738367609770 224272306806795474 191055480909247115)) (.seq (.w4 42152168574099722 432176486834570390 160377671976824029 127724105079523622) (.seq (.w4 76775068441326674 233279081031470758 432135846566140134 455222709845689126) (.w4 348233623884992898 227932890301138702 6686403212280590 787488876213514))))) (.seq (.seq (.seq (.w4 23857515091001346 161782667191330914 321065924193485606 190775496015685074) (.w4 74806985208829226 134058284173964802 133353449820459514 279448523164944518)) (.seq (.w4 442835345474522898 233420243361927574 180918906893045274 455215472831303810) (.w4 258332616095275238 389074685695962190 438327034579200790 189367214778430758))) (.seq (.seq (.w4 387779908775129738 345022932972807702 3038614377926618 254810688165055898) (.w4 98731709857996522 76774711642491526 157276653773861086 135745845589390302)) (.seq (.w4 160805523477563902 161356065269682582 127020520510003690 186834536998573318) (.seq (.w4 424154449985208382 471685890695961681 470007099931429734 224269493603342826) (.w4 774896083842143 23714994964866602 161782542574366834 76776368712028690)))))) (.seq (.seq (.seq (.seq (.w4 466628519389109358 190914494349652082 160512323129906146 158413557408280342) (.w4 189366166806401410 2187132807086886 102818099741045386 179094280180151390)) (.seq (.w4 160797478893323382 260695408639151642 276343884853222974 285778480699084514) (.w4 133349588472247958 364870062563328002 179090792694743126 103515560593536242))) (.seq (.seq (.w4 162767245749981614 219344299798114602 189366166940751966 42297445807240286) (.w4 42158632603027966 2187133033583062 157710247942357798 98735123485137126)) (.seq (.w4 82265268935658118 90016018823853022 160653129577471030 180918108026777366) (.seq (.w4 17526629958619610 455221185168218602 122238283603220710 193280699989298962) (.w4 456213511795452750 158404950228021490 82415691520086402 98730240743781422))))) (.seq (.seq (.seq (.w4 233427381709637766 440902210851903582 449776437781410285 441005723749784285) (.w4 106051515466449746 278454023568035782 89865029064924234 186830186589131162)) (.seq (.w4 129411013295157490 137865802425764038 160806923924343078 161356065269682582) (.w4 127020520510003690 224265254442578570 404704569975419123 440160843581960846))) (.seq (.seq (.w4 162777729538916414 17526629958627626 127864807944427666 440198523310377466) (.w4 158407037916093913 776372665024602 163615376846817386 329260226797317170)) (.seq (.w4 293794156394646678 153770487599800278 233420243493130802 224694252789105730) (.seq (.w4 47759666099458614 361063497445607062 12737144275664910 161219626946078402) (.w4 474254504776335735 0 0 0))))))))
def a19 : List (Nat × Nat) := [(277,2620642488059787179270924077452955503672385565),(3381,12369378724203271388116738548147762942987255218183119885085298972976791616),(625,67798822413364760736330038118131499032),(122,335270672361449256864669160912587171593687088861814813),(859,9086997404117525939644168267890752),(553,404097440992522474766493119960906207298440859348041745),(1571,304928727820490065664562063588868430880797),(3199,2542566722384863129652671875314732024769642500),(3070,37222805959840381596991716376900526127),(3234,37222805959838866602704358766297718801),(15,37222582835994207866506876408310243345),(3013,311325975591231195453569370802017845653446748305211424),(3195,37221588846871369867005298652444098589),(3132,38884462649027633353856661275155865617),(3127,2620642490219924718617813641312945809068892177),(3188,198093680321563444412766363655),(93,20771013049097319670369426879950192651),(3369,63416423539568065385771258378791466513613643379279197116716381044176388123523181023690763)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 439739803988333865 191055949103173390 37236084723098170 17526629958615086) (.w4 151227368305661846 76633905456943126 77196872583679830 466617489913482922)) (.seq (.w4 153770486526095658 157567688412731622 395582707933458642 426087644428833761) (.w4 76776721698992138 426131444917012610 186833914240632045 179100430549326434))) (.seq (.seq (.w4 164175006955680690 7676667976421850 12152819385565546 432710411111438274) (.w4 426118697031373206 426087438681183541 349105166197526470 107456278699901290)) (.seq (.w4 442844747145480326 186842852201377615 154893582760744238 270151074408895034) (.w4 426087618663220038 76778126121046038 211321674606388930 466629486136989554)))) (.seq (.seq (.seq (.w4 193313469536870666 157562565768328846 17526629958627626 163198571736012694) (.w4 426124774440108394 161791764204033213 76494027255520438 6127009482477586)) (.seq (.w4 17526630085634774 161221916331545066 426082950417285210 28364125216379322) (.w4 224829024725176226 453391472228276454 392592925489173806 101972000586801050))) (.seq (.seq (.w4 76212556272437418 484913354808821894 442837355676251086 440860717143363990) (.w4 177123001777459742 28364125216375622 258641206302543778 160657497678615861)) (.seq (.w4 358259966267043610 107458001099361238 76211692854775822 469579626065890142) (.seq (.w4 258618529146156474 17526629963730850 3171513590421990 179093326969372862) (.w4 29497150506599226 142087948631737962 414443562891154454 164172563165025581)))))) (.seq (.seq (.seq (.seq (.w4 160657497682281714 107458000933562310 76211692854775822 469579626065890142) (.w4 160805974739203514 212450362092884354 142079474706878950 186804765541471254)) (.seq (.w4 127874029510406370 144750841524457974 385832011307622266 233277311275835578) (.w4 180922377200409066 52988053071538118 414407360622825878 29067756718724010))) (.seq (.seq (.w4 44978630691717926 440860278916055258 6098672306815474 234260781339586762) (.w4 287466243661697518 86634835705797490 144892136994966354 76211684356983042)) (.seq (.w4 76633883910408326 224839912735061462 12037885278755050 190911629216523970) (.w4 179093859280825858 28359490841809942 157701190100259258 6698484684882418)))) (.seq (.seq (.seq (.w4 426084118249668826 158409636120133851 270291343817745127 161219627074527922) (.w4 42304175194871954 153760432817640750 121956809917017602 158259604432952374)) (.seq (.w4 337005852673774738 108300841089962922 160800124839858746 44965664188731798) (.w4 398081687532537798 94791120200335722 76633905439771382 314350694589871054))) (.seq (.seq (.w4 345018131143137210 3171406005082998 432662261173655446 42304442348408106) (.w4 141939278320440630 314337216983538654 76637264050064298 478169960182131762)) (.seq (.w4 345024470515004366 7677741525834714 6685419433307982 17526629958627626) (.seq (.w4 224278641682225046 180929025837543247 12178128644413298 638247184966102) (.w4 24564509275138074 179089340863949210 432702349457820970 161215327781990818))))))) (.seq (.seq (.seq (.seq (.seq (.w4 76216202567686034 76633905449076850 180896501358474190 42294362119670058) (.w4 449032038542676438 212448051332985730 463981252136605582 402443789550818273)) (.seq (.w4 439746353518553742 153761523589252466 447057642272134454 161215327781327254) (.w4 224694252985712730 76775312905670858 216115927918774402 359239433702549526))) (.seq (.seq (.w4 212449713382298102 305937450869633443 148554249445782401 256114859364521266) (.w4 477734106784666933 180922944100045242 424120197374611458 234123978250858706)) (.seq (.w4 361068505480630746 161788705981933134 158547264083002770 191020099723792146) (.w4 350662031895105810 251008929160171962 59608144018480122 163902448208517138)))) (.seq (.seq (.seq (.w4 135749122502760638 484917495236592114 224412679166169474 361064347876399342) (.w4 94791120200338346 76633905439771382 345027288226935758 231731337848625522)) (.seq (.w4 212163295002175458 439736190690361770 337700310008533374 186829327618482746) (.w4 229201528942698998 469997779763800034 17526629958628630 440866657134121450))) (.seq (.seq (.w4 58759432578859054 363702777562728190 469865585063694838 186832896446241262) (.w4 469894133493740606 54823077900787037 363740305902866934 51581739183968630)) (.seq (.w4 470561571312964114 438011823521995230 161783208648710062 51594671638132250) (.seq (.w4 161369869594465302 162769732134962502 186834794788624474 1660509735564350) (.w4 32440985379874933 253538982556926898 183597519057519738 140252137809713974)))))) (.seq (.seq (.seq (.seq (.w4 167410448732589338 210620083215078702 164172532880705670 193307937513740262) (.w4 447205316020866726 10070588436064634 214418500773807638 43419394352293986)) (.seq (.w4 337292030408073950 161361231969981738 26811202496305638 188520071160857470) (.w4 470561571398816274 31496857202661854 54819350052680101 161356490364487382))) (.seq (.seq (.w4 42896594044912042 167415001333047493 28652810512079326 28680101547933814) (.w4 179093313713678809 81559812314564794 42726160741110422 470562902784676302)) (.seq (.w4 90707723015622174 161790063101020294 233279080807082082 377007391109878166) (.seq (.w4 74665895600526637 353186132634047034 300409011510254638 27949166998789850) (.w4 179094271514182790 457475772341622066 161359226356966610 157280970101561834))))) (.seq (.seq (.seq (.w4 85079842609368630 10067568840871802 167409679868566586 295201827612594742) (.w4 403709511950601822 233279080994247158 162764638647817478 277928199598315998)) (.seq (.w4 78607704989311277 277891872703064538 90707722988360054 403709511950602262) (.w4 233279080994247158 81565133507989910 371060167083231454 233005272346986062))) (.seq (.seq (.w4 160382700164585702 159680203651363682 16123610455283062 161364010987892730) (.w4 131662246280888746 254247111142083090 162064326779144462 131943738358309062)) (.seq (.w4 219350476095433938 56798900409014758 224279548134363666 355296683844608199) (.seq (.w4 128005545502126346 403709511950600722 441746635822930010 190640874498098369) (.w4 54831234132289914 191063632716301522 79882004565008582 411404558))))))))
def a20 : List (Nat × Nat) := [(2037,84415755007608313004662451831895195855),(2810,370264437650731218070880528710854955499537),(3027,702382853064828516140457441565366762577937),(2173,384641383133264941712527990128156105311661562760765457),(447,699659430852098508515601666115174748364817),(223,85407665650097407173540033513854025757),(203,10425438334302547186731914946125841),(3138,2495614327509593472072464423237902892669327036255476207060601517907334239288697701660806537791744892052152336)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 161360639499776265 214276732361049382 161790063100889214 371060167131605090) (.w4 233005272346986062 224270026122402278 158542105968024635 258328532835796179)) (.seq (.w4 161356404776441130 403709511950602262 188524984736618586 56798900383330954) (.w4 180918168022750518 214273133347930566 233005272346994786 259603394051676390))) (.seq (.seq (.w4 27936483791679078 179094271514182790 280705892079703346 186833545143595722) (.w4 191055480858019006 161361051583710418 214276732502088170 76776554185951374)) (.seq (.w4 219344313042669222 470557525680919814 10067564620356062 254242760344283234) (.w4 493365557254396134 455221159203377106 56798900409015354 363740975936255038)))) (.seq (.seq (.seq (.w4 439706209595101714 158409618951045618 237614426189140354 317154054036853202) (.w4 338686236753856470 452125007513978758 46940880994373954 345022353148679478)) (.seq (.w4 229198062961894638 62991045112173806 159527358289217542 224553511441601014) (.w4 76633905449077674 212168247361221582 189367103240484310 142079474947004510))) (.seq (.seq (.w4 294498796515727590 481118356168969522 76775506528639070 190923917503170690) (.w4 60175809053563110 481116569326526518 155872594654332386 159252712441712962)) (.seq (.w4 188527565937124590 19070696389029710 163189453938556930 158400140218938838) (.seq (.w4 219485892119826818 76776721666749486 82556051469568130 164040551756044518) (.w4 44695746962719750 367265580704010794 24285658564200378 44967622607045306)))))) (.seq (.seq (.seq (.seq (.w4 159391680243368650 164171502234437294 297597173959262907 160793927283446174) (.w4 776218766778039 331367204522627578 232711273367940278 160797582083822854)) (.seq (.w4 160371255038510194 76774776017324150 477746918771329154 334046258151397202) (.w4 347424747301572726 89163609316200934 17953111634678498 41311295423578610))) (.seq (.seq (.w4 161356752470221570 76633905438333418 466617498503679830 120093886096027946) (.w4 488151519854398538 163753176648846746 308005782424982718 395121930986266890)) (.seq (.w4 26812285016803130 25122429797990422 475492133905039986 163893669277542666) (.seq (.w4 94790269823291866 76633905426533250 76070938298489954 466617472733089294) (.w4 28512855958951830 255690610903684118 227931309803508757 148552153574712335))))) (.seq (.seq (.seq (.w4 264248233468990006 84200686814462 412723892480181294 411458599500458978) (.w4 38493784015438126 142642085334286994 395125491593188374 70866232564584794)) (.seq (.w4 163893484702861134 212450233347936014 359239429420549782 57497738703737334) (.w4 419856923691390866 179099352729452626 110271179046458282 190770951829787066))) (.seq (.seq (.w4 141938462311518210 59325831812681342 65796560428012090 484068929879347222) (.w4 77196872576087534 231590596279874510 358957447516857934 50881539439925614)) (.seq (.w4 224271666705930126 71707844393731683 391468932461659559 62031939969026062) (.seq (.w4 56939951646123993 470696532014335382 102823631310786934 470007529442193578) (.w4 422108650546600026 80855424702550430 261002570602451938 189925307285443378))))))) (.seq (.seq (.seq (.seq (.seq (.w4 189369323991402198 212309105003666374 163191614037235722 6685144682005290) (.w4 186831307216717190 42293494323512711 80305667490284330 432242462672751462)) (.seq (.w4 80305080282450794 224271885814009982 471263364630483463 162382721424626182) (.w4 469293495116183205 492271394129523794 180923794391511477 159398466404823474))) (.seq (.seq (.w4 167411118757852454 492233503807713986 189367992246801686 440873845756106982) (.w4 493083834402411758 102681950112386586 478723430775075494 189377312356504070)) (.seq (.w4 492271394102121662 492242742652248797 189367992302384422 301781314933298454) (.seq (.w4 188527450152603946 471263618106470570 76633905456945242 438368936297575374) (.w4 479711427790049941 432282958732925046 409480999145382154 76774651516620382))))) (.seq (.seq (.seq (.w4 76916918021590798 470007529442183298 219486807209096142 224270983969838342) (.w4 27662215938749807 254810743996100846 39907404131808850 161925204329828766)) (.seq (.w4 295351258252383026 133352719527381750 148552557278598114 297591929649826306) (.w4 432243025313468890 432317224018316158 76776652939146561 432289452755721286))) (.seq (.seq (.w4 233419822715963682 90146894806454030 43141693523597542 152494890740944950) (.w4 55244474328362658 70388461273530 229332547102769930 193317566979447154)) (.seq (.w4 26569722133549622 40755402096193145 342490430003447462 26533919372948294) (.seq (.w4 190633787758806694 163051563724638394 250729356846498950 157279939471805986) (.w4 25270785703785838 6840132703552118 15981493857353730 81562483391397974)))))) (.seq (.seq (.seq (.seq (.w4 180925224850755966 190915679554831494 161922571434137734 79028169335841098) (.w4 294779469114574982 135605507271626274 481254592495949078 3026343484231203)) (.seq (.w4 188482774699279126 190632508240634126 133645039650539670 134205691659356302) (.w4 259308914797519842 233420243371491446 219484015206277306 103526375042518986))) (.seq (.seq (.w4 6690809659330318 162774005625980398 172861669611082230 337279742709017974) (.w4 259316474087934154 406806582954112654 180928527557406990 167407446433006358)) (.seq (.w4 23725367556636674 467183059857640318 219485578527968802 233420243521966598) (.seq (.w4 135605507241742798 90148157469036670 109010488796092646 188527441391325482) (.w4 172908187267039650 144576183171486262 281413200190968062 440583815348326966))))) (.seq (.seq (.seq (.w4 281410361471992226 142642282867134222 217661364151300331 29210852157751986) (.w4 179090272854017134 313779137465882514 108170603609952742 41874511821866654)) (.seq (.w4 190643288572101026 117872480893608662 159530296076864370 438903372003092762) (.w4 19352935804768742 494554800915158 50454400354944414 212449138023409634))) (.seq (.seq (.w4 82443827985192846 159671609017172137 332641830649402338 116886897421526538) (.w4 153197422627981430 301816261951557570 135609566014939862 161228186975672554)) (.seq (.w4 50595142102751558 212449138023409634 154642159511476110 300828896102126613) (.seq (.w4 164034467211841998 15276964808298870 359233978773078346 212168247128824178) (.w4 161504455449350646 7339249308062 0 0))))))))
def a21 : List (Nat × Nat) := [(308,1272640746879408378232554340366),(1655,1272673393042346948627559342109),(3343,4868332963676596889649995323777041),(22,318541518020834396314141163325859559612433),(174,3163453943710591324302632810021317968057987216103216324620),(1965,2538052088565637380594455430445074293338739014650768588848),(2240,131651614494627304162685238976357412440881912776436717896532590603),(1816,23295180326544753482210453947095869240309547802669),(2307,50182900595860400222315108405730426887),(1080,1262775918168958376043896856751),(408,220512777734430555093042099022117581662222217375757077486208819231),(361,2341867222812634541190725571225599772068101272005205147658),(440,707837506704441874942945446585080364908591),(357,156565043851225763131768922),(353,5753897187455891274792576413664349500897443854),(26,747768376687504859625572089870),(1153,5172569106521449795039116407668794),(2144,1262775917984418876062690713787),(3419,5172569106521966493034260363575368),(3071,631424986570171927000819949707),(21,673482904434949618151719051272),(701,42373686167673601820669442792645820488),(1999,631424986791672480670271676591),(423,151404499288367675153770052894772247221506514249067618493821853703),(1098,347125237085599481206254065524503732617280),(2137,2843649942205230950041633304776734577600765983),(1708,1667533261486249292473932965632414137612717750734905507847)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 3308218111044785 492798255370902 212168758384461214 414158574990426207) (.w4 172899309496382005 167407343727219682 485760962334895610 216105164415244782)) (.seq (.w4 359233970182891802 212168247128824178 179067072587829750 76495156817363038) (.w4 372185564411139370 158682856019275626 135601435850382010 216105164415246522))) (.seq (.seq (.w4 297591929649834266 7114190415536486 229201962737795086 98733822942319990) (.w4 240771767218147818 172900847094674613 452265384613982414 180922394326138974)) (.seq (.w4 135607697684503226 161217543956664694 82264801057511422 356562022637834) (.w4 193309934944847258 161358543516538774 83957609683325430 76493176852647522)))) (.seq (.seq (.seq (.w4 190777858258440458 190632241709522482 142640590897361086 135605103521109014) (.w4 485758192104051062 297591929649830382 493244925682022 193309934944847262)) (.seq (.w4 161358543516538774 21785970577576438 172901830637596137 217800465307602218) (.w4 59191394887472098 438901155494037198 50595142121492966 359233978773080018))) (.seq (.seq (.w4 212168247128824178 369689041716318710 172896109708378457 179093395439815314) (.w4 130547461776547274 21755222860042178 13018572283648698 229201962737664010)) (.seq (.w4 297595318379022626 212448158755008698 90145374355136870 161782637126159922) (.seq (.w4 224269326045483134 90004997944412675 347841784351102050 22171057160389794) (.w4 161782637320941002 289955088081949110 234970318913081814 45400422154839522)))))) (.seq (.seq (.seq (.seq (.w4 774071379362554 25548795545714690 412584520653800158 22176683530977906) (.w4 179093859204531314 109989712434369838 164174972561854906 141937740903553906)) (.seq (.w4 135605103519011358 133352341934380950 444805644554406534 144894164555602158) (.w4 233568101961107590 224270111958185326 9647113181499331 70388114728982))) (.seq (.seq (.w4 25122425509970918 172906623922148066 160514715537050270 122526881025958650) (.w4 444803724745839094 144894164555602158 233568101961107590 179093378196125038)) (.seq (.w4 39912685589076198 479282803321410002 22031243160925478 179102964717256786) (.w4 444803995642828694 144894164555602158 233568101961107590 159530867314734446)))) (.seq (.seq (.seq (.w4 118331887497319722 9794456088160317 345024427381293134 16150913329345846) (.w4 503776066874333 14157318176047110 493411224880302 264246529341336542)) (.seq (.w4 161927283059262570 177120420515881826 483235774973809970 172898738266115366) (.w4 92256630262403534 16541845497515298 345029482758603154 479282386364214730))) (.seq (.seq (.w4 379784443978913686 161784217725375030 438896710470677798 76633905449079270) (.w4 90157048149783502 14151962546344426 412441739089484218 212457848449991854)) (.seq (.w4 164036017695037330 141939574566097398 161228186975678818 466617481323286550) (.seq (.w4 161358281774143982 109437907023272166 392320646049499982 254387779804532902) (.w4 234825509437113318 286622570347828526 112241580892691238 170089490653973626))))))) (.seq (.seq (.seq (.seq (.seq (.w4 477175296933434162 90012063014527738 190629798061870490 221596069679271874) (.w4 224420749400545426 156996239735068914 153336656894824142 76213831866321746)) (.seq (.w4 76494688324880498 224560237064816762 76776721716818106 481258969363843202) (.w4 132687111327648258 276624431809769857 29215001200624626 329268949879166254))) (.seq (.seq (.w4 152356523972301794 391189523439094042 132650604088200598 164034355603247578) (.w4 233417657981409434 76070938633244430 481256761724836078 144894035397906922)) (.seq (.w4 76633905456941702 466617498503680062 146338647765355010 164034819156029821) (.w4 395542713176338815 158400140020097526 268461769262707070 76777091076657386)))) (.seq (.seq (.seq (.w4 90146096200222850 142641582801883262 438896985386717658 148590447513506278) (.w4 62992097044660413 161219627242029554 122942886216303442 61018198972766414)) (.seq (.w4 163891096863052314 157561139545048554 438750578366290998 53411842187526310) (.w4 160796529674618194 131520679786251090 345019385230590022 358952770281871730))) (.seq (.seq (.w4 212163303776000366 439593555668439542 47962778267226598 316601326043728845) (.w4 439459625730651130 238484027105817058 485762203598921290 107466466424199402)) (.seq (.w4 153336656894824030 76070938275809450 131099300493986206 131524163038545266) (.seq (.w4 233568101961107590 180925796121383398 134342558123792614 190915400322452782) (.w4 375569234412775870 89161148273461314 438758201802823542 161368937145237666)))))) (.seq (.seq (.seq (.seq (.w4 76776915248952814 29913844208306306 2469969163388274 229201528942695062) (.w4 229061216667506582 161784217574647778 161228208241706582 72270493617033758)) (.seq (.w4 66791144911771878 186839648297229014 217374881351405694 330955665353811998) (.w4 65092473540905046 497522634458610 7118940505571350 71801122128082))) (.seq (.seq (.w4 345028907019470162 65524263946885486 353383519815282 161221276314841294) (.w4 76777576462882702 163192245680801922 439633838159233874 393015267068810261)) (.seq (.w4 161920106067863986 2465245012887686 229196899245568974 361063660945217534) (.w4 6825770332915090 161221276314828990 49047927524366222 158688646071265578)))) (.seq (.seq (.seq (.w4 361104054793740554 405539082169949929 94519463465651762 122936539226376322) (.w4 221604887175434198 233568686155438226 43852313168156902 29913199708678482)) (.seq (.w4 190914502951348563 164172550126638390 189938634600290542 76776914990346086) (.w4 77196872576075906 224267534965608106 179089147953984967 425383957075924158))) (.seq (.seq (.w4 224694253232009602 161227821871214778 76633905454977842 224729428974187470) (.w4 334712581440872409 119562099179717578 190923268766634978 163190024898287858)) (.seq (.w4 76775115397466598 442844747525195906 41741252020343602 332041777589195254) (.seq (.w4 258888553321398846 211147066246954 134339758813947886 259175156679250426) (.w4 345029383760849394 284928699538681290 29911696487682534 361104965647402354))))))))
def a22 : List (Nat × Nat) := [(2942,4888610422426859786456329098502190),(640,5172569112265102285239906095333448),(114,1761946722170470755299528976225371255082295302),(100,7934949356350707024361846041060802406805135152078404246921222),(1039,5172569112265102285239906497986632),(1055,23295180326545251942741070913690661061016341192721),(2634,318541518020834377573466394813048069267473),(3123,20463465136018913389525944996055419197239899455516),(1659,1563325061467900460347531844554134466015848306626479628318),(2644,344181486396500575872451092497),(3441,526794326819837645756273362661224512815169),(849,8356897505032050409157359555518492),(2565,231831012338827588028685766699193977584030343430193846522586018382013761399510463337455096429882323877892)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 89157746817700577 212457817954525450 484350404856056454 172900941856060366) (.w4 189938755102517546 134342558339542886 186834842025398386 61583893677025678)) (.seq (.w4 484359085091390642 466617481323286730 161782611654814034 161228186964137878) (.w4 370778189485114194 426932967396685294 38078369707563238 119557868770886715))) (.seq (.seq (.w4 411036459964891138 191056842161067154 82551335248535538 92256316695841254) (.w4 297597173849199638 16818677803059334 439595883938648478 442845331340342222)) (.seq (.w4 158404950541669654 288342773445243474 119980571039831345 254108663006696758) (.w4 16823651205718282 89450032240726430 288312042987399518 212448175884141938)))) (.seq (.seq (.seq (.w4 158405023556113686 153054824542351954 190919965981477054 179102045627290814) (.w4 233426639004317030 79600078625115698 353993620525718 63971706220774810)) (.seq (.w4 163196415714592454 359233983068178222 212168247128824178 224279019705668086) (.w4 180919332143402547 296758985329253075 424959786275636406 241579800887504678))) (.seq (.seq (.w4 453249915631634498 294779469254693526 50172916958308634 15271561527755526) (.w4 50454400364118346 212449138023409634 424641869444224910 399241904225463378)) (.seq (.w4 444382684994934065 189505916602747006 89452188416811018 229201962737401858) (.seq (.w4 161784217725506934 189927991636070158 355152994389962598 285075742023292862) (.w4 212307966565483134 452647633098969630 399343308356258654 135615179689886114)))))) (.seq (.seq (.seq (.seq (.w4 227794923236692374 58195730989521222 45248646547441454 229201962737664010) (.w4 189931071037576382 212449138181746534 353428399688718222 186830396792178382)) (.seq (.w4 27234385654385154 229201962737795086 161789040955955526 426932967181850518) (.w4 55142709459628626 61331881788385085 161501870897694481 252141572174981834))) (.seq (.seq (.w4 22450930149961538 347143624687944098 426932967393012818 484353046339195366) (.w4 76775192637541290 59187112714766466 50595142121490126 366416525809756130)) (.seq (.w4 191064972596548086 449313512288262374 167420658138157470 158414867401476466) (.seq (.w4 442844747145480326 44966394198950078 485051755824088682 426932967181982070) (.w4 50595142121490126 366416525809756130 224279019848405494 159246922931538291))))) (.seq (.seq (.seq (.w4 213429898237121174 61010970424443518 224561486807632242 163190038041794806) (.w4 76775506542015058 227656401963911298 25122223980742290 72333745521918)) (.seq (.w4 189931719707276762 58900384806285158 229201962737795086 50637155616888718) (.w4 483264194771236261 148130306150834017 483227630678152498 327995234380885982))) (.seq (.seq (.w4 453250061319735066 105062341488612630 193176442803128454 148553526808516502) (.w4 148596632291315774 63970653952882033 64389538070333370 67776523108685750)) (.seq (.w4 161791574959270322 224553146103969262 161227821871214778 224267049617655874) (.seq (.w4 77056122508719599 148130306181236254 438896340869125426 224270107976865046) (.w4 63684334334021355 363887610262394806 40039903741543090 76787046756324322))))))) (.seq (.seq (.seq (.seq (.seq (.w4 345020278499249058 370221145477821390 193168681923458542 224553416658982806) (.w4 161227821871214778 25122223695139378 70018895522891006 375557989883648782)) (.seq (.w4 74393594688638698 131105157749643494 439595870750445206 122233027979718934) (.w4 222585419694147270 288314151944526010 161216929813169522 426932967131779614))) (.seq (.seq (.w4 64387605016942738 161781842760499202 23017642734422515 345029108943755186) (.w4 61585237902305678 243689695002428594 74391223716087590 426933650081911350)) (.seq (.w4 134335755999457874 167418261305724651 90146826048450766 189930074646320438) (.w4 164175048779083622 349670482610818350 81139953215677870 148410024461274366)))) (.seq (.seq (.seq (.w4 76638350812188618 161229033314006294 89020612668495218 433088588409933210) (.w4 161224025302962590 212449138084492554 118722771546773734 451984270047252582)) (.seq (.w4 413979324297578582 229197998717599934 403292354717226358 212448347581658378) (.w4 160799059601723878 163190948563719446 78568200953070378 180919538151000334))) (.seq (.seq (.w4 483936297041988478 350649778035428598 75089276298267950 191064169402536506) (.w4 157279063274103510 78784653311281642 160653129593725193 315079791117896951)) (.seq (.w4 183593258330686709 338971431567699954 44969190498317606 179094276098031618) (.seq (.w4 94797399645425934 131662263332047786 118725684702547622 193168681878491238) (.w4 453249915383781862 193307860293067478 81559803765266326 224278216654391786)))))) (.seq (.seq (.seq (.seq (.w4 303372255614242919 78753342963258338 191064169402538470 186830512734679634) (.w4 105065455094276822 332075757352225342 368106363448265914 177128495252051246)) (.seq (.w4 16541845730822302 33990128795455902 57209799754318258 138560539164870230) (.w4 76211684593437138 222442375863538194 471274071980050554 71019758826446))) (.seq (.seq (.w4 229197998819977262 193168681938000206 191064169402538470 158546482247053906) (.w4 313775516828775734 227966390944076318 190784094441381477 357126386924069238)) (.seq (.w4 336865681898808446 179090285756231118 212308975993817326 313788062627992854) (.seq (.w4 345022821198664222 67063408237025174 35678303054043366 328659520860260446) (.w4 422424922243535418 432984485029712346 422428461150962662 67073797887307566))))) (.seq (.seq (.seq (.w4 76220746640196862 219627630391398930 471274071980054706 90712267124585422) (.w4 193168681811775690 158405873959638294 186830512736383570 42157361461924250)) (.seq (.w4 224270107731239638 380629380137137463 79589538805651626 128003904787646954) (.w4 469584870237606418 479283859570101926 233278870381986990 158413072104102378))) (.seq (.seq (.w4 163194693551588722 403676197100392934 493222982655610530 136032396853840514) (.w4 297602379267377634 189932359489492338 160798411038076774 224270107731239638)) (.seq (.w4 56795022211450227 336855945030206202 38224176050677326 159532422206788578) (.seq (.w4 161219773217834134 106330464980345559 160102234345409494 38502093813946598) (.w4 64388764882116218 374995039912134330 8378464667714 0))))))))
def a23 : List (Nat × Nat) := [(270,792339658304644127420534136880),(159,10160583951731163093878558753010335971733847346930093200090238379912200199),(321,20463465126486853541941504024124610909543607107649),(435,3367717451213114568935880042336895301570658318),(359,2497981582822737108582271036835210999749894151),(3433,8681455680630268676504856183316618),(1052,84410622958804727829932985284593188936),(1055,347125237085582146116252317501750986211393),(954,37222826224913382946135134693866668097),(559,2497980221693269427309134072152787543277502522),(2238,125133231101939649327898769),(535,792318199317943647190194061337),(3001,25512103237739723129842272123099718324748951934389721839829024),(348,304929226280916674208722685606403158523951),(2229,304926234949909744477048393763008798916655),(755,4795234653868644818838820218419122550676176942),(1137,1084566651942075178538251894934),(1950,808883153141628093806205028216695483678790328641711269795391202246667)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 44657346740166265 164176106325486266 274514301596933962 160094547366970322) (.w4 177133168021539774 102532124468910294 76776979441586558 77338726730762370)) (.seq (.w4 111153133173278866 106891284287263889 190917281414064826 160513899457220158) (.w4 107883314556638306 29917971558632534 80856403802526910 102532124468912754))) (.seq (.seq (.w4 93522592982569342 471131182773122334 219352872749701478 223704744266642714) (.w4 131241635736787166 81703221030749550 76633905436625194 224270167877292394)) (.seq (.w4 188522876004241051 472395943379669434 70572815097610 495758331901192610) (.w4 476608030598179422 48910291011450026 157560456641843730 478439924272138854)))) (.seq (.seq (.seq (.w4 471131182718325398 442833013668911326 228916506350389374 153337326898320662) (.w4 78041559441934470 138136166321555922 180922828093720726 295627599516375270)) (.seq (.w4 76774625757957034 471413714280451586 141807908460901726 121530147795568926) (.w4 232432800475067714 223990410923284566 121568849693053362 185281944988495621))) (.seq (.seq (.w4 314764995669332434 278741043433900950 17527648131550122 167421907635996790) (.w4 471133412169298202 82125111272476606 219486807013135382 102813599502635494)) (.seq (.w4 190632636831305626 442309585763243286 487730153599603037 247642585259122894) (.seq (.w4 146862135439079098 156997090072006702 82828008583531434 76774625769490678) (.w4 475355399321627938 232442339869537366 159391903768189014 381448285349679578)))))) (.seq (.seq (.seq (.seq (.w4 81281008415212018 159540449577342326 162769740936589594 190632636812430186) (.w4 371736389331129622 109991456456770034 121540318278257670 219204434318529834)) (.seq (.w4 468025696988402194 112805626285067478 41741380725970066 219203476543702194) (.w4 102813599502637150 348221005169889178 44966222382564090 35546874096981138))) (.seq (.seq (.w4 153618149140804598 225395002825576614 318427430221845298 158544519539537498) (.w4 159390125651857790 407660546914847594 128707639672642090 76776979390335622)) (.seq (.w4 471402543063315806 219346211258709070 134938911195206570 420875465568626865) (.w4 468025696900317950 112813812275153990 348255509960789386 134902713075958526)))) (.seq (.seq (.seq (.w4 475624225278863714 109425946436899754 219484921454726198 189932222154215910) (.w4 140529519744848402 76352422127154286 105072941290035754 99164230078630534)) (.seq (.w4 223998090559555702 77338726720673882 180925134853834898 80717788299204694) (.w4 82866040743070002 115619289193850037 461413510010973762 121527690995641018))) (.seq (.seq (.w4 160514719862035250 492795500425057378 80715477395776574 158546302259508446) (.w4 159390172868974686 235677364754647914 94789904979008050 219213015964125318)) (.seq (.w4 77338726831560926 76352421865392274 232469990637777870 346149129123863889) (.seq (.w4 374995039876494450 159530837627700946 228770280166205006 219204434384982678) (.w4 35125927397005542 95071835002049842 160515948195027030 72243846611943))))))) (.seq (.seq (.seq (.seq (.seq (.w4 472400199455544630 183593125314891102 160795765483049426 368813117495251938) (.w4 228914633886598510 368844616841762070 366973024569468069 368807392478429394)) (.seq (.w4 273105127128109518 105064218134515542 76493176461269546 407658541105744022) (.w4 77196842454291094 82968583082554718 157558124473288978 223989509188294746))) (.seq (.seq (.w4 102531548940276242 224270026179023842 356981715273552255 278740193032213806) (.w4 490264871453135386 189938755012597034 224266920848201814 190636635464575395)) (.seq (.w4 191056842080715398 375000048209180002 334186026033027570 246795398946567186) (.w4 51444489258336550 361625369379145602 70375187359882 472395277423149266)))) (.seq (.seq (.seq (.w4 144610099376101730 219352868312518846 138136183501951238 77057805773244566) (.w4 345031467252254858 172896539381016934 219204434384982678 146582918855891174)) (.seq (.w4 253968608432827746 225252598656996658 143767740431937306 442837200969478278) (.w4 190631395641464966 257769215268329558 255969504759191826 365291574877291773))) (.seq (.seq (.w4 167408503007281958 102811198575809726 179096320404425570 422540273280292150) (.w4 186832561395796490 326452537910432406 180924924005260122 177126966252995570)) (.seq (.w4 119700431599642766 163189531079416938 391080985356866530 177123237984941169) (.seq (.w4 141800886054622230 167382021481109770 80718651452498946 257768563366236538) (.w4 53700730172681226 80897868628166 373176594008309770 219487141854910886)))))) (.seq (.seq (.seq (.seq (.w4 228916506492211686 144616043668638626 278314213792354846 163893407414029642) (.w4 102535125640255574 163046281152107542 138559255093385302 54575941259042330)) (.seq (.w4 225393435073262541 365287726849132686 104792574409649002 154887427903000130) (.w4 144616043777953966 278314213691560478 179093455562018122 225964050308503638))) (.seq (.seq (.w4 104783980040890006 415962193813016130 44976182411728906 41593118293176094) (.w4 186834846242640270 183604528386476862 164174972595933650 342347129668185378)) (.seq (.w4 144054416733571990 127443592023707650 127726166462371954 442835427199356446) (.seq (.w4 163191807326359466 144610468752067490 224270021831497950 345868985823301151) (.w4 158119940567662594 41591022427252002 149539282979461978 256217607807898158))))) (.seq (.seq (.seq (.w4 144054416805531502 163189423657127938 162767133760621474 242988382525394810) (.w4 223987576258499046 76776979721295158 77196872576075906 408776448078055550)) (.seq (.w4 39622437161994634 466630091451339874 128428423588552830 256254626157506858) (.w4 251721850680575229 97747024290716722 28371499547038910 180921659830114446))) (.seq (.seq (.w4 256219471778095102 219486806967649382 78041559522546226 162767507432081874) (.w4 17526123124429206 242988382965273838 126600511371809254 161370492095895774)) (.seq (.w4 138136183501951238 76352421819386006 179092334707684302 219203051604741698) (.seq (.w4 164180859887524070 141094011681443146 188518400583995582 442839438929114722) (.w4 142840470 0 0 0))))))))
def a24 : List (Nat × Nat) := [(892,319902647346474429344460728369350542164014),(863,2620642488059888628465909001533629619526762525),(296,554128746428966651698117526395836799608078913025417141127037137878460676589509982122282573871),(191,50347106768590654349646871869050454020),(1651,2620642488059888628466211749569441979974811720),(1119,1440713443932837380056820010477524664595998201154084667436),(3141,6496236389973854965995248475070311811745051933678456908879379855790411681644786335756),(850,14908624816534468607235098311674320505535521583960868651337429934496022557),(2331,89728021761869676738584141055340683421),(903,49328501632256839941137424294251032016267933745181),(1089,122137169183467486298708532546643215329016972511715855051057975657445707841565)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 128426838853488901 153375367496930274 153339290063020797 76633905443967506) (.w4 179092334707684302 224271877518200386 164173933213028615 103939031051476990)) (.seq (.w4 153340385048202082 466630091451335154 128289636169486998 442835427199490138) (.w4 219204103590711858 127160733927543326 71740030949606 10208658786561822))) (.seq (.seq (.w4 101404450910310798 104087847584475450 41312249269261622 149961615910437954) (.w4 186843397642588434 314490023392777238 102811877146431486 219344235567319906)) (.seq (.w4 179092760049293406 85923434396063830 223988125925444050 220891579077562898) (.w4 44934672835350046 22742056256079882 228920054080667938 406521526097875342)))) (.seq (.seq (.seq (.w4 101404450757481750 143771051805709622 190779851259064090 160515682137609406) (.w4 342351497712309486 492942130607491990 127160411891109730 141102846395226202)) (.seq (.w4 104784040299271138 223988125878782346 127198349279040018 275918828882961909) (.w4 150674013583387914 225254677425631322 219486807000814106 146864016629109298))) (.seq (.seq (.w4 220328504570089662 478688359270780554 44980726487133962 190774491172899546) (.w4 281131682216610622 88458491577307674 408777637847567086 76503265441417610)) (.seq (.w4 235953591369795706 223990406862810402 76633905402415634 167407777476981710) (.seq (.w4 162766871862120074 219204391260860714 330807706805442790 143383160443965418) (.w4 115480630467041421 138423207823347646 191055515086303002 90709870778985754)))))) (.seq (.seq (.seq (.seq (.w4 76779487745085306 471121081258814754 186829550870016974 104505142274363858) (.w4 492942130475116034 141102846395226202 98449070859686882 162769740860166158)) (.seq (.w4 189931947332407702 127160317352021614 6656554198833238 10216857813977098) (.w4 381615453105488678 466615668779726434 102811877180642494 476614211055061858))) (.seq (.seq (.w4 189930349612177770 127161249325059722 125333422958784810 223986412177131914) (.w4 90296676327723538 167410650848763182 155448552623903982 328134975539852238)) (.seq (.w4 102954057749302158 134763036470745366 172898472226917714 161221491116804562) (.w4 179092759789515050 128425764982954070 275883362218086590 89024289377029222)))) (.seq (.seq (.seq (.w4 219344897219440362 119981176413034590 167411208926467042 76775463578046090) (.w4 219212152662591618 60307801977624806 60730290349606622 58769045023436334)) (.seq (.w4 70375187350930 45705871627453714 437209874622526805 54963643804355998) (.w4 494483371140654198 221605939804313958 482661567915166802 219494417549954026))) (.seq (.seq (.w4 76633905410683922 215962945456518094 186831109765138142 103695188780324150) (.w4 35682358541887149 157849417757564050 290566123396467342 104783365989534182)) (.seq (.w4 119981176367286666 85959533648352226 60589329174439297 61856220025257986) (.seq (.w4 141094333715781626 189930705993140474 219204468705526942 306174416668624607) (.w4 345019840351119726 16818260906158786 186830409588618534 191056962707731346))))))) (.seq (.seq (.seq (.seq (.seq (.w4 488715865531683122 442835427431888250 145736476105052722 159248580587622590) (.w4 80857348616693398 161501733331210154 228775764617925270 219202604692609386)) (.seq (.w4 71185958672614 352056087976149742 180923742853989158 294780568593173350) (.w4 159249388056023414 172898472000824982 130961341928641506 219202604692609386))) (.seq (.seq (.w4 155448200602750575 442834473687922274 466583925828425814 129974985804027986) (.w4 172898472226918134 179092760049291750 88457430686570582 258886795706603750)) (.seq (.w4 334322025995894978 45679844083836306 433554896057336990 17528803508427106) (.w4 6687240482500643 62277629674849006 102251306474734374 161219653070296254)))) (.seq (.seq (.seq (.w4 190775130942935602 433583706818150898 41589287166346497 183597755161456518) (.w4 104367295354048978 190774774345576482 130963210302199094 153760432790116478)) (.seq (.w4 188523661860999738 470007155789739282 219485093187106402 466618340412034986) (.w4 141131360682848554 428062925635388673 84631479303608674 17383560313899166))) (.seq (.seq (.w4 257097019511741578 239466792822577777 322933907357243422 61157420309483926) (.w4 378696374164597258 41311974088580641 277328875481272790 190633929697334462)) (.seq (.w4 58336709126199382 215972552886519606 157288580967770702 163928909659838826) (.seq (.w4 384436675290012273 64955352543201366 634338805745274 61153718096045970) (.w4 228775773526497274 157285771932539234 469021971624693394 131384263063057434)))))) (.seq (.seq (.seq (.seq (.w4 159388390430151150 183598752020107690 219201835921909250 65241155799587046) (.w4 70447361471223842 50455920731553794 346004732232402038 67177526718564438)) (.seq (.w4 69462306427570126 346005105871759330 52988890634065806 427211388658025955) (.w4 426929604120228442 224270107988005366 454092528123424955 107315541195688922))) (.seq (.seq (.w4 469572964283779862 233277307256517218 108161624000109034 453709322190130014) (.w4 186834846245526681 395411055477722534 108161628245791190 40182844522536091)) (.seq (.w4 140388382853895358 469158865363210774 76494026903589058 23584041471904746) (.seq (.w4 352309759772626 370216742931596886 223707205248952626 102388956286235230) (.w4 212456752933442934 426932967201509862 439737583197032886 439776310916224298))))) (.seq (.seq (.seq (.w4 77630144671329801 34552095079208034 108169788761245978 481406422704556250) (.w4 38352174784124002 442831548940358098 160795082414559638 79741636346579310)) (.seq (.w4 102399551738681834 34170869480623106 141383883489872489 170093600652200874) (.w4 414697339669776518 234401527817385318 158413557477480978 81984399695090150))) (.seq (.seq (.w4 84939938422658194 99856256700844446 79741636346579946 102399551738681834) (.w4 348363477958724610 164175470808466390 456492727528135686 34134658487488126)) (.seq (.w4 144762776950475506 78182266887146474 102388956300118142 158413557406960642) (.seq (.w4 81984399626410474 44966562082526486 45007656081757330 355726068904044273) (.w4 227788424926664590 212482783646170 193309938932462098 14129046))))))))
def a25 : List (Nat × Nat) := [(1018,46225453313015925863097213815973937459236259184810),(912,89728021761866351639033703495383744540),(1002,735051954273209152626964288198564003545117),(3041,261355634966333680378766128272292190617629),(1826,36540038888989948365628279684314557485097312067613),(1557,27118550867709743772403820550026458680307629131932717510033437),(2458,56331147798125096258958402965264048157),(376,2810068140358363921834937081340878580458364957),(3223,98742226475555510897104545661957446579509497429090159152262127681),(319,212281840002149902314412702042642062634646106652739077534763974685),(107,189215772915388738048674277247575805632528)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 370209965278042985 158440061653293534 110552748190403689 190775268386478886) (.w4 35396562833183458 350191136830722506 392170833283190838 316040532091941310)) (.seq (.w4 126324950766921142 138701280959859822 76212624962686654 142651740697462910) (.seq (.w4 21463843607220286 216807974180150 160653107864470710 190629819197108754) (.w4 159533066471281126 193309938981605762 3449286235461526 224278216654394338)))) (.seq (.seq (.w4 139967759718318179 130959563866190814 38499027188553958 162909108265489598) (.w4 308574255861798194 139970267874664210 193313666936931018 137575131987915726)) (.seq (.w4 76213200453438438 159539457475947610 130959563866184042 130998261714720006) (.seq (.w4 186830233827488057 80577677842649906 109145918761797854 492478988345873670) (.w4 77196838159720486 221034958027688050 451702244375894246 466629064958609638))))) (.seq (.seq (.seq (.w4 80192170167179402 16827211970846293 85782485483098526 443538307397388850) (.w4 40045517183977962 160804492687246398 193316725114605942 91977744854489450)) (.seq (.w4 424220979887278830 163608694246935974 328975135408589446 345591401775570302) (.seq (.w4 45108132644074494 216043315855970 186830182269005458 16827211970851134) (.w4 219344244359629550 167412647642468826 210763384767584614 189932226479855522)))) (.seq (.seq (.w4 433832388688189670 380773613440022102 223988679943468174 193307740086409306) (.seq (.w4 419437700579531114 451279693650265150 219486609299158086 189930040374662518) (.w4 442835616138593094 239619830175209702 492935378789142342 193308405697286054))) (.seq (.w4 163189986505855350 80155404862167134 189967269093905686 160516760087893089) (.seq (.w4 170096006124479050 17945037212291890 70499888464370 210765184556936878) (.w4 76775192644228962 76915389003794562 219346353188582350 426932950241186294)))))) (.seq (.seq (.seq (.seq (.w4 431014159949994214 122943621561914678 297594695614272226 158682031385543166) (.w4 76775115319740534 108310526249076866 128390590326576098 92266339788754858)) (.seq (.w4 160656853187626054 481819720064644474 102260373583369406 177124874800139106) (.seq (.w4 76633905414212522 140955292739635970 179091759040894258 76070938578457862) (.w4 99191589361234894 170086144758453393 17945393452884234 161790660342383070)))) (.seq (.seq (.w4 160657544697685962 238343946704325374 481681267516843030 467183021275945078) (.w4 76775579550561298 76212461720897666 77338726755928178 281690990099237010)) (.seq (.w4 76352421865394666 189368988996023246 224268492820131686 16818261246646367) (.seq (.w4 122940018352392270 426932949935663974 243270024047071702 104640571371238290) (.w4 139403688540312886 426932949943521302 179091582947888134 99014424918725078))))) (.seq (.seq (.seq (.w4 160656741404842842 141796148500958170 190913428962882714 76070938281709482) (.w4 76633905414212522 179093563208184782 159538972010418666 183593262753812919)) (.seq (.w4 246369634259765498 160551755282715090 10351251564212501 473101104026943602) (.seq (.w4 365144425063327706 774071271237446 7388935034568710 17532380778528962) (.w4 157421621751911218 466617481323285418 228916506307146026 162768014192087530)))) (.seq (.seq (.w4 296617593806360474 4011334313252150 394425811372673090 65102043040920710) (.seq (.w4 56798372291740590 70375187349518 6685239009673418 29921261198583406) (.w4 162764397997267302 185284646724732271 423420478582228026 119984410569803862))) (.seq (.w4 312368348066815314 76775579203211754 161228307460196482 162768014174392794) (.seq (.w4 447866840617652122 377955801346026130 190915206950226006 162768508307842562) (.w4 105064823677587922 442844747145480326 228670211535606754 7516401341)))))))
def a26 : List (Nat × Nat) := [(251,207355571859815815455289849935857341799807236125438597108400046121),(24,179609784448456729320973817854399816680308492613181469),(994,82422034747998410273366912199453638801),(930,2687544722657950981713535100776430038665461825),(775,22016366368013934442229466893350086451161559736352),(1570,116972465301693593036325005),(1941,68792092573995282820142599281792262161),(699,27118514080332230273627900801799654365111428943553369647456288),(1117,175868340312675509581790690062242396788545497908772881),(1349,180358073353713225747643315627338035783117957652611137),(1002,89728021761866351639033726586738769964),(1001,1671621606382580143369937836181787321098788230106413502434888292630545),(1133,22016366368013933955412020207135502762205996515372),(1140,39097789441089546695638279975386993941363129032748),(347,21468303260824646415224964687700311794747158274065),(1624,96684642584120375391540185373826995124048462810074561596090753068),(1,1289980672363132492805870690315)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 49 then (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x27e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f848251049208a40f87e50f2f19e02a3c5420a7f14fa29dc53a0a7314e029b85368a6814c428b04ee05c80b62147828c048808f011d8224843208360c0418002f9058a0ab81348268048808e01178203027e024400b0014 else (if page < 2 then 0x286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f3 else 0x28f851eca3d147928f051dca3b147128e051bca37146d28d851aca35146928d0519ca33146528c85184a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a26944b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433)) else (if page < 4 then 0x297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486290a5210a41948229025200a3f947d else (if page < 5 then 0x29fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be else 0x2a8254fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a809500))) else (if page < 9 then (if page < 7 then 0x2b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac0557caaf155d2ab8556caad15592ab0555caaa95542aa65548aa895502a9e5538aa6954c2a945524aa415462a8a5510aa19542 else (if page < 8 then 0x2b90571cae315c52b88570cae115c12b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac39586 else 0x2c1a5830b05960a2c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc45784af015df2bbc5774aee15db2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a572cae515c9)) else (if page < 10 then 0x2c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245840b07960e else (if page < 11 then 0x2d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b289650 else 0x2da65b48b6896d02d9e5b30b6596ca2d905b1cb6316c52d885b0cb6116c12d805afcb5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b489690)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x2e3c5c74b8e171b2e345c64b8b97162e2a5c50b8997122e225c40b87170d2e185c2cb8517092e0c5c14b8217022e025c00b7f96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e12dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d4 else (if page < 14 then 0x2ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d44ba8174f2e9c5d34ba6174a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e785cecb9d17392e6e5cd8b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f else 0x2f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb29764)) else (if page < 16 then 0x2fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a4 else (if page < 17 then 0x3048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e4 else 0x30c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc131825))) else (if page < 21 then (if page < 19 then 0x314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a624cc4918913120623cc47188d3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc331865 else (if page < 20 then 0x31cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6 else 0x324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e7)) else (if page < 22 then 0x32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995a32b26560cab995632aa6550ca9995232a26540ca7994e329a652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc989930325e64b8c96192b325464a4c941927 else (if page < 23 then 0x335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065d8cba997432e665c8cb8997032de65b8cb6996c else 0x33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then 0x345c68b4d161a2b345468a4d141a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a0234026800cff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed else (if page < 26 then 0x34e069bcd371a6d34d869acd351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d347868ecd1d1a39346e68d8d1a1a33346468c4d181a2f else 0x35606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a9535286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a71)) else (if page < 28 then 0x35e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd35986b2cd651ac935906b1cd631ac535886b0cd611ac135806afcd5f1abd35786aecd5d1ab935706adcd5b1ab535686accd591ab1 else (if page < 29 then 0x36626cc0d979b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a36326c60d8b9b16362a6c50d899b1236226c40d879b0e361a6c30d859b0a36126c20d839b06360a6c10d819b0136006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af1 else 0x36e46dc4db81b6f36dc6db4db61b6b36d46da4db41b6736cc6d94db21b6336c46d84db01b5f36bc6d74dae1b5b36b46d64dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46368a6d10da19b4236826d00d9f9b3e367a6cf0d9d9b3a36726ce0d9b9b36366a6cd0d999b32))) else (if page < 33 then (if page < 31 then 0x376a6ed0dd99bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b99372e6e58dca9b9337246e44dc81b8f371c6e34dc61b8b37146e24dc41b87370c6e14dc21b8337046e04dc01b7f36fc6df4dbe1b7b36f46de4dbc1b7736ec6dd4dba1b73 else (if page < 32 then 0x37f06fdcdfb1bf537e86fccdf91bf037de6fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df09be037be6f78dee9bdc37b66f68dec9bd837ae6f58dea9bd437a46f44de81bce379a6f30de59bca37926f20de39bc6378a6f10de19bc237826f00ddf9bbe377a6ef0ddd9bba37726ee0ddb9bb6 else 0x387070dce1b1c35386870cce191c31386070bce171c2d385870ace151c293850709ce131c253848708ce111c213840707ce0f1c1d3838706ce0d1c193830705ce0b1c153828704ce091c113820703ce071c0d3818702ce051c093810701ce031c053808700ce011c0138006ffcdff1bfd37f86fecdfd1bf9)) else (if page < 34 then 0x38f071dce3b1c7538e871cce391c7138e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce311c6138c0717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c5538a8714ce291c5138a0713ce271c4d3898712ce251c493890711ce231c453888710ce211c41388070fce1f1c3d387870ece1d1c39 else (if page < 35 then 0x397072dce5b1cb5396872cce591cb1396072bce571cad395872ace551ca93950729ce531ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c993930725ce4b1c953928724ce491c913920723ce471c8d3918722ce451c893910721ce431c853908720ce411c81390071fce3f1c7d38f871ece3d1c79 else 0x39f073dce7b1cf539e873cce791cf139e073bce771ced39d873ace751ce939d0739ce731ce539c8738ce711ce139c0737ce6f1cdd39b8736ce6d1cd939b0735ce6b1cd539a8734ce691cd139a0733ce671ccd3998732ce651cc93990731ce631cc53988730ce611cc1398072fce5f1cbd397872ece5d1cb9)))) else (if page < 42 then (if page < 39 then (if page < 37 then 0x3a7074dce9b1d353a6874cce991d313a6074bce971d2d3a5874ace951d293a50749ce931d253a48748ce911d213a40747ce8f1d1d3a38746ce8d1d193a30745ce8b1d153a28744ce891d113a20743ce871d0d3a18742ce851d093a10741ce831d053a08740ce811d013a0073fce7f1cfd39f873ece7d1cf9 else (if page < 38 then 0x3af075dcebb1d753ae875cceb91d713ae075bceb71d6d3ad875aceb51d693ad0759ceb31d653ac8758ceb11d613ac0757ceaf1d5d3ab8756cead1d593ab0755ceab1d553aa8754cea91d513aa0753cea71d4d3a98752cea51d493a90751cea31d453a88750cea11d413a8074fce9f1d3d3a7874ece9d1d39 else 0x3b7076dcedb1db53b6876cced91db13b6076bced71dad3b5876aced51da93b50769ced31da53b48768ced11da13b40767cecf1d9d3b38766cecd1d993b30765cecb1d953b28764cec91d913b20763cec71d8d3b18762cec51d893b10761cec31d853b08760cec11d813b0075fcebf1d7d3af875ecebd1d79)) else (if page < 40 then 0x3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef11de13bc0777ceef1ddd3bb8776ceed1dd93bb0775ceeb1dd53ba8774cee91dd13ba0773cee71dcd3b98772cee51dc93b90771cee31dc53b88770cee11dc13b8076fcedf1dbd3b7876ecedd1db9 else (if page < 41 then 0x3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f119e223c427880f0f9e1e3c3a7870f0d9e1a3c327860f0b9e163c2a7850f099e123c227840f079e0e3c1a7830f059e0a3c127820f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa else 0x3cf279e0f3b9e763cea79d0f399e723ce279c0f379e6e3cda79b0f359e6a3cd279a0f339e663cca7990f319e623cc27980f2f9e5e3cba7970f2d9e5a3cb27960f2b9e563caa7950f299e523ca27940f279e4e3c9a7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a))) else (if page < 45 then (if page < 43 then 0x3d767ae8f5c9eb83d6e7ad8f5a9eb43d667ac8f589eb03d5e7ab8f569eac3d567aa8f549ea83d4e7a98f529ea43d467a88f509ea03d3e7a78f4e9e9c3d367a68f4c1e973d2c7a54f499e923d227a40f479e8e3d1a7a30f459e8a3d127a20f439e863d0a7a10f419e823d027a00f3f9e7e3cfa79f0f3d9e7a else (if page < 44 then 0x3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f709ee03dbe7b78f6e9edc3db67b68f6c9ed83dae7b58f6a9ed43da67b48f689ed03d9e7b38f669ecc3d967b28f649ec83d8e7b18f629ec43d867b08f609ec03d7e7af8f5e9ebc else 0x3e787cecf9d1f393e707cdcf9a9f343e667cc8f989f303e5e7cb8f969f2c3e567ca8f949f283e4e7c98f929f243e467c88f909f203e3e7c78f8e9f1c3e367c68f8c9f183e2e7c58f8a9f143e267c48f889f103e1e7c38f869f0c3e167c28f849f083e0e7c18f829f043e067c08f809f003dfe7bf8f7e9efc)) else (if page < 47 then (if page < 46 then 0x3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f653ec87d8cfb11f613ec07d7cfaf1f5d3eb87d6cfad1f593eb07d5cfab1f553ea87d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f493e907d1cfa31f453e887d0cfa11f413e807cfcf9f1f3d else 0x3f7e7ef8fde9fbc3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa03f3e7e74fce1f9b3f347e64fcc1f973f2c7e54fca1f933f227e3cfc71f8d3f187e2cfc51f893f107e1cfc31f853f087e0cfc11f813f007dfcfbf1f7d) else (if page < 48 then 0x40027ffcfff1ffd3ff87fecffd1ff93ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff31fe53fc87f8cff11fe13fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe89fd03f9e7f38fe69fcc3f967f28fe49fc83f8e7f18fe29fc43f867f08fe09fc0 else 0x40848105020203f407c80f501e203b407480e501c2037406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c8095012202340448085010201f403c807500e201b4034806500c2017402c805500a201340248045008200f401c8035005a00a40128021003a006400a8011001a002)))))) else (if page < 74 then (if page < 61 then (if page < 55 then (if page < 52 then (if page < 50 then 0x41048205040207f40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f40dc81b5036206b40d481a5034206740cc8195032206340c48185030205f40bc817502e205b40b4816502c205740ac815502a205340a48145028204f409c8135026204b409481250242047408c81150222043 else (if page < 51 then 0x4188830d06120c1418082fd05f20bd417882ed05d20b9417082dd05b20b5416882cd05920b1416082bd05720ad415882ad05520a94150829d05320a54148828d050a0a0413e827904ea09c4136826904ca098412e825904aa09441248245048208f411c8235046208b411482250442087410c82150422083 else 0x420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee41da83b1075a0ea41d283a1073a0e641ca8391071a0e241c2838106fa0de41ba837106da0da41b2836106ba0d641aa8351069a0d241a2833d06720cd4198832d06520c94190831d06320c5)) else (if page < 53 then 0x429485250a3a146428a85110a1a1424282850109fa13e427a84f109da13a427284e109ba136426a84d10992131425e84b9096a12c425684a50942127424c8495092212342448485090211f423a847108da11a4232846108ba116422a8451089a11242228441087a10e421a8431085a10a42128421083a106 else (if page < 54 then 0x4318862d0c521894310861d0c321854308860d0c12181430085fd0bf217d42f885ed0bd217942f085dd0bb217542e885cd0b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216442c685890b0a16042be85790aea15c42b685690aca15842ae85590aaa15442a685490a8a150429e85390a6214b else 0x4398872d0e521c94390871d0e321c54388870d0e121c1438086fd0df21bd437886ed0dd21b9437086dd0db21b5436886cd0d921b1436086bd0d721ad435886ad0d521a94350869d0d321a54348868d0d121a14340867d0cf219d4338866d0cd21994330865d0cb21954328864d0c921914320863d0c7218d))) else (if page < 58 then (if page < 56 then 0x4418882d10522094410881d10322054408880d1012201440087fd0ff21fd43f887ed0fd21f943f087dd0fb21f543e887cd0f921f143e087bd0f721ed43d887ad0f521e943d0879d0f321e543c8878d0f121e143c0877d0ef21dd43b8876d0ed21d943b0875d0eb21d543a8874d0e921d143a0873d0e721cd else (if page < 57 then 0x4498892d12522494490891d12322454488890d1212241448088fd11f223d447888ed11d2239447088dd11b2235446888cd1192231446088bd117222d445888ad11522294450889d11322254448888d11122214440887d10f221d4438886d10d22194430885d10b22154428884d10922114420883d107220d else 0x451a8a31145a28a45128a21143a286450a8a11141a28245028a0113fa27e44fa89f113da27a44f289e113ba27644ea89d1139a27244e289c1137a26e44da89b1135a26a44d289a1133a26644ca8991131a26244c2898112fa25e44ba897112da25944b0895d12b225544a8894d129225144a0893d127224d)) else (if page < 59 then 0x45a28b41167a2ce459a8b31165a2ca45928b2116322c545888b0d16122c145808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b145608abd15722ad45588aad154a2a8454e8a9515222a245428a8114fa29e453a8a7114da29a45328a6114ba296452a8a51149a29245228a41147a28e else (if page < 60 then 0x46248c45188230f461c8c35186230b46148c251842307460c8c15182230346048c0518022ff45fc8bf517e22fb45f48be517c22f745ec8bd517a22f345e48bc5177a2ee45da8bb1175a2ea45d28ba1173a2e645ca8b91171a2e245c28b8116fa2de45ba8b7116da2da45b28b6116ba2d645aa8b51169a2d2 else 0x46a48d451a8234f469c8d351a6234b46948d251a42347468c8d151a2234346848d051a0233f467c8cf519e233b46748ce519c2337466c8cd519a233346648cc5198232f465c8cb5196232b46548ca51942327464c8c95192232346448c85190231f463c8c7518e231b46348c6518c2317462c8c5518a2313)))) else (if page < 67 then (if page < 64 then (if page < 62 then 0x47268e491c8a390471e8e391c6a38c47168e291c4a388470e8e191c2a38447068e091c0a38046fe8df91bea37c46f68de91bca37846ee8dd91baa37446e68dc91b8a37046de8db91b6a36c46d68da91b4a36846ce8d991b2a36446c68d891b0a36046be8d791aea35c46b68d691ac235746ac8d551aa2353 else (if page < 63 then 0x47a68f491e8a3d0479e8f391e6a3cc47968f291e4a3c8478e8f191e2a3c447868f091e0a3c0477e8ef91dea3bc47768ee91dca3b8476e8ed91daa3b447668ec91d8a3b0475e8eb91d6a3ac47568ea91d4a3a8474e8e991d2a3a447468e891d0a3a0473e8e791cea39c47368e691cca398472e8e591caa394 else 0x4828904d20924114820903d207240d4818902d20524094810901d20324054808900d201240148008ffd1ff23fd47f88fed1fd23f947f08fdd1fb23f547e88fc91f8a3f047de8fb91f6a3ec47d68fa91f4a3e847ce8f991f2a3e447c68f891f0a3e047be8f791eea3dc47b68f691eca3d847ae8f591eaa3d4)) else (if page < 65 then 0x48a8914d229245148a0913d227244d4898912d22524494890911d22324454888910d2212441488090fd21f243d487890ed21d2439487090dd21b2435486890cd2192431486090bd217242d485890ad21524294850909d21324254848908d21124214840907d20f241d4838906d20d24194830905d20b2415 else (if page < 66 then 0x4928924d24924914920923d247248d4918922d24524894910921d24324854908920d2412481490091fd23f247d48f891ed23d247948f091dd23b247548e891cd239247148e091bd237246d48d891ad235246948d0919d233246548c8918d231246148c0917d22f245d48b8916d22d245948b0915d22b2455 else 0x49ac935526a24d249a29341267a4ce499a9331265a4ca49929321263a4c6498a9311261a4c24982930125fa4be497a92f125da4ba497292e125ba4b6496a92d1259a4b2496292c1257a4ae495a92b125524a94950929d25324a54948928d25124a14940927d24f249d4938926d24d24994930925d24b2495))) else (if page < 70 then (if page < 68 then 0x4a2c945528a25134a249445288250f4a1c9435286250b4a14942528425074a0c941528225034a04940528024ff49fc93f527e24fb49f493e527c24f749ec93d527a24f349e493c527824ef49dc93b527624eb49d493a527424e749cc939527224e349c4938527024df49bc937526e24db49b4936526c24d7 else (if page < 69 then 0x4aae95592aaa5544aa695492a8a5504a9e95392a6a54c4a9695292a4a5484a8e95192a2a5444a8695092a0a5404a7e94f929ea53c4a7694e929ca5384a6e94d929aa5344a6694c9298a5304a5e94b9296a52c4a5694a9294a5284a4e9499292a5244a469489290a5204a3e947928ea51c4a34946528c2517 else 0x4b2e96592caa5944b2696492c8a5904b1e96392c6a58c4b1696292c4a5884b0e96192c2a5844b0696092c0a5804afe95f92bea57c4af695e92bca5784aee95d92baa5744ae695c92b8a5704ade95b92b6a56c4ad695a92b4a5684ace95992b2a5644ac695892b0a5604abe95792aea55c4ab695692aca558)) else (if page < 72 then (if page < 71 then 0x4bb0975d2eb25d54ba8974d2e925d14ba0973d2e725cd4b98972d2e525c94b90971d2e325c54b88970d2e125c14b8096fd2df25bd4b7896ed2dd25b94b7096dd2db25b54b6896cd2d925b14b6096bd2d725ad4b5896a92d4a5a84b4e96992d2a5a44b4696892d0a5a04b3e96792cea59c4b3696692cca598 else 0x4c30985d30b26154c28984d30926114c20983d307260d4c18982d30526094c10981d30326054c08980d30126014c0097fd2ff25fd4bf897ed2fd25f94bf097dd2fb25f54be897cd2f925f14be097bd2f725ed4bd897ad2f525e94bd0979d2f325e54bc8978d2f125e14bc0977d2ef25dd4bb8976d2ed25d9) else (if page < 73 then 0x4cb8996d32d26594cb0995d32b26554ca8994d32926514ca0993d327264d4c969929324a6474c8a9911321a6424c82990131fa63e4c7898ed31d26394c7098dd31b26354c6898cd31926314c6098bd317262d4c5898ad31526294c50989d31326254c48988d31126214c40987d30f261d4c38986d30d2619 else 0x4d3e9a7934ea69c4d369a6934ca6984d2e9a5934aa6944d269a45348268f4d1a9a31345a68a4d129a21343a6864d0a9a11341a6824d029a0133fa67e4cfa99f133da67a4cf299e133ba6764ce899cd33926714ce099bd337266d4cd899ad33526694cd0999d33326654cc8998d33126614cc0997d32f265d))))) else (if page < 86 then (if page < 80 then (if page < 77 then (if page < 75 then 0x4dde9bb9376a6ec4dd29ba1373a6e64dca9b91371a6e14dc09b7936e26db4db49b6536c26d74dac9b55369a6d24da29b41367a6ce4d9a9b31365a6c94d8e9b19362a6c24d809afd35f26bd4d789aed35d26b94d709ad535a26b34d649ac5357a6ae4d589aad35526a84d4e9a99352a6a44d469a89350a6a0 else (if page < 76 then 0x4e729ce139ba7364e6a9cd1399a7324e629cc1397a72e4e5a9cb1395a7294e509c9d39327254e489c85390271f4e3c9c7138da7184e2c9c5538a27124e229c41387270d4e189c2d38527094e109c1d38327054e089c0d38127014e009bfd37f26fd4df89bed37d26f94df09bdd37b26f54de89bc9378a6f0 else 0x4efc9df53be277b4ef49de53bc27774eec9dd53ba27724ee29dc13b7a76e4eda9db13b5a76a4ed29da13b3a7664eca9d913b1a7624ec29d813afa75d4eb89d6d3ad27584eae9d593aa27534ea49d453a8274f4e9c9d353a6274b4e949d253a3a7464e8a9d113a1a7424e829d0139fa73e4e7a9cf139da73a)) else (if page < 78 then 0x4f809efd3df27bd4f789eed3dd27b94f709edd3db27b54f689ecd3d927b14f609ebd3d727ad4f589ead3d527a94f509e9d3d327a44f469e893d0a7a04f3e9e793cea79c4f369e693cca7984f2e9e593caa7944f269e493c8a7904f1e9e393c6a78c4f169e293c4a7884f0e9e193c2a7834f049e053c0277f else (if page < 79 then 0x5002a0013ffa7fe4ffa9ff13fda7fa4ff29fe13fba7f64fea9fd13f9a7f24fe29fc13f7a7ee4fda9fb13f5a7ea4fd29fa13f3a7e64fca9f913f1a7e24fc29f813efa7de4fba9f713eda7da4fb29f613eba7d64faa9f513e9a7d24fa29f413e7a7ce4f9a9f313e5a7ca4f909f1d3e327c54f889f0d3e127c1 else 0x5086a109420a840507ca0f541e283b5074a0e541c2837506ca0d541a28335064a0c5418282f505ca0b5416282b5052a0a1413a826504aa091411a8225042a08140fa81e503aa07140da81a5032a06140ba816502aa051409a8125022a041407a80e501aa031405a80a5012a021403a806500aa011401a802))) else (if page < 83 then (if page < 81 then 0x5108a209440a88050fea1f943ea87c50f6a1e943ca87850eea1d943aa87450e6a1c9438a87050dea1b9436a86c50d6a1a9434a86850cea199432a86450c6a189430a86050bea17942ea85c50b6a16942ca85850aea15942aa85450a6a149428a850509ea139426a84c5096a129424a848508ea119422a844 else (if page < 82 then 0x518aa311461a8c25182a30145fa8be517aa2f145da8ba5172a2e145ba8b6516aa2d1459a8b25162a2c1457a8ad5158a2ad45528a95150a29d45328a55148a28d45128a15140a27d44f289d5138a26d44d28995130a25d44b28955128a24d44928915120a23d447288d5118a22d44528895110a21d4432885 else 0x521aa431485a90a5212a421483a906520aa411481a9025202a3fd47f28fd51f8a3ed47d28f951f0a3dd47b28f551e8a3cd478a8f051dea3b547628eb51d4a3a547428e751caa391471a8e051bca37546e28db51b4a36546c28d751aca35546a28d351a4a34546828cf519ca335465a8ca5192a321463a8c6)) else (if page < 84 then 0x529ea5394a6a94a5292a5214a3a946528aa5114a1a9425282a50149fa93e527aa4f149da93a5272a4e149ba936526aa4d1499a9325262a4c1497a92e525aa4b1495a92a5252a4a1493a926524aa491491a9225242a48148fa91e523aa47148da91a5232a46148ba916522aa451489a9125222a441487a90e else (if page < 85 then 0x533ea6794cda99a5332a6614cba9955328a64d4c9298f531aa62d4c52988530ea6194c2a9845306a6094c0a98052fea5f94bea97c52f6a5e94bca97852eea5d94baa97452e6a5c94b8a97052dea5b94b6a96c52d6a5a94b4a96852cea5994b2a96452c4a5854b0295e52baa56d4ad295652aaa5514a92951 else 0x53d6a7a94f4a9e853cea7994f2a9e453c6a7894f0a9e053bea7794eea9dc53b6a7694eca9d853aea7594eaa9d453a6a7494e8a9d0539ea7394e6a9cc5396a7294e4a9c8538ea7194e2a9c45386a7094e0a9c0537ea6f94dea9bc5376a6e94dca9b65368a6cd4d929ae5356a6a94d4a9a8534ea6994d129a0)))) else (if page < 92 then (if page < 89 then (if page < 87 then 0x5456a8a9514aa28544ea899512aa245446a889510aa20543ea87950eaa1c5436a86950caa18542ea85950aaa145426a849508aa10541ea839506aa0c5416a829504aa08540ea819502aa045406a809500aa0053fea7f94fea9fc53f6a7e94fca9f853eea7d94faa9f453e6a7c94f8a9f053dea7b94f6a9ec else (if page < 88 then 0x54d6a9a9534aa6854cea999532aa6454c6a989530aa6054bea97952eaa5c54b6a96952caa5854aea95952aaa5454a6a949528aa50549ea939526aa4c5496a929524aa48548ea919522aa445486a909520aa40547ea8f951eaa3c5476a8e951caa38546ea8d951aaa345466a8c9518aa30545ea8b9516aa2c else 0x555caab55562aab5554aaa5553aaa6554aaa91551aaa25542aa8154faa9e5538aa6d54d2a995530aa5954aaa945526aa49548aa90551eaa39546aa8c5516aa29544aa88550eaa19542aa845506aa09540aa8054fea9f953eaa7c54f6a9e953caa7854eea9d953aaa7454e6a9c9538aa7054dea9b9536aa6c)) else (if page < 90 then 0x55e2abc1577aaec55d6aba9574aae855ceab99572aae455c6ab89570aae055beab7956eaadc55b6ab6956caad855aeab5956aaad455a6ab49568aacf559cab355662acb5594ab255642ac7558cab155622ac35584ab055602abf557caaf555e2abb5574aae555c2ab7556caad555a2ab35564aac55582aaf else (if page < 91 then 0x5662acc1597ab2e565aacb1595ab2a5652aca1593ab26564aac91591ab225642ac8158fab1e563aac7158dab1a5632ac6158bab16562aac51589ab125622ac41587ab0e561aac31585ab0a5612ac21583ab06560aac11581ab025602ac0157faafe55faabf157daafa55f2abe157baaf655eaabd1579aaf2 else 0x56e4adc55b82b6f56dcadb55b62b6b56d4ada55b42b6756ccad955b22b6356c4ad855b02b5f56bcad755ae2b5b56b4ad655ac2b5756acad555aa2b5356a4ad455a82b4f569cad355a62b4a5692ad215a3ab46568aad115a1ab425682ad0159fab3e567aacf159dab3a5672ace159bab36566aacd1599ab32))) else (if page < 95 then (if page < 93 then 0x5764aec55d82baf575caeb55d62bab5754aea55d42ba7574cae955d22ba35744ae855d02b9f573cae755ce2b9b5734ae655cc2b97572cae555ca2b935724ae455c82b8f571cae355c62b8b5714ae255c42b87570cae155c22b835704ae055c02b7f56fcadf55be2b7b56f4ade55bc2b7756ecadd55ba2b73 else (if page < 94 then 0x57e6afc95f8abf057deafb95f6abec57d6afa95f4abe857ceaf995f2abe457c6af895f0abe057beaf795eeabdb57b4af655ec2bd757acaf555ea2bd357a4af455e82bcf579caf355e62bcb5794af255e42bc7578caf155e22bc35784af055e02bbf577caef55de2bbb5774aee55dc2bb7576caed55da2bb3 else 0x7414b76571038ff7216c6998d935e0665ecfb5b2237ff71bccf79c023776648cd071a8233485ee0dfe5b73b8ce5c0eda65b3ab6fc6becdecdc542ef56c44b315a2daca76fd2d595cfd39cb6574d991a8431b57434dc11ce7b224644cc8a5916323065e8d96d94eb7946a0abf3db57b55e57faafd95faabf4)) else (if page < 97 then (if page < 96 then 0x5dacc31d85f36516840bd2dbd0b2c2700ac9557622f966e6ecc7169b2ef4734edd49c75b8e55e0cbcd5b9436345e44cb719c736c85bccdc79a54324d660adb7d7c5b77e603ed05dbedb9366e34e7998aeb3bd6fecbe79ba6b91758fec33167d39dd6e26c415b15381166d6de89bfe3a066f64cca1b23b5dd else 0x58e8e7c5ac6342f6b80d41d9cb34ea695cbff5bd733bf69aedf757fcb19f62cac4b9981b1026322e3b98c92cfd6adcb851796b0575dd4d815c2f2dac5924d3f5c8d32726082c351bc33847632ac6758863179634eccfd88532b2721ab35d686ad0c6dbcc6adbbeb14d6f92c6b5939b6276e70c0c581936d7) else (if page < 98 then 0x6fc4b82da19af2158f2e18dcdfb4c461cab1f96e2adc95c38b73584e35245a24e5cd96dad985a5eb50d711b83768b2b305c6c389b7140e37dc14ac73720ce189c71ae8d5f7eb37976ab9995af2dbb5cfe3a22608ac10dce335cc6e22bbe1814b3f768c4e7f9a4032a773dedeb5d13b2ff6d0abfddcc12e6c else 0x1632b2bc5b7ec361868b04d609cc6a5860af1f67f2ca197b5b006608cb1f16afaccf5b46e3ed6ee35fe64f2ce19c22b05e6afec30d96bad235b18bf0d7f030d55eaed4656e0381d5cf6d489749b01e6106c201ce6adcb5c2eb695681ad725f6ae75596fb6ae60e6b32166b2ee4)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<11364 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-11364)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 58, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<6330) : wantedMask i=outRhs i := by
  by_cases he0_49 : i<3136
  · by_cases he0_24 : i<1536
    · by_cases he0_12 : i<768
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
          · by_cases he9_10 : i<640
            · have h := outPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · by_cases he10_11 : i<704
              · have h := outPg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
              · have h := outPg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
      · by_cases he12_18 : i<1152
        · by_cases he12_15 : i<960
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
        · by_cases he18_21 : i<1344
          · by_cases he18_19 : i<1216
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
    · by_cases he24_36 : i<2304
      · by_cases he24_30 : i<1920
        · by_cases he24_27 : i<1728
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
        · by_cases he30_33 : i<2112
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
      · by_cases he36_42 : i<2688
        · by_cases he36_39 : i<2496
          · by_cases he36_37 : i<2368
            · have h := outPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · by_cases he37_38 : i<2432
              · have h := outPg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := outPg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
          · by_cases he39_40 : i<2560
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
  · by_cases he49_74 : i<4736
    · by_cases he49_61 : i<3904
      · by_cases he49_55 : i<3520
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
        · by_cases he55_58 : i<3712
          · by_cases he55_56 : i<3584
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
          · by_cases he58_59 : i<3776
            · have h := outPg58 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
            · by_cases he59_60 : i<3840
              · have h := outPg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · have h := outPg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
      · by_cases he61_67 : i<4288
        · by_cases he61_64 : i<4096
          · by_cases he61_62 : i<3968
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
        · by_cases he67_70 : i<4480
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
              · have h := outPg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
    · by_cases he74_86 : i<5504
      · by_cases he74_80 : i<5120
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
      · by_cases he86_92 : i<5888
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2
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
