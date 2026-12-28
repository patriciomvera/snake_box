import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 23 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x40810103d40eb03a80e903a00e703980dc03640d603540d303480d1033c0ce03300c803180c502ec0b302c80b002bc0ae02ac0a7028409a02540930248091024008001c006f01b806d01b006b01a0067018c061017c05e017405c015c054012004300ac024006c01a00640180058014 else 0x6c41a8069c1a5068c1a1068019806541930648191064018e063418c062c186060416f05b816c05ac164058415e055c150053414c052c1450510143050814104fc13e04ec13a04e413804dc13504c413004bc12e04b412c04a81260494124048c122045410d043010b04281090420104) else (if page < 3 then 0x8ec23908e023708d823508d023308c823008bc228088821f087421c086c218085c211083820d082c207081420407f81fd07f01fb07e81f807dc1f607d01f307c81f107c01ef07b81ed07b01eb07a81e507901e207801db07641d807581cb07281c907201c707181c4070c1c107001be else (if page < 4 then 0xb242c80b1c2c60b142c40b002be0af02bb0ae02b60ad42b40acc2b20ac42b00ab82ad0aac2aa0a9c2a60a942a40a8c2a20a7c29e0a7429a0a602970a582950a502930a2427809c427009bc26e09b426b09a826909a02670990263098825e096c259094c2500934247090c24108fc23c else 0xe2c38a0e243880e1c3860de83780dd83750dd03710db836c0dac36a0da43680d903630d883610d8035e0d4434d0d0833d0cd03310ca03270c943240c5c3140c4c3040c0c3020c043000bf82fd0bf02fb0be82f90bdc2f60bc42f00b942d70b582d50b502d30b482d10b342cc0b2c2ca))) else (if page < 8 then (if page < 6 then 0x10d443410cc43210c442f10b442c10ac41e107041b105840d103040b102840910203fc0fec3fa0fe43f80fdc3f60fd43f40fcc3f20fc43f00fbc3e90f843e00f703da0f3c3cc0f2c3ca0f243c80f1c3c60f103c20f003b80edc3b60ec83b10ec03ac0eac3aa0e7839d0e683990e60394 else (if page < 7 then 0x13044c012fc4be12f44bc12e84b912d84b512c84af12b84aa12a04a612884a0126c49a1258494124c492123848c122c489122048311f847d11f047b11e847911e047511d047311ac46911a0466119445f11784521144450113c44e113444c112c44a11244481110442110043c10e4436 else 0x15905621584560157c55e157454e153454a1518541150053f14f853d14f053b14e853914e053714a8528148c522148051f147851d147051b1464518145c5161454513144850f143850d143050b142850914205071418505141050313b44ec13ac4ea13a04e713904d013384cb13244c2)) else (if page < 9 then 0x183460b182860118005ff17f85fd17f05fb17e45f817dc5f517d05f317c85f117b85ed17a85e917705d917605d717445c817085bb16d85b516d05b316c85b116c05ae16b45ac16a85a916a05a01650590163c584160c58115fc57e15f457c15e457815dc57615d457315ac56a159c565 else (if page < 10 then 0x1b206c01afc6be1af46bc1ae86b81ad86b51ad06b31ac86b11aa06951a506921a246851a0c67219b86671990661197865d197065b1968658195865519506531948651194064d193064a192463d18d863318c863118c062f18b862d18a862918a0627189462318646181858615184060e else 0x1e1c7861e147841e087811e0077f1df87791de07771dd07731db87681d947641d7c75e1d647571d547541d407471d0c7421d0073d1ce07331cc872f1ca87291c9c7261c907221c8071f1c7871c1c6c7181c547141c4c7121c4470c1c2c70a1c247081c1c7051bf86f01bbc6cc1b2c6ca)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x1fec7fa1fe47f81fdc7f61fd47f41fcc7f21fc47f01fbc7ee1fb47ec1fac7e61f8c7e11f707db1f687d91f607d51f507d31f487d11f407cf1f387cc1f2c7c91f207c61f147c41f0c7be1ef47bc1eec7b91ed87b51ed07b31eb479e1e547941e487911e4078f1e3878c1e2c78a1e24788 else (if page < 13 then 0x22ec8b622b48ac22ac8aa22a48a8226c89a2264898225c8952250890223c88c2224882220487321c887121c086f2188860217c8572158854214c8522124848211884520d483420ac82a20a4828209c8262094824208c8222084820207481c20648142034806201480220007ff1ff47fc else 0x25b896d25b096b25a89662594964257095a255c9552550952254094f253894d250493e24f493b24e092f24b892d24b092b24a891e247491a246091624548fc23ec8fa23e48f823d88f123c08ef23b88ed23b08eb23908e323888e0236c8da235c8d623548d423448cf23388cd232c8bc)) else (if page < 15 then 0x2868a182850a122844a10283ca0e2834a0c2828a092820a0728189fa27cc9ed27b09e327889e0277c9dd27709db27649d527509cf27349c426e49b726d89b526c09ad26a89a926949a0267c99e267499c266c99a26609962654993261c985260897e25f497c25ec97525cc97125c096f else (if page < 16 then 0x29f0a7b29e8a7929e0a7729d8a7429cca7229c4a7029bca6e29b4a6c29aca6a29a4a68299ca662990a632988a612980a5f2978a5c296ca5a2964a50293ca4a2924a46290ca412900a3f28f4a3b28e8a3928e0a3728d8a3528cca3228c4a3028bca2e28aca2a28a4a28289ca232878a1b else 0x3bc4eec3b9cedf3b68ed53734dcc372cdc83718dc536ecdab3698da13594d64358cd603578d5d355cd523534d473508d3d34e0d1333d8cf533d0cf133bccee33a4ce43378cd93350ccf32acca32c6cb1a2a3ca8e2a34a8c2a2ca8a2a24a872a18a852a10a832a08a812a00a7f29f8a7d))) else (if page < 20 then (if page < 18 then 0x4281058415d056413d04e4111043410903f40f503c40ed03840dd019406101740510124044ff63fd4ff13fbcfee3fa4fd03f3cfcb3f24fc83f0cfbe3e7cf9d3e70f963dc0f6f3db8f6b3da4f683d84f5b3d58f513cd4f343cccf303cbcf2e3cb4f283c8cf1e3c64f143be4ef83bd0ef2 else (if page < 19 then 0x469d1a5466d199465d18d463118b462518545fd17e45ed17545c116c458d15e4561152454114f452513344c51264491119445d10c442d10a44190ff43f90fd43d10f243c10e943a10e643910e243450cf43350c843190c443050bd42e90b942e10b442c50b042b10ab42a90a742950a1 else 0x4b112c24ae52b44ac92b04abd2a74a8d2a24a852984a592954a4d28d4a1528349d127349c926a4991263498525f4961253494524f4919242490524048e523848dd221487d21d484520f483520047fd1fe47f11f647c11ee47b11e1477d1dd474d1d1473d1c747151c346e51b746d51a9)) else (if page < 21 then 0x4de53714dc136f4db536a4d953644d893614d8135c4d5d3564d553544d493504d393484d1d3464d113424cfd33b4ce53374cd53304cb132a4ca53284c9d3264c8931f4c7931d4c713164c513124c413094c1d3064c113024bfd2f94be12f74bd92f44bbd2e74b952e34b592d44b492c6 else (if page < 22 then 0x50d543350c943150c142d50b142b50a942950a1424508d4225085420507d41b5069419505d4165051413504940d5031407501140350094014ffd3fe4ff53fc4fb93ed4fb13eb4fa53e84ee93b64ec93b14ebd3ac4ead3aa4ea13a44e893a14e7139a4e613944e4d3914e3d38d4df537b else 0x527549c526d49a52614955251493524948d523148b522948952214875209481520147c51ed47951d547451cd47151c146c51ad46a519d4665195464518d4625185460517145b51694565155454514d4525145450513d44e513544c512d44a512544851194455111443510944150f5436))))) else (if page < 35 then (if page < 29 then (if page < 26 then (if page < 24 then 0x5495523548551b54655125445510543950b542950954195055411503540550053e14f553c54e853914e153794dc53654d853594d4534d4cf53394cd53314c953214c753154c253054c052fd4be52e54b852dd4b652d54b452cd4b252b94ab52a14a752994a552914a352894a1528149f else (if page < 25 then 0x598565f595d64a58ed63558bd625585d614582560858095f957d95f557b15e257755d757595d557515d1571d5c156dd5b456c15aa56995a4568159f5675597564d590562158155fd57b55d157155b955e55715595549550553d546551153e54f153354c953154c152e54b152b54a1527 else 0x5d9d7645d8975a5d3574b5d217475d157435d097415cf573b5cc172b5ca17255c7d71d5c4d70e5c3170b5c297075c0d6fd5bed6fa5bcd6ee5ba56e55b8d6e05b656d85b596c95b196c55b116c25b056b05aa56a55a8169e5a5568a5a1568159f967c59dd67659c966c59ad669599d665)) else (if page < 27 then 0x60ed83a60e583860d583260b9829608181d6051812601d8055ff57f95fdd7f15fbd7e85f9d7e55f917e35f857dc5f6d7d85f597d55f457cf5f2d7ca5f1d7bf5ee57b45ec57ae5eb17a95e957a25e6d7935e497905e3d7845dfd77d5ded77a5de57785dcd7715dc176f5dad76a5da5768 else (if page < 28 then 0x660d98065ed96c65a19616555954654d952653d94b6529945651194264f1933648d920647591c644d90c642990464018f663d18f063bd8ec63ad8e963098bb62e58b862d98b462cd8ae62a98a862958a4628589e625988f621588461f987c61e587561b186a61a585c615d850610d83c else 0x6b01abf6ac5aa56a81a9f6a51a8f6a31a886a1da866a15a846a0da8269eda7569c5a566955a506915a3b68dda3368c9a27683da0d6825a0867fd9fc67e99f867d19f367ad9e467759d9675d9d267199c467099b466c59af66a59a666959a366899a1666d999665d98e66259876615984))) else (if page < 32 then (if page < 30 then 0x7005bfb6fe5bef6fa9bd76f59bcf6f39bc16ee9bb66ec5bab6ea5ba76e99ba36e75b996e4db916e0db7d6de5b756dadb6a6da5b686d8db576d59b556d31b446d05b3f6cf1b3b6ce9b326cc5b2d6ca1b276c79b1c6bfdafa6bd9aee6bb5ae16b7dadd6b69ad96b4dacf6b39acd6b21ac2 else (if page < 31 then 0x7455d0b7421d077419d05740dd027401cfe73f1cfb73e5cf873d1cea7395cdf7349cd07339ccd7325cc5730dcc272fdcbc72edcb772d9cb372bdca67291ca37289ca17281c9b7239c8c7229c7c71adc577119c457101c2b70a5c287095c24708dc207075c1b7069c177035c09701dc03 else 0x77a5dda7765dd77749dcf7735dc67715dc27705dbd76c1daa76a5da77699da57685da07655d907639d857601d7f75f1d7b75e5d7875ddd7375c9d6a7599d607571d5a7561d567555d527541d4b7525d467509d4074f5d3974d1d3374c9d3074bdd2e74b1d2974a1d27748dd20746dd17)) else (if page < 33 then 0x7b11ec07ae9eb67ad5eb47ab9eac7a9dea37a71e9a7a65e987a51e907a2de8a7a25e887a01e7f79f9e7d79ede7779d1e6f79b9e687989e5c796de5a7959e527945e4e792de457905e3f78e9e3778d5e3378c9e29789de267885e207875e1c784de0b7825e05780ddfe77d5df277c5def else (if page < 34 then 0x800dff37fc1fee7fadfe87f9dfdf7f65fd67f4dfcc7f29fc97f19fc47f01fba7ebdfa47e8df997e4df907e0df827e01f657d71f3c7cedf3a7cddf367cc5f2d7cb1f2b7c91f1c7c5df147c4df107c39f0c7c2df087c0df007bfdefe7bedef97bd9ef57bd1ef37bbdeee7b69ecf7b35ec6 else 0x84de13584d2127848211d846a119845e11484060f583ca0f183ba0ed839a0e583820d983420c8830e0c182ce0ab82a20a28286087821a084820607f81f207681ca06f81b6069819e065818e05e8156054813204980e603380c202b80aa028809a01d80720198056013804a010802a009)))) else (if page < 41 then (if page < 38 then (if page < 36 then 0x8b122c28b022be8aea2b48aca2ae8a8629a8a662948a2627b89ce264895a24188fe23e88be22e88ae21c881e20287d61f487ce1e8879a1e587921e187821df87761dc876e1da87661cb86fe1bb868619d866e195862618585ee17785c616c85aa164858e160856e159854214e8536139 else (if page < 37 then 0x90263fe8ff63f78f9a3e48f8e3de8f763da8f563d48f123c18f023bc8ece3a88e6638b8e1a3848d963518d4234f8d3634c8d2e34a8d1e3468d163448d0e3418cfe33e8cf63358cce32f8cba32d8c923238c623148c4630f8c0e2f68bce2ee8baa2e78b9a2d48b4e2d08b3e2cd8b1a2c5 else 0x953a54c951a545950e54094e653294c252a949a51e945e514944a50d942e508940e4fb93d24e6938e4d592e64af92964a3927e49d927249b926a4999262497925a47b91e646e91aa4669196460917e458913e44c912a449912244290e643090ae420907241b906a419904e40e903640b)) else (if page < 39 then 0x9ab66ab9aa26a29a8269f9a7a6999a5e6949a4e68e9a3268b9a2a68699e666d99b26679986658992663a98d2624988261d987260f983660497fa5ea975a5d4970e5be96f65ba96ce5b296c25ad96b25a7969a5a1968259d967259b965658b95f257a95c656a957a559955e553954a54f else (if page < 40 then 0x9fbe7ee9fb67ec9faa7e89f9a7e39f767d59f4e7d29f427c59f0a7be9ef67b79ece7ac9ea27899e0e77d9dea7739dbe76b9d9e7669d667509d3274b9d2a7499d167429cf672d9c6a7189c1e7069c126f79bda6ee9b9e6e39b6a6d59b466cf9b0a6c19b026bf9af26bb9ae66b69ac66ae else 0xa626982a5ba968a596963a56e951a522943a4fa939a4de933a4b6928a49a917a44a90da426906a416904a40e901a3a28e6a38e8d9a3568d4a3428c2a2f68b0a29e8a3a28689fa26e899a25a892a23e88ca216884a20a87ba1ea867a19685fa16a856a12e842a0ba827a0268039fee7f1))) else (if page < 44 then (if page < 42 then 0xabcaaf1abc2ae6ab8eae2ab86adbab4eacdab2aac7ab0eabfaad6aafaabaaaaaaa6aa0aa72a99aa5aa93aa46a7ba9b6a68a99ea66a996a64a976a5ba96aa51a932a3fa8f2a3aa8c6a30a8baa26a87e9f5a7869e0a77a9dda7669d7a7529d3a7429cea72a9c9a6e29b2a68e9a2a68298e else (if page < 43 then 0xb05ac13b02ec0ab00ebfdafe2bf7afcebefafbabedafa2be7af96bddaf6abd7af5abd5af4ebcfaf2abc6af12bc3aee6bb8aecebb2aec2bafaebabadaeb2babaeaaba9aea2ba6ae96b9bae6ab99ae5ab95ae52b93ae0ab7dadeeb70adaeb5dad62b3aac9eb25ac8eb13ac2aafdabd2af3 else 0xb5f6d7cb5dad6fb5aad67b556d53b506d3eb4f2d3bb4e2d34b4c6d25b45ed12b426d04b3f2cf1b3becedb39ece6b382cdfb366ccfb33accbb316cc4b2f6cbcb2eacadb2b2caab2a6ca7b29aca5b28aca1b1dec76b1cac6db1a2c60b17ec5eb136c4cb11ec3eb0cec2fb0aac28b066c17)) else (if page < 45 then 0xbc06f00bbfaefdbbf2efbbbdeef6bbd6ef4bbc2eedbbb2eebbbaaed1bb0aeaebab2eaabaa6ea3ba8aea1ba6ee85b9eee78b99ae61b97ee5cb93ee43b906e40b8d2e25b86ee19b862e06b80ee02b802dffb7fadf7b7dadf4b7cedf2b7c2dedb7aede5b776db0b69eda5b65ed88b616d7e else (if page < 46 then 0xbdaaf66bd96f64bd8ef61bd82f5ebd72f5bbd6af59bd62f57bd5af55bd52f52bd46f50bd36f4cbd2af46bd06f40bcf6f3abce6f38bcd2f2fbcbaf2dbcaaf29bc92f22bc86f20bc7ef1ebc72f1bbc66f18bc5ef16bc56f14bc4ef12bc42f0fbc3af0dbc32f0bbc2af08bc1ef06bc0ef02 else 0xbfdafe8bf42f91be42f8ebe36f8cbe2ef8abe26f88be1ef86be16f84be0ef80bdf2f7abde6f78bddef76bdc6f6b))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2970 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 64, refAt (2752+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg44 : ∀ i : Fin 64, refAt (2816+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg45 : ∀ i : Fin 64, refAt (2880+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg46 : ∀ i : Fin 26, refAt (2944+i.val)<12279 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2970) : refAt i<12279 := by
  by_cases he0_23 : i<1472
  · by_cases he0_11 : i<704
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
      · by_cases he5_8 : i<512
        · by_cases he5_6 : i<384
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
        · by_cases he8_9 : i<576
          · have h := inPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · by_cases he9_10 : i<640
            · have h := inPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := inPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
    · by_cases he11_17 : i<1088
      · by_cases he11_14 : i<896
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
      · by_cases he17_20 : i<1280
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
        · by_cases he20_21 : i<1344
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
  · by_cases he23_35 : i<2240
    · by_cases he23_29 : i<1856
      · by_cases he23_26 : i<1664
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
      · by_cases he29_32 : i<2048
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
    · by_cases he35_41 : i<2624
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
        · by_cases he38_39 : i<2496
          · have h := inPg38 ⟨i-2432,by omega⟩
            rw [show 2432+(i-2432)=i by omega] at h
            exact h
          · by_cases he39_40 : i<2560
            · have h := inPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := inPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
      · by_cases he41_44 : i<2816
        · by_cases he41_42 : i<2688
          · have h := inPg41 ⟨i-2624,by omega⟩
            rw [show 2624+(i-2624)=i by omega] at h
            exact h
          · by_cases he42_43 : i<2752
            · have h := inPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := inPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
        · by_cases he44_45 : i<2880
          · have h := inPg44 ⟨i-2816,by omega⟩
            rw [show 2816+(i-2816)=i by omega] at h
            exact h
          · by_cases he45_46 : i<2944
            · have h := inPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := inPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7225, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2970) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7225, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 159812291057102433 410883181266272266 133774854732580082 5278933627502834) (.w4 145170918963085402 69456572854381122 70375187351470 412583756317139218)) (.seq (.w4 407236492159430086 159249332309404562 209634530165729054 192464384593696538) (.w4 193731060628264294 414693388612343174 139969808199259506 417088279302581802))) (.seq (.seq (.w4 151225066560597599 208929558285068750 162065125748578110 69456357141491242) (.w4 417509375301070058 417360275533007190 297882703251837138 208227464326092482)) (.seq (.w4 193731060643993406 162065113069987266 76046170565449522 229053516123148070) (.w4 417505969177302542 140679809272321854 410895842580696998 193174858205572686)))) (.seq (.seq (.seq (.w4 159362763479126526 140961335756663542 209353390190177886 415813855180952946) (.w4 414969420795850318 148842360339370254 117309157241722842 114778287445317154)) (.seq (.w4 349805821318863122 108300776575011154 413281984858623966 13030945939459978) (.w4 193174858205572702 353860216882274 71753877226738 44402684023473386))) (.seq (.seq (.w4 385696999051174042 88174697543445958 69457822797858734 388648710949121486) (.w4 122373374365472250 297875324547836494 386960346505875966 83857048363145022)) (.seq (.w4 147434976993939765 389923581821522234 83815842578108374 364572241365386) (.seq (.w4 44261942543320306 192745902516019354 340104885938230654 386970306519576074) (.w4 382889026746128190 409618570959197690 90436427029614102 198662593551468478)))))) (.seq (.seq (.seq (.seq (.w4 209774172325875742 142931175255738703 151792049213214206 303506400333473494) (.w4 33576261453156310 208367892459622598 13030946193348378 193174858205572702)) (.seq (.w4 44543425863423794 412296384350331034 381050484261063178 162068308274648590) (.w4 414969257276184394 22741386149699358 33568513357451362 88174594250838218))) (.seq (.seq (.w4 409628268935186862 415821521712256526 340104885938237006 6550669267381770) (.w4 211267335028738 193731408614458606 48074321715237374 153064515177615830)) (.seq (.w4 303501087458791882 33576261478457754 83813888183308626 145172078595999574) (.w4 193590671130042522 13030946193347970 193174858205572702 160900692483576318)))) (.seq (.seq (.seq (.w4 276632197211561758 69174797037668810 141512238560383234 229472674743910550) (.w4 44402692608557062 293655875518399722 154612786396206466 193166830740385250)) (.seq (.w4 415812412027246094 193590804191190494 70302315249897982 313497228591306974) (.w4 301811546063577162 209775576857519854 414693388408001886 145598994180281714))) (.seq (.seq (.w4 208933011680726206 205411310089738046 308286810460035295 7109302599221270) (.w4 412162123631886530 319555250207525258 193731193801216030 156152515061425602)) (.seq (.w4 415812412027245938 193590804191190494 35263280510374398 251154653200326118) (.seq (.w4 7811383737517526 331092244947861510 22737774066082386 276625802075771138) (.w4 192605126361157674 377681778278339950 414693388407734642 208927359260492730))))))) (.seq (.seq (.seq (.seq (.seq (.w4 162065113068672830 414549935503683166 148276210663759002 69174797169789322) (.w4 309137179717611046 160805291465581666 377675112379129526 269024427158212822)) (.seq (.w4 417642862540818766 413281542462183230 162065113069987266 417686409589364530) (.w4 69464767513700061 236793416553399898 50597749369937742 215630994538946))) (.seq (.seq (.w4 331089230027752274 290984758257058882 377670074415126222 160797255896858994) (.w4 93100698344427954 154604896365778446 209353364222057950 193027343121323354)) (.seq (.w4 414693388612343166 415815285375702386 417642828557389726 84941626339662659) (.w4 318279949615039478 154885894844131970 329827781020422438 192464869923821050)))) (.seq (.seq (.seq (.w4 145175012443231614 352133667954962 193731408614458610 193174858205561202) (.w4 41700506612601342 152355540381799906 55100820587752266 154886311158285498)) (.seq (.w4 33566885401530642 193590804180965774 193174858205572578 145183464686163762) (.w4 2746161326137618 293650133105967202 208086288784496322 192471204937150030))) (.seq (.seq (.w4 329783226039997786 93379428006855610 208935618479329554 415821521668216178) (.w4 245529293883518542 153758547292749923 413280580390164274 246225116112334378)) (.seq (.w4 107465508476749306 352341162000585142 193590804083313246 162065113069987266) (.seq (.w4 145175051100297010 217934137543794359 75798998130165998 402584200700694858) (.w4 329819311388168526 494361476401486 297879855688516854 417642828397614786)))))) (.seq (.seq (.seq (.seq (.w4 209353389991865934 415813855181084018 18796355432787535 145175076816881146) (.w4 329820518161907714 94226061659283730 155871529675460758 193168591726122490)) (.seq (.w4 162065134339036542 141946485529193954 390338530677590350 102811177081310194) (.w4 158404361796784578 18232714073933766 18790222436441278 380624539539673050))) (.seq (.seq (.w4 329819603239634426 198662941520765202 149960662330447370 93382160497971634) (.w4 197949835413752406 193027347432019782 413281551053297022 162065113069987266)) (.seq (.w4 141946485529188146 55100820794420831 280283197615342778 358681100648909186) (.w4 193174858205563106 197958962024878590 158834945157434670 69180694023842122)))) (.seq (.seq (.seq (.w4 153345994448904014 258891499800170674 52707394133491862 211125573976522) (.w4 44824905073885186 44685511951189230 145175076514235290 205133979883348122)) (.seq (.w4 193027343121192642 414693388407870846 417081922770900338 92959961158455234) (.w4 227370038160502314 81495117332902 86487814711611510 158689320173768614))) (.seq (.seq (.w4 192600281489150434 153197122089588098 93384230587795470 207248607041105502) (.w4 415811746303913262 193166787942878498 390619009983917646 380492009783629306)) (.seq (.w4 162065125763651378 255653949219839755 193736102890248990 68622215121677794) (.seq (.w4 150240879125538242 209353390058050930 284617337070359934 302942071662250370) (.w4 358815069153208542 51441169093302326 358845430308471954 0))))))))
def a0 : List (Nat × Nat) := [(2919,6494037614502254854174),(1635,39880065110945471155583953411017785373),(2518,27203745819653169618329605),(595,797211355374796844),(2963,74223075049501),(2967,797211357119774766),(1839,1317202357902088850139624374317),(2703,53501424486408572344057901),(1986,579409439810044377223926235181),(2549,20030756672291379805843377844715160995050950072728926268684951708785914621935541113055452004975444818494054694922)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 19351411091384277 310827623185973782 69456482465685258 319556388318545838) (.w4 192464556332615162 153205484350287330 68615433551287822 417641346600210906)) (.seq (.w4 162065113069987266 380496218857871154 279622894557401026 244258563305579273) (.w4 641923973186034 15833540862083082 51722614224519594 350656409391792130))) (.seq (.seq (.w4 207101482880016662 160797255896860574 209349863725935166 193027343121323354) (.w4 340098057108526462 208929747298233866 417642828557397546 94095576034355775)) (.seq (.w4 258891113248398954 637620187893962 44829642660584758 15693829840898358) (.w4 32451374986887354 70375251058842 297880959427488322 407236423249368774)))) (.seq (.seq (.seq (.w4 376547709387352978 209634530131120466 193590301664810814 340104752962672002) (.w4 208929747298233866 417642828557397546 155306432152775231 266628642760233158)) (.seq (.w4 84947454774418206 45389281003112046 42574771771085034 92968726797813686) (.w4 198522204225742066 153760261031928082 417650108282507558 209353411466694594))) (.seq (.seq (.w4 413281551053297022 162065113069987266 417686409589364530 228071686591813757) (.w4 143624288410207578 322926893783519326 339955704611801498 149263877119084558)) (.seq (.w4 197953623329804562 193871798131955482 193174858205572578 417651225217275698) (.seq (.w4 44261942512654022 494361522274734 44543425849132278 162065130054557850) (.w4 48207063016581695 158826887864982730 339954016910643690 340098490913458190)))))) (.seq (.seq (.seq (.seq (.w4 416236067645632010 386962025827085010 133783672357197630 148947828750485422) (.w4 147006605236706930 379500104123483530 324052660715196606 150664031909129746)) (.seq (.w4 88175955990089906 416233232918579630 385703587700484738 340098529558861326) (.w4 208929747298233866 98739680261549610 209353389954370530 284681700405876082))) (.seq (.seq (.w4 10491568061744529 12597102827088202 192886605584860506 193174858205566338) (.w4 84489028104688126 151506519802185942 153064046907435338 274231834487230634)) (.seq (.w4 193168557365598002 274274870064256382 350088116621875969 84937193913526918) (.w4 85642040945874994 160515943889703122 193168578841875962 243312622626084222)))) (.seq (.seq (.seq (.w4 280283254362542161 386969408822783242 281978907621792514 197955646247218614) (.w4 193027343121192766 145176979542322730 494189689504174 39478413829932278)) (.seq (.w4 44261942277505210 258887964892004502 340093508558332178 142784557995339274) (.w4 47359193703711666 329819294184314238 352090860759614 193731408614458610))) (.seq (.seq (.w4 322895352865165822 156300751244037310 258894978718699670 208086417598523966) (.w4 414693388407740222 417088236416472434 44824909645950558 162065130054557850)) (.seq (.w4 72553678093724223 156012065324477138 208930842528649490 193590310270342938) (.seq (.w4 417088236606788094 218468136471440990 142642373248879614 193591869526318582) (.w4 353289024646626 90435521110803698 198662593551468478 143629008792784926))))))) (.seq (.seq (.seq (.seq (.seq (.w4 340093611704525786 148416041771675146 6550179592472986 204993113280020482) (.w4 386960337861940610 385697437263533410 415815255354971642 405715940391065394)) (.seq (.w4 216670210325423401 157990210972489806 18511611979177578 297876780536103574) (.w4 6545656861098530 204993113280020482 85643063457944962 339961928300038554))) (.seq (.seq (.w4 209353055159260954 162065113071032086 244225252944582450 48210722482498982) (.w4 151086192779003806 344740861061694114 339954016690447322 193590765535561742)) (.seq (.w4 193174858205572578 297877154407321482 493317837357058 353289024636150) (.w4 193731408614458610 385699455935910398 209358823072404986 24184353494865714)))) (.seq (.seq (.seq (.w4 150812934256666145 49901328976254698 192464384626200762 8093953926698366) (.w4 44543425863419202 293650124515770518 68473377437849282 193174858205562202)) (.seq (.w4 150774924831166974 334747962335762714 149824039410141738 54120245477578766) (.w4 297883583778723618 44261942260072994 24841521757094690 412298840922456082))) (.seq (.seq (.w4 493043187122702 193731408614458614 87191424940445878 149252817357963910) (.w4 69175166678019554 417081609476320634 162065112878351022 324050689154392079)) (.seq (.w4 244261492461998162 414969077946982414 22733693680815294 128423694850130582) (.seq (.w4 69176777017592266 385703587700485686 193590804180964878 193174858205572578) (.w4 417651225217275698 44543425845986722 162065130054557850 217897554262174270)))))) (.seq (.seq (.seq (.seq (.w4 405117698611546326 405399237975541298 193589038844816834 162065113069987266) (.w4 266604360431376178 10633134478793694 250873439989465386 160653546289431566)) (.seq (.w4 193871798116226394 50736210574381026 66077696046859362 71753912614922) (.w4 44402684023473386 140813769312903322 414693388239177050 288764517762930034))) (.seq (.seq (.w4 54122470114798113 107598622628319642 281131901297299422 208370662752848426) (.w4 493167859537690 47359369617147126 18508330486007050 394147832723997030)) (.seq (.w4 160234060772479230 380496412083946134 24149207568814250 44543425863425650) (.w4 297876806317449370 193174858205572702 90259943732089342 88041974189723362)))) (.seq (.seq (.seq (.w4 91558315465837554 361910297563435374 68469950023143886 409487750488590226) (.w4 22729669306814718 274227732791100054 145172070005811774 207945894942285978)) (.seq (.w4 193590765535958522 414693388612343170 417644872724321650 124485918735379007) (.w4 76070723796282022 197953623292847550 198515173160326938 274274869980894734))) (.seq (.seq (.w4 405820930901221485 331371332150169046 72140435686718 145179814158336006) (.w4 193871802411193690 150239483259851050 415814817268309470 193174858205562782)) (.seq (.w4 117270250027291134 259320026071109374 158684784566274274 199078093134303622) (.seq (.w4 322934813902051646 117731536974589494 85641400992468698 118291970004291494) (.w4 319556388354467642 22512302 0 0))))))))
def a1 : List (Nat × Nat) := [(2967,97315839492142),(1728,4746588983616489804723308506365980),(2703,608035433020399662),(1948,1085480221883474055),(171,8568510944699775133426034030515183697102683241036282870500551703983046748792089372550857181137271723667113607173)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 416517503851627181 150243331233226354 380492009742602582 208086417598517218) (.w4 193871802412242750 193174858205572578 417088236416471550 143631516056923742)) (.seq (.w4 161076067841153826 244249917528147830 298016551618684570 106752638503028030) (.w4 74799107608542 390628622430575954 69175020400748698 76211671439443894))) (.seq (.seq (.w4 274233986450526682 198516289752205326 154604896364466610 192324166785768926) (.w4 193871802412242270 193174858205572578 417088236416471550 352304591634640478)) (.seq (.w4 209353389947160962 347739838985737586 347694600024952969 415813855180560178) (.w4 86777067962410651 415813181076998558 44684167639533018 44543425810728354)))) (.seq (.seq (.seq (.w4 162065130054557850 306292366256312230 86487702794478126 244262317193367990) (.w4 415814817273546118 52707772361938630 50737228204672634 293650128810870082)) (.seq (.w4 140812158689679042 414693388551259482 406561795516339570 234684595951182237) (.w4 67207027774004426 154323232417843082 193174858205572578 145176760466609970))) (.seq (.seq (.w4 69176558043996434 392137741617540474 150812925532907222 150380078691979450) (.w4 413283548113342614 417081441969841602 415820718742383166 197959048117299842)) (.seq (.w4 133783728191772478 69457822797858734 122373374365478350 381050497184761810) (.seq (.w4 113795349768771086 150350736681931262 143623906303739918 414693388468956450) (.w4 417079818236925298 386963765463689790 417644872768359586 244676720436031018)))))) (.seq (.seq (.seq (.seq (.w4 349806873590831830 106198402975469494 205977764560703646 208086735424526058) (.w4 44684167634818398 44543425809416514 412296384350331034 69176558024338050)) (.seq (.w4 122373374365478266 381050497184761810 209778316827104782 340102751372251042) (.w4 149405456199659018 224971089331298426 197959047971146942 209350486770002494))) (.seq (.seq (.w4 417080492575764062 122835019228319626 380206892582243389 105772771874123334) (.w4 229195571896717454 150527825633680638 209635049846020894 50742124647225150)) (.seq (.w4 6545652566000962 204993113280020482 48206887007753602 149264761838708378) (.w4 193166779327786466 208937491074716158 416797312456492355 399353298488334402)))) (.seq (.seq (.seq (.w4 323489714887405114 128004591942829926 292526616949624902 199356866450624662) (.w4 145596434458940982 90434447029902538 120686268287354814 110551988019728090)) (.seq (.w4 69458251978313110 388658203104839598 412303063193954946 197953340077321594) (.w4 340104752977483582 139969808228232714 380496545472523818 353392334016542))) (.seq (.seq (.w4 44261942241330418 193728625393082522 216529519117701630 157708061694042090) (.w4 142922160125324574 256502136464150998 131247227912395314 128848565870071414)) (.seq (.w4 70020299988077786 248053922897923806 382460298809644670 209353411469053222) (.seq (.w4 414693388407740234 415811553033393970 193169815726394270 386398842913395198) (.w4 134197243446369402 200904884258540618 380636200597793034 160514298906614514))))))) (.seq (.seq (.seq (.seq (.seq (.w4 193590817076090694 353860485451806 193731408614458610 193169815984474526) (.w4 127726470347461118 92116064190401058 208086735426095222 103243637270187914)) (.seq (.w4 242710880524766142 204996897493422250 113792519635013926 259313583620299698) (.w4 208929747298227582 157003571422338391 264517576147142370 138841747922293206))) (.seq (.seq (.w4 154472048907849798 162065112864069426 34133631134838242 141512684871953970) (.w4 405536539489280066 92396748972695322 70019011568668158 256356721723908086)) (.seq (.w4 383023192814460254 103234175622645686 242703450360844698 193027347432281594) (.w4 417651152132314502 19219757593990854 66078215771979790 204993113280282634)))) (.seq (.seq (.seq (.w4 413280348462451874 193588995896054098 249469887785283150 162065113038134474) (.w4 115760099673021171 208086752605964414 415813181077002046 341642170746051927)) (.seq (.w4 109991249987962198 55106339907902214 42581154093796434 414693388407738826) (.w4 142784557966366066 297878717534642590 293650128810870614 413280348462454466))) (.seq (.seq (.w4 42581154093796434 414693388407738826 249469887671375666 158513025630803314) (.w4 154463750810444190 162065112864069426 142920905019862498 160658897486153466)) (.seq (.w4 160515896798153494 340101381538644902 353860399083018 193731408614458610) (.seq (.w4 193168110689784102 55111416252673506 243238806096912658 45107406765883738) (.w4 99861565330231662 255372491343072042 264525350133636890 306322352650530166)))))) (.seq (.seq (.seq (.seq (.w4 70020287265181766 42574771757325654 150099175109366218 259313536166599602) (.w4 19212275680084154 44685503320489986 204993242361303070 417088292410821794)) (.seq (.w4 193731060628395366 193174858205572578 417123420788560382 76072132289038425) (.w4 209353364232279830 417686370677763594 160664202001191321 145175080877231038))) (.seq (.seq (.w4 417640608034663974 70020454896834066 193731550259256662 417079947116483974) (.w4 193168110640499286 380531673816175102 160651845146324329 158553130819324794)) (.seq (.w4 379792600197173714 86628547754796158 42584701802842518 413281542426792394) (.w4 162065113069987266 417079947322267442 105771344982939334 149369250753877794)))) (.seq (.seq (.seq (.w4 414693388610121070 410924657655354738 347696567101892233 379784473965571366) (.w4 75789772824451562 340098490913853350 415815285404675594 51861779624570446)) (.seq (.w4 193872150259507350 57078682297274878 152490492678184782 93944831394254998) (.w4 406672781747489366 192605122082047162 47644006029792622 208930696692311490))) (.seq (.seq (.w4 70942136937926 211563826981778 411868283310779702 145179676441247762) (.w4 417079947119372930 406701102810207942 233422463942987993 406665742303955542)) (.seq (.w4 414693388421240610 194863742303409522 293509614660955590 197958889172439070) (.seq (.w4 193872150512734210 30616972174791166 156712196182450550 146167793893577034) (.w4 138565985407015406 298294831051639710 282961325451186526 28542470))))))))
def a2 : List (Nat × Nat) := [(2470,725153761336737820),(1877,166236155552997983852224592),(2963,9060433966),(2967,163213841003961410915459152),(2703,8855355995816500781102),(2698,1064699465298614878228234428462),(2919,435807487857599288360084963374),(2889,8855306435879634591790),(217,1281152550878820412908739641987131953659053770917121540606227752056985030517656617190924934652341896639617189146701905925)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 283520439881502957 93944831316006442 386964710129470038 293520442353715214) (.w4 59039833795661530 145171198144873206 70375187351470 411880030411238018)) (.seq (.w4 205136501087481142 192324166795990522 193168093494973794 415813855181215106) (.w4 380523350363410434 7530462859437133 106754227633066470 379784413817278430))) (.seq (.seq (.w4 70019716138736106 380777113931155390 319549374495787606 380492009742602582) (.w4 208086735427671546 340104752962410302 208929747298233866 380531712410594858)) (.seq (.w4 195695587337773485 57920037021351938 47928143722390674 85648616607911922) (.w4 142928460834605070 207950481907322790 192464384592516898 194863742239184258)))) (.seq (.seq (.seq (.w4 68614291224334634 308995488999613890 193871785349681182 209640109047744454) (.w4 387945014893676666 209353390058051082 144191597842470270 29907890098777678)) (.seq (.w4 86491907663531998 203442243629156738 207941853402302562 139969782472578554) (.w4 124628940929707562 193590804191190494 13029338606440958 143628815381758906))) (.seq (.seq (.w4 351850217544082 267340563960889794 161081376281006338 76352902853364902) (.w4 387952316317115814 416518654974166942 156153107678302682 209353055050600746)) (.seq (.w4 413281551053165926 162065113069987266 417079947322267442 2745653794941502) (.seq (.w4 412017602506851910 192324166795202702 139969322896397662 3308613215137322) (.w4 14990112320455102 642679626858502 47646200552818118 193174858205562042)))))) (.seq (.seq (.seq (.seq (.w4 353392251179518 123052191029593534 88035359981899394 318282178818019290) (.w4 212450362008732742 283528110796245586 150664057688097430 214984861017378822)) (.seq (.w4 208086735426094470 47651251639621450 52002521462812238 19070464432342434) (.w4 145179676440985610 88184618741864134 409618570959195566 414693388615353530))) (.seq (.seq (.w4 407687695423182194 319694974063414621 12596402631023906 209353368526460742) (.w4 162065113069987266 387945014883194674 387841635129300490 152912705143251721)) (.seq (.w4 141936594193420454 192324166732688118 415814821548070242 417077000941801474) (.w4 145179676441247762 120684988458014406 416513896399439798 162065113069987266)))) (.seq (.seq (.seq (.w4 407650688842307378 645930951057934 205129319810008518 340104851606017414) (.w4 208929747298233866 408776336582150599 414834499525485450 67206727126295034)) (.seq (.w4 208227464212842398 193174858205566782 504192834803506 205129319810008514) (.w4 120684988428391814 81007135888443318 197953335784441790 291082998255128578))) (.seq (.seq (.w4 159530532584489914 84938757238886706 193731060832864182 380488200144104930) (.w4 414693388615877962 52002521469228402 416518856837636246 306704859225068934)) (.seq (.w4 150098625167163762 193587101967126986 208930696692311490 293509618956053054) (.seq (.w4 193878601356218398 126455413286867454 318282148890742750 208086735432920550) (.w4 154460104304821346 214982481704719742 47651251484690334 193174858205562042))))))) (.seq (.seq (.seq (.seq (.seq (.w4 51721037755258674 416518856837636246 414027234655802758 145456053630341589) (.w4 198940323565342930 70020300028971886 131945456349810418 142779172074097138)) (.seq (.w4 340098542454380026 66077799129099786 145179676440985610 413280348462585542) (.w4 193168110644701450 209640207910638078 113405396802148146 69175089100828253))) (.seq (.seq (.w4 280562989938577662 413417542807920554 214980948198493334 23294148324040570) (.w4 193731060592483250 47651251639627234 45669896955692130 42575776777961490)) (.seq (.w4 193174858205568606 353392445036338 205129319810008510 113411942348952966) (.w4 266348477839251401 318279000425959390 380490150071834598 19071134464677574)))) (.seq (.seq (.seq (.w4 416513896219871134 162065113069987266 51721037755258674 408042877278170702) (.w4 89584072837009314 214842899262540370 145458505721261558 37655840400414666)) (.seq (.w4 415814821562095394 52002521317181046 340093440042928030 50742240610954762) (.w4 145179676440985610 417080492576413382 281970291808835687 208929240364812830))) (.seq (.seq (.w4 193168093494711642 14990112320455102 145179676440854534 233415961414145414) (.w4 37695152182073114 15556180806406389 2745495600439966 233415961298273442)) (.seq (.w4 32446697913913310 208362562591204182 192464384593696538 415813180870563170) (.seq (.w4 39478147885764610 15692811936006238 113376629024817154 47641733805053362) (.w4 193174858205562042 51721037755258674 416518856837636246 318325742574179718)))))) (.seq (.seq (.seq (.seq (.w4 228069526216708189 208370207748855750 76534556995042 353619737118134) (.w4 205129319810008510 340094234446861702 208929747298233866 147425132909991879)) (.seq (.w4 295766791913938706 32300192172286506 142782247250756482 493335012770702) (.w4 133783672230184386 214980918333212590 414693388267095966 293509610365846946))) (.seq (.seq (.w4 197959189644121798 413282010577965370 286014726154950002 233416107424288722) (.w4 142075239804637466 154178882742197698 206815429352435214 336159950076319686)) (.seq (.w4 214982485796922198 208227464324908958 47644040387171710 54817786474595214) (.w4 340100487919241670 417081922799873546 293509610365846946 162065134349651998)))) (.seq (.seq (.seq (.w4 202034722967203270 416516056765237166 347696326530868055 92968920288659842) (.w4 214985118612001018 208370503774438982 192605122082051866 417077000974701934)) (.seq (.w4 19070464442827074 70847681200138 51580295938639286 193872150259507350) (.w4 340093439920246686 154322115961761290 193174815293514582 416518908436615678))) (.seq (.seq (.w4 142924891586594379 233419685079623322 56651170590567158 209353364231755510) (.w4 11342095992565290 293509610365846946 140673036119642142 414693388267096518)) (.seq (.w4 412296848166819186 56691736891559062 414693388439723621 76744774063474) (.seq (.w4 51721037755254198 272542464874944847 133212914091625994 147992424841676662) (.w4 18659526417516954 18689251882373058 0 0))))))))
def a3 : List (Nat × Nat) := [(2703,131954348449838),(2959,131950455668782),(2755,650688677868522272217571315163679158706209),(625,8855495597510754361390),(805,594282250775944677648499064864),(2941,10749994031904845342567425942741006),(2261,594282249705853365290401120288),(402,594282249705853365293488128032),(132,85977890464120807504153852169787456270413191132215937370643849752423147088853147518860779315194533364702069962558288418906046476)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 193027347432014353 42573672239935018 409618570959203782 118715875006157090) (.w4 340100488176013758 353392445042186 205129319810008510 380490176035493254)) (.seq (.w4 113366733523195250 24277999516485194 287320369351430526 326726745822925206) (.w4 281979470398033418 57073932907127070 197951750642796438 192886605632837402))) (.seq (.seq (.w4 15696630532871534 51439554196341494 412292046242644394 124635546505383642) (.w4 340100488028425518 88032847690411530 154319225328831638 193174815293514582)) (.seq (.w4 352378462082866 416518856975779262 326761693998683526 152912112199997369) (.w4 92964277240664446 285770264114826238 208086735416790538 417077000974702398)))) (.seq (.seq (.seq (.w4 32018124731917762 140809426910118334 352425889435574 142643361038927294) (.w4 416518856837639654 193174815293509922 347094783216260914 215258939923701662)) (.seq (.w4 19070464443875342 412574066749418950 380493512980892822 214982481502088674) (.w4 326734523923497038 209347583058970230 47640921895667274 193174858205572686))) (.seq (.seq (.w4 351944846415666 205129319810008510 415813180871355966 31213483876750686) (.w4 357264113633141209 51721037769543746 284819074755004078 159669319838535789)) (.seq (.w4 133217754514524450 284787189280878094 2748678166745050 407792844843713698) (.seq (.w4 326723597688047202 124626668796314130 133773454731841982 387944997692836150) (.w4 113370105303074830 209353364222058078 415813180870038874 417077000941801474)))))) (.seq (.seq (.seq (.seq (.w4 3309106992579754 145179676440985610 88035591966627526 414693388615353530) (.w4 113405607272191346 389354618911135717 82970824693319622 69180363615702254)) (.seq (.w4 72562087725312582 159813476438060410 2748678149444014 57633275074649798) (.w4 208086774071498518 192464384594089790 144198246431266174 42016305743997502))) (.seq (.seq (.w4 54817833685550710 145179676440985610 88035591966627526 113368348667872442) (.w4 340093560231759370 208929747298233866 361880981464356274 412013693737042750)) (.seq (.w4 147425051077319974 13442541200937246 409618674274217486 209351727798882618) (.w4 414693388612343166 415815285375702386 361945937218568638 91130360636838081)))) (.seq (.seq (.seq (.w4 208931160546552566 162065112878749466 128993970857815594 153064364556486858) (.w4 193168578841881250 79212711203771774 141516206758501953 386970383701838418)) (.seq (.w4 209347398340643018 144198246480680294 352425877122638 205129319810008510) (.w4 340104851606017414 208929747298233866 126491676793048998 159249134642604789))) (.seq (.seq (.w4 283517394983783946 144327714091509806 193027343121192766 193174858205566334) (.w4 417079947322267442 352425705286206 51439554155972030 293509606070747562)) (.seq (.w4 193878601356218398 113368348361953790 152352190315144023 282955136617876050) (.seq (.w4 318287461665539330 193027343121192766 144198246685808002 202041392714033726) (.w4 51861779539755026 193872150259507350 414693388615353530 140954970617746802))))))) (.seq (.seq (.seq (.seq (.seq (.w4 281972223624580246 283527479357540946 209349107868832174 193590305959777626) (.w4 193174858205572578 17533429131581234 15693808352428574 211563694456834)) (.seq (.w4 416518856975779258 267015942616061318 262550640134789774 199503419517373434) (.w4 152220180196559158 13442541355078138 385693301202026854 159958976830576138))) (.seq (.seq (.w4 209634529970426326 340104752962410302 415815285404675594 51721037725767278) (.w4 293509601775649526 162065134349651998 306850797899157406 193731129350102942)) (.seq (.w4 193174858205562186 51861779685904894 315612452810956199 301401140507642450) (.w4 2744765431878062 55381956410672290 208082118439017650 192605126361159486)))) (.seq (.seq (.seq (.w4 139969344372151662 417077000941809194 58196233531097106 293509610365845598) (.w4 88037215474749470 414693388615353530 140954970617746802 23299666131782806)) (.seq (.w4 57073383362990374 209353389913083814 413280580390557042 113411942552383018) (.w4 108022334154150381 273954160557498922 270150241158497806 85641401054728178))) (.seq (.seq (.w4 416238245223665574 208366183001828086 139969318601430810 414693388615877962) (.w4 66077923719840066 633531346649098 205129319810008518 159538555366479238)) (.seq (.w4 209353055159265854 160231844936101318 193590791291604118 108063896247669246) (.seq (.w4 140951208449085657 353254628208170 44830836692813246 205133846480617490) (.w4 193174858205566342 153299721356120574 46244074023890358 62559894720946458)))))) (.seq (.seq (.seq (.seq (.w4 283516196760657950 160232927135475722 88034758706663862 193027347416291134) (.w4 340104752962540926 415815285404675594 64399012755084706 54817833698788450)) (.seq (.w4 634686692851722 59040976254993862 211563694456834 205129319810008506) (.w4 88071429173751358 142499745998246213 228069495916267694 208227460129825298))) (.seq (.seq (.w4 646046877554050 50737447248004550 293509610365846626 68615442081714206) (.w4 414693388373001402 209358823029016766 69175359971995178 416518504660413818)) (.seq (.w4 153767317617443738 413280580390160838 390340205674993458 41733104197643066) (.w4 2748699961660850 197948267704555494 192324179681285914 47652329419511134)))) (.seq (.seq (.seq (.w4 3308535753807470 414693388267095966 145316226596671842 380488556819718010) (.w4 17522399653204242 205133846480355338 70021330896105022 156013564247870702)) (.seq (.w4 162065112864065990 417079947130246962 129555354385426847 233558605806111394) (.w4 104076388696395462 155738647576645286 118718941413321118 208368197455251470))) (.seq (.seq (.w4 156582226283534106 283520104991106250 51721037724320286 145176635747016854) (.w4 133774743007725878 198522066467490046 94377214212118010 402451537627917046)) (.seq (.w4 94516835017888078 88036060318992302 208929747298227582 306709042757185086) (.seq (.w4 193174858205561202 155418733665915390 104076388618017038 155738647477292710) (.w4 147602944528685394 0 0 0))))))))
def a4 : List (Nat × Nat) := [(2023,7200572360334296331623799490027599),(625,1080993114930339886),(1599,8855495589264484261934),(2179,160187652296343005298171933),(1048,157627115354492925096930785671057892585761145121311693183130813738592490931410414911582122506147913511581799227318277)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 85641401059053769 306741915088787710 69176910204964726 409625112109453666) (.w4 402443617821853598 88035991363195218 50737069306741278 51722613961326610)) (.seq (.w4 193871798072189078 205136501109239266 340104869134140746 208929747298233866) (.w4 107033881780062663 142779198081667438 160375038785692814 273952481164726658))) (.seq (.seq (.w4 148136061445935110 72699260050936018 207943940534503834 192745868160341786) (.w4 205137578939323754 23294148463625546 193596095540173746 414693388267105762)) (.seq (.w4 76215725974295922 132649178382141366 144191958825895870 273980918104135494) (.w4 307019945391238485 195564904259454502 243265133068226566 142779210611364306)))) (.seq (.seq (.seq (.w4 68620806349198722 193596095540167318 414693388267105762 134199571176691058) (.w4 144191958825895870 55392881770993478 333059619291863810 369659668603153906)) (.seq (.w4 383441415303925478 193589313838192458 144197237134529906 365853622199228210) (.w4 104080163822437182 46518638697057194 65948087059550214 211563661296734))) (.seq (.seq (.w4 92961782121571522 51018733500827738 193731503023915338 47645900110368650) (.w4 154467006321199006 42585702579251838 162065113069987266 382174769266235186)) (.seq (.w4 140673521455140866 52010402812960363 193174858205566342 23298314432221694) (.seq (.w4 306745716164043287 115201745550508050 68610824908377578 249462087994771390) (.w4 341370441346650406 380496510806338174 209775615352706554 414693388612343166)))))) (.seq (.seq (.seq (.seq (.w4 144191932849919346 13025370221555278 193174858205561786 224946402987938302) (.w4 208086722417592338 133597748784336778 91553582437313254 208086735416796886)) (.seq (.w4 156010355896954338 69456761946712638 132647842416372334 144191958825895870) (.w4 193589313838198350 307060391249122674 127722064652869429 307022007099399050))) (.seq (.seq (.w4 214984757786907090 414693388421240610 69739520817178890 69456276310141586) (.w4 209641217175136878 193589176290973514 380490175798515058 90012298156682794)) (.seq (.w4 208367892466835254 380486649864328986 382174769281052202 209780928096963082) (.w4 281164715104079874 307022677053215189 88035682242203174 209640151953639542)))) (.seq (.seq (.seq (.w4 144198212257912650 193589176290979406 380490175798515058 60737178296888874) (.w4 35685858973519922 54541744858408346 193592659622692230 145598878470706562)) (.seq (.w4 51030067708766782 66077923709355282 494417355931658 193872150397650370) (.w4 193174858205562750 223527710865560062 151508744560642630 88043980242356354))) (.seq (.seq (.w4 11617201622161126 150109220898801066 9793867756023358 380488560857001550) (.w4 293509610365847382 67489542174871582 414693388407738838 413598669934105970)) (.seq (.w4 270147002730746321 145182330832236010 154472104565482006 51023247265443298) (.seq (.w4 414693388615877962 413598669934105970 283098356300454061 414693388362780110) (.w4 208929515544456782 413280580390163838 158514236720615454 89583773018563114))))))) (.seq (.seq (.seq (.seq (.seq (.w4 92547412367977922 76633883904772014 47644023014623686 93391978961645134) (.w4 162065112864067922 202041354369308466 136457507481030686 289712197982686938)) (.seq (.w4 160512769896943258 413565749065883134 51721037725763094 145182438330144334) (.w4 145598848306976366 414693388271818438 209632889443517866 415820520935197278))) (.seq (.seq (.w4 413280348669939882 193168110883635478 268011984230355454 160656681369149646) (.w4 261287155229986782 120835647527398850 69737536486312510 51723438668054538)) (.seq (.w4 125760664937114858 208086774075297822 193871802426922782 156010355734162954) (.w4 208929425383041598 411028780576871794 413675241922301954 382458963246129402)))) (.seq (.seq (.seq (.w4 142921382722342446 160654529836424482 120695064395714234 145456040429422786) (.w4 383447866285950910 151516450050353774 13863027015090254 208086774272298918)) (.seq (.w4 192324179681285918 205129289602241886 3601461390935370 380488560826844278) (.w4 154472104565485098 193597143377456610 3630366355035506 340101510093544193))) (.seq (.seq (.w4 193588995960679946 307060391249122674 293519037876209085 32440556140040222) (.w4 416512706442232766 193871798116225318 205136500857581026 414693388615877962)) (.seq (.w4 51023715558692210 89582204144025878 153765861621960182 193168553071417122) (.seq (.w4 145605621569360382 18515351969704510 192745863933272598 413280580390557038) (.w4 360679428895739946 32585421122637969 208931147613537178 413280580390164250)))))) (.seq (.seq (.seq (.seq (.w4 197958962184662570 149227929344610306 153766080882879846 415821521711077142) (.w4 414693388271823422 385697145040082290 197958962024879934 120684988665892866)) (.seq (.w4 31291387272431542 306183432126138098 275497952257704774 91554209516687542) (.w4 233417439118437134 361776088427997986 208086735426095710 143064100237154122))) (.seq (.seq (.w4 414693388271818438 415812412076660082 39207075100699198 88174697216803526) (.w4 409618570954214830 412574066792401262 380768828895989146 417079947130246666)) (.seq (.w4 411868283310778378 392446488443815442 412295417972200838 208931190411700946) (.w4 406770265942593494 228773119060674450 122516542788667846 340104753162956350)))) (.seq (.seq (.seq (.w4 145605660019076618 380496489356394774 774599835190362 70942173244858) (.w4 162065130044205970 209353055159266758 389327557267494706 149821539724495346)) (.seq (.w4 224971561823703190 307031447701491650 17805429359062374 124485862553224722) (.w4 380765276893548574 385703669301054654 198516290037034426 209634529785872486))) (.seq (.seq (.w4 209353364232279842 193871802411849546 144198246431265278 3630250594348622) (.w4 145881740431395533 65519968907235714 158545142205580290 408633357168346870)) (.seq (.w4 98027343723567610 145456040437549626 382181228913035190 293512462580262374) (.seq (.w4 3588825328846686 209634529967801674 209775615351396130 414693388408001918) (.w4 415815285375702386 3635602157670402 89586414514147741 229510453012139958))))))))
def a5 : List (Nat × Nat) := [(2703,16107233326),(2959,10478358669848861843485),(625,1801554211969933447),(1997,1071985365919785006),(25,74222337007662),(1630,8029482984557315978609446922783847284062106336419001140970916077571313748281133342725)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 142921734989611281 393433776884887102 125753376465555630 319550525449117298) (.w4 3597015927034198 208086752606361082 193731060628526910 144198246685807102)) (.seq (.w4 355256715930709582 93109705021656098 208931160307995058 162065112878749466) (.w4 415812412248227942 380768828895996478 387945014893680454 417079947119367690))) (.seq (.seq (.w4 23581902481953111 91554050571571126 388513368047430390 208931160249535990) (.w4 193027347432019738 139976044521133426 415812411894992938 69184160120384062)) (.seq (.w4 387945014893685414 18801182965306890 392446488477237926 193731069222916438) (.w4 323638392918217214 388510593368922730 69737562297405782 380777113957895406)))) (.seq (.seq (.seq (.w4 207945697452952766 208086752607540730 139968378004117310 380496528038506026) (.w4 136447315462029414 207942892680850982 156010355556031410 162065112864067926)) (.seq (.w4 212772587856402226 274377356554601117 123509659550815882 76070757856644694) (.w4 409198828057725058 192746392149496018 139976087607252334 413280348285374506))) (.seq (.seq (.w4 125755111658293854 19081541296132434 51721037759054506 269025969041252502) (.w4 193590804191187286 31001270588216710 151514327959806158 106752638502900182)) (.seq (.w4 212447557451059166 92547412367977382 70300486523752158 76211688624949174) (.seq (.w4 194856964844230434 3596419167490342 193166963825912074 384008368430590526) (.w4 417079947130246766 293509610365846414 156156453351264286 193871798131955506)))))) (.seq (.seq (.seq (.seq (.w4 111396274403774974 142788603751370482 160652077308517826 142922177305191310) (.w4 212454828773414538 80856494203153958 193731503024313850 369659625480590754)) (.seq (.w4 201195851193322078 209634654688450126 352821214384130 193872150397650366) (.w4 151516393971714462 269032364429086750 415815285405062974 193162312434785202))) (.seq (.seq (.w4 138842425379361278 416939157935298562 416798884565552074 93379433277755434) (.w4 6979195508822354 52425193349644306 205133846480093186 269032196748416390)) (.seq (.w4 12178558189246270 162065113069987266 45114750158214962 283522664981402062) (.w4 12183308264739070 110551700219440362 150099174958630830 145597203189673326)))) (.seq (.seq (.seq (.w4 3596419167490342 93391978961634634 415820520969802066 144191954361985698) (.w4 19070464442838606 51721037759054506 269025969041252502 193590804191187286)) (.seq (.w4 125753329010546054 120403414744862199 120970238754625586 70020274221549942) (.w4 415670480488433582 140811110617651690 207945804556733942 208086735427671546))) (.seq (.seq (.w4 139976044520347422 47639749562273794 340104868941209054 156153004388462090) (.w4 208929747298227582 240699114861701694 249469887784619938 126037561284427878)) (.seq (.w4 120687157590302518 209631313202186166 156156453204596554 193172581736453950) (.seq (.w4 417079947129590270 258750769901973002 46098161063759878 301389337793601158) (.w4 160376975850407762 106191247832195050 7679210433615938 256358173645679334))))))) (.seq (.seq (.seq (.seq (.seq (.w4 88035188178095658 193871802416302494 249469810425140642 47645900067373158) (.w4 414693388422421982 76213789180365406 130256121136220730 134204858195185298)) (.seq (.w4 383441415303924234 209641217175131978 92543477908181462 240736097509386814) (.w4 193589180678870834 11904666874122750 151504015875976558 281126979282606778))) (.seq (.seq (.w4 156156453305518662 209359742198426174 193174858205566334 363572846197805566) (.w4 86767730603659250 4857421318657518 10351818366190358 335597184819987006)) (.seq (.w4 15129926401328982 70383776891414 293657997232243954 208085279273460286) (.w4 139969348667250010 204988449036381738 11893788794623686 56096501424914906)))) (.seq (.seq (.seq (.w4 193174858205572462 193590804191190494 156966713087693310 10485980151622886) (.w4 352057934660567298 287599168514493278 158543935384522402 9510022073621426)) (.seq (.w4 492591964553538 192746031215740146 2467203293058410 11904805428342350) (.w4 340096721499394514 154465782484381194 162065112864075234 103384167529682738))) (.seq (.seq (.w4 398640041868204978 293659844306084414 160520333334350338 197951857965474942) (.w4 414693388408001922 204996764140900646 209353390058045510 302422406390027646)) (.seq (.w4 11752853736195253 409335304908768398 158545163653547026 415811785083390406) (.seq (.w4 48215317899579298 340098048533143006 208929747298233866 269172178307024035) (.w4 160514281725431458 369651959000405362 383441415305369394 324865522890118986)))))) (.seq (.seq (.seq (.seq (.w4 269162527422620850 36240567139635610 414693388266312110 154465782484381262) (.w4 162065112864069426 110692360597876194 209632889455183798 304211125939050314)) (.seq (.w4 16397036374921254 158548501126516722 138142265460328902 12181405949037174) (.w4 128564969201664358 78886057418230994 144197219868412022 209775585287935766))) (.seq (.seq (.w4 414693388408001922 413281529541897770 209353390058045510 302387222017938814) (.w4 81004197974672547 380636238960331070 193731554565101050 128988611001553406)) (.seq (.w4 382461518627409642 338972358995021470 160518151460557054 207943992271504402) (.w4 205129186588038946 21188364541168030 193734114211987470 16677467584272066)))) (.seq (.seq (.seq (.w4 154465782484377874 417088159092774706 297637293131240818 102538949348236641) (.w4 247068038864243206 138136488650281370 21188364541168246 16679103956189198)) (.seq (.w4 197948551106994330 141805709179295558 204996764140900646 209353390058045510) (.w4 302387222017938814 49475255421928611 251850583728391986 193871763810884666))) (.seq (.seq (.w4 414693388272336966 56225771401319794 44684167862627918 353860215570754) (.w4 162065130137126130 262694091005335234 122233916817877878 272689228181867814)) (.seq (.w4 104642555466420182 20203442540710302 21189635844145730 16678756022682030) (.seq (.w4 192324179763732634 140812184666314114 140667194964121282 327993615074664850) (.w4 197566638293189674 0 0 0))))))))
def a6 : List (Nat × Nat) := [(2963,1105966),(2148,8892384598001464696863),(296,9408924973758619377695),(1403,1557195828506513009087995706238768440964065645871646367749)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 413280348465992149 417088202178888866 208929747298227582 104642555536381423) (.w4 20344180029065630 140812184666315474 327993615074656326 160658231972004906)) (.seq (.w4 16400270728963522 193168110689784102 272726796581016062 205970819636995001) (.w4 20908800871170054 193725387072020038 2469166151964038 37519196084569434))) (.seq (.seq (.w4 417081441733248574 193590804191190494 94231360463671806 51019368982851106) (.w4 633342453678410 193725803428651462 415821564783695238 193167105525219398)) (.seq (.w4 209353390058057294 307265777658959230 67492583101371846 20341426838372710) (.w4 193871802364136054 141805709385082306 2469166345949478 193167105525220394)))) (.seq (.seq (.seq (.w4 209353390058057294 66332887040857470 67496259565846546 235357347729178982) (.w4 382456235810163518 138706314788940638 335175410458888606 21472811484909554)) (.seq (.w4 288309066542680974 115478981228300606 69456078730628170 197529465456634514) (.w4 37508256791597522 197956505147871702 193871802427316038 413280348414094890))) (.seq (.seq (.w4 269021180405940294 414693388407740222 302416054133396850 17949740099638481) (.w4 169523959206057126 183738084753478774 171072007072977650 181908437286982686)) (.seq (.w4 172338575831667750 173182974992782346 178812281254515694 177686411416638298) (.seq (.w4 176560524393780898 175434654550397822 203722975608248970 174168141707940850) (.w4 173042267569984526 172197894178542638 171353503607362650 170509125921084542)))))) (.seq (.seq (.seq (.seq (.w4 169383286142866602 168685521460073698 182049075986765034 167973708018558742) (.w4 126877605435616182 198797880801168594 380911705277532094 195418583519931026)) (.seq (.w4 328281266295342222 9782623647375514 329119514929726642 160230929771996550) (.w4 193871802411721106 177122426342019974 340093612021846310 204989638790163978))) (.seq (.seq (.w4 209775486480750406 167130876441732818 165301241847157378 164034557205881702) (.w4 209353390058045510 163754418199008638 192604215800697378 162065091360790294)) (.seq (.w4 264802395931645434 145034455107968734 401880800936140926 407929373135673506) (.w4 192748698581670262 42573569307383150 269021408036988354 417080436581799742)))) (.seq (.seq (.seq (.w4 193168110689784102 249430723242562046 68333915639844678 189512380639544046) (.w4 190494051148830606 211886132199757130 369652925310244150 39483263021819654)) (.seq (.w4 22026986738222734 154460864811045330 417084053106142690 42016035502892482) (.w4 205133846480355338 165300610609517958 193590804191190494 189790312168100350))) (.seq (.seq (.w4 160652987943523603 417080436820874686 42016035502892482 205133846480355338) (.w4 165300610609517958 193590804191190494 70302478578192894 243128132267740886)) (.seq (.w4 188383319529034806 185990292605441270 183034706562716818 131531838184166462) (.seq (.w4 185427278223840342 188664339243275434 162065134346769518 142788097016763635) (.w4 289011517022736198 133915729787818018 115899441292447034 178390197583809746))))))) (.seq (.seq (.seq (.seq (.seq (.w4 180360582609966042 189227310666552338 404976136566155874 278735494279926814) (.w4 160230929771996550 48215202077020066 209774872319038454 414693388608545042)) (.seq (.w4 51439554328471818 35115208137180330 293509610365846046 177686995557093406) (.w4 175434650255954866 174167969936380782 172197584941290310 170508683539845906))) (.seq (.seq (.w4 168679036059849438 167553101960909482 166004946469458578 384008376786948706) (.w4 165306906949391982 164316045211014506 209355223760835126 163330852624608846)) (.seq (.w4 207945516859200022 175857532750729754 193589820643677554 12600864054546942) (.w4 320252516390601002 286622072087187354 83670917283254058 70020299988076582)))) (.seq (.seq (.seq (.w4 142782281608138462 131523372822236886 192744889048174030 413280348413171054) (.w4 369648484579999814 202040383539451478 150102572529817414 193174858205572462)) (.seq (.w4 353516628410690 205129319810008510 193590804191190494 146441799928321414) (.w4 131559411844189678 16396151527382397 333481625596530654 110834459436588706))) (.seq (.seq (.w4 154463690973195818 297876935302917602 414693388608540842 51721037737825650) (.w4 269025969041252502 193871798131955506 177121958194909694 135848770944176730)) (.seq (.w4 69176154293085446 158549201014426694 79036445606358386 415811552956450750) (.seq (.w4 384003708134960718 197958004247828078 340096571250512042 193590804247162378) (.w4 146443732663604594 62598042550078958 12598086150855121 414693388261196394)))))) (.seq (.seq (.seq (.seq (.w4 413281529541897806 293509610365846626 269025969059991582 193871798131955506) (.w4 36670221704204798 132227708605759706 193166916882731066 352821103373794)) (.seq (.w4 165300610605450686 209353390058051270 131524128703452542 32021994169467791) (.w4 193166216725207986 10453773396021758 286624241049993562 111395961936611534))) (.seq (.seq (.w4 248053922897921990 124344214611758950 328001397652528050 131524085608154686) (.w4 11330916209857450 200904343167500298 293520519926715990 145181446276981010)) (.seq (.w4 2464377226466926 197955487345612486 193871798131955526 193174858205572578) (.w4 417088236416471550 307309262058393506 193871802422984774 31006811333530110)))) (.seq (.seq (.seq (.w4 142778682358834522 150244731449053598 192324154002706914 145175665073657202) (.w4 417079874221969126 355296090893915966 209640109047744454 203156894673868342)) (.seq (.w4 387945014927625782 94227547488065034 144197241665817790 150774413689427450) (.w4 340098529524657518 208929747298233866 149822519000212827 336442343981646034))) (.seq (.seq (.w4 134203071637296694 116462399835539578 382887957465993246 208931199001628674) (.w4 141797965352736574 114777479936290382 323673728413799002 8663685893399285)) (.seq (.w4 150244267479604986 54678728594892794 43841271672013334 211108425051406) (.seq (.w4 298022332653572578 209351444303257874 193590305959908702 340104752962672002) (.w4 286240266 0 0 0))))))))
def a7 : List (Nat × Nat) := [(1174,13691314207),(2390,9371648625211813478431),(2299,42540448193902070044738603177168183327),(2183,57450385845587147307106976310271699414929922964964891572605498507827840417797)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 208929747298230813 114775865285873546 241409356190264874 76072531731885622) (.w4 390627582725785526 141799408466209406 415812412076666446 313079405804690127)) (.seq (.w4 72554760135843578 48355711798673670 161219708501295106 307309396399695598) (.w4 193731026283865070 193174858205566342 145174221978931710 415811785051278802))) (.seq (.seq (.w4 385698471261737562 208930842485138778 162065112878749466 307340535022292874) (.w4 385703574697611409 307301450734047530 114774297459232798 413282023513069050)) (.seq (.w4 162065113069987266 165308908596172594 409342559195800559 140953192536674010) (.w4 386970212063578030 209353055159266682 162065113069987266 165308908596172594)))) (.seq (.seq (.seq (.w4 9228322716356638 316738713352738510 150239319717913066 193872279264891354) (.w4 307301781446536782 193174858205564958 405790742629913086 72561945755061718)) (.seq (.w4 208930842621188830 162065112878749466 307340535022292874 380770190440078113) (.w4 228920230346959570 208086752607540730 139968378004117310 288835969946562090))) (.seq (.seq (.w4 305479714284306878 209351920991274538 340098057107871074 208929747298233866) (.w4 67212747722305102 5277997282690898 409203337691599026 72560442641034550)) (.seq (.w4 141936623967607586 193174858205569566 417088236416471550 145180595669766050) (.seq (.w4 65937564464751135 335170917974081686 409203337743761414 48352323438313542) (.w4 193871802426926426 162065113069987266 165300477576550194 145875255209534775)))))) (.seq (.seq (.seq (.seq (.w4 195978994852102434 286481755644958142 204988449099286078 48215317899581126) (.w4 208930696692311490 11188791536460050 65937345137017426 64849842578063366)) (.seq (.w4 161926531500158333 69175007534450482 208930842716481286 140812802934249278) (.w4 335171373143102986 143626938728385134 335211389302809118 93952502216331749))) (.seq (.seq (.w4 193168591726120898 145180595903074814 305472726426363191 161215465136008382) (.w4 413282023463260634 162065113069987266 347236547439302450 65945780434306934)) (.seq (.w4 150378167379362386 297870900627181714 64822041235893614 145180097433380150) (.seq (.w4 414693388612343614 415815285375702386 323630899043315278 197815033325462047) (.w4 48215318282174938 162065113069987266 407223929037592370 22029915091341914))))) (.seq (.seq (.seq (.w4 86764977255682170 283238527118675878 14989180571681346 297870900598735166) (.w4 205137316768056666 414693388612343130 415815285375702386 144189854323249086)) (.seq (.w4 217623835894950526 193590413371449586 340094191842431274 161227521098329610) (.w4 162065112878356286 326159135767304667 55522414694310166 278313290372941686))) (.seq (.seq (.w4 209356392346095618 340098057108526426 208929747298233866 307345366627200590) (.w4 150811843212286861 278740613972427918 633600056952058 329114618666618586)) (.seq (.w4 205136866173454254 155308759908161218 36667035752015710 197957153935262762) (.seq (.w4 193731060643993406 414693388612343174 417081922770900338 153589661672740366) (.w4 161782044486213618 278734824181280070 145594230983033458 415954588540014994))))))) (.seq (.seq (.seq (.seq (.seq (.w4 37507659520217406 143072385436036578 340093611938353222 50460765634244106) (.w4 197959253888140910 41874348620977542 69175849602711558 78155828203171194)) (.seq (.w4 386962266295045162 140948966383231094 278743229516420530 208227459875538478) (.w4 193174858205566782 2467379641915186 392446488473316942 212384165729786))) (.seq (.seq (.w4 409618570907954486 52002521552065114 162065134349656214 86628255917577663) (.w4 195841143661471374 278312813758852462 193174858205566782 417088236416471550)) (.seq (.w4 11188791522037666 407223929060000338 246506535358796378 56227961742241346) (.w4 415956637043993258 145595807313366890 65939488632673726 48215098854148022)))) (.seq (.seq (.seq (.w4 197959705218854350 209353368526722886 193174858205566794 417088236416471550) (.w4 143064701537293834 328246345158037574 86769246826734378 48356016862202270)) (.seq (.w4 305470720631308474 37519196084572230 161078288262694442 371481520787366894) (.w4 162065112878356286 271560090137830187 140820512537379154 208931190377481258))) (.seq (.seq (.w4 232898087142495602 93946656856414573 229622027886596130 193590305959777786) (.w4 417080453761674794 413282023513854250 289965318678189426 118722978773538858)) (.seq (.w4 316736823706978318 15693769751332394 138696797071409414 161075530778878442) (.seq (.w4 146589430832239078 340104752977093614 208929747298233866 323666083672698410) (.w4 145593603916507641 209351732338562430 414693388289519074 378132822868563314)))))) (.seq (.seq (.seq (.seq (.w4 355444146985576297 209634529844332958 198514498821100926 150212919963225278) (.w4 160796083322430686 154605050905438714 413281542462052158 162065113069987266)) (.seq (.w4 165308869684565810 66648066974655470 193871802266879550 414693388272348750) (.w4 65941889324356978 371516829704323078 414693388533567677 323637393248686398))) (.seq (.seq (.w4 208929747298233826 355020628890657579 48213926472524586 340104753083525626) (.w4 208929747298233866 232543392640085582 217063930982892478 251011282987188390)) (.seq (.w4 192325064506153946 414693388407870814 204990527819421042 153587445704098410) (.seq (.w4 238914073488196022 332353668403109770 378096204060231582 12604356781474086) (.w4 155308699664188010 415821521697052002 2469166262456226 414693388272348750))))) (.seq (.seq (.seq (.w4 18788933778871666 52426254200407130 193871931446460418 11188791536457090) (.w4 774316410732550 409618570954223034 118716646896538202 380918499998636526)) (.seq (.w4 284079129214128090 399347289710336418 66925544398328250 209773699664643966) (.w4 193174858205572578 205130952011487026 197959253888139334 20904462856033670))) (.seq (.seq (.w4 133774902218653702 37511585467271086 371523121840588350 20337076344398097) (.w4 162065113069987266 2467203293058866 65936151107534998 37511585465040902)) (.seq (.w4 273675383061546558 27795968879993838 386958340824567718 64960948839973350) (.seq (.w4 415814778613606718 205134765686329278 414693388272336966 11195006354134386) (.w4 371513797097619882 0 0 0))))))))
def a8 : List (Nat × Nat) := [(1715,77380624486821878448914567),(1736,581894690170783042838998343804),(2094,5152326301326246886944312350195760),(460,76775644590728562359255102),(1977,72544183122373196972015647),(2522,1085480223091433607),(2299,139650929844255),(2686,792319407653467451460663222304),(1783,17678427440191314820748717270557880717894346724251324872089623),(1944,1143988530843344927),(2639,707829530342646426029436781194802033434655)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 165308607561410877 417083898357285930 145884652696414527 251851717816687578) (.w4 12598065031621882 37508256832098594 60026550983663202 50454731039244882)) (.seq (.w4 48202591909380118 392458914150285382 192323818899969734 413281551053296990) (.w4 162065113069987266 323630899300603698 289992466210791011 124765997756656910))) (.seq (.seq (.w4 376969947727334590 281273785632494050 48343329412154458 348114841031083902) (.w4 154604995158934534 192605641879527010 340104752962409838 208929747298233866)) (.seq (.w4 165308908340981290 83531416758297583 324196816804060466 157135619914934226) (.w4 150242184540129690 158685866799468506 324899778632427998 39204206243290774)))) (.seq (.seq (.seq (.w4 192605293700383254 323630899299423598 159385590350414442 193174858205566782) (.w4 78426767665730046 360925637622171786 39619490949048798 211121302210194)) (.seq (.w4 208227459889956474 415814825843692926 417076210614866522 340098529522942310) (.w4 208929747298233866 86487710323806154 143623154827731590 160794386533259646))) (.seq (.seq (.w4 333067182729538134 124626668840491562 198522839690449378 340092525311628814) (.w4 21752946542980618 313216123042469254 193167067009461838 144197241473537842)) (.seq (.w4 78744946347681518 69176558013844094 197948078383245466 165298394279908702) (.seq (.w4 114782061485993514 193590804256592346 165308869684571618 340092525398655594) (.w4 208929747298233866 193585439921708799 340092525141372494 208929747298233866)))))) (.seq (.seq (.seq (.seq (.w4 331086902045091955 193174858205570066 417076210508042750 295910832314950675) (.w4 18930534408591066 492600574150070 39618816300351494 193590284342068318)) (.seq (.w4 162065113069987266 417088236352247602 83109577903604843 86485534038493366) (.w4 275505141953138582 324893507774383210 150239482899402030 12604524425455730))) (.seq (.seq (.w4 208227459984327274 193174858205566782 417088236416471550 76034230470513242) (.w4 244397634657128230 86626138323359226 288872608282816042 298012110708736006)) (.seq (.w4 145173586129260546 388657417078778534 133772432298411950 329403987793612522) (.w4 22035331993376298 86634758248272346 192464384583077790 193731060628395362)))) (.seq (.seq (.seq (.w4 415821564783695238 161080117953900110 162065112878356286 44832116629341291) (.w4 414693388274958614 275535193857529202 244682966270807785 207383945588574838)) (.seq (.w4 204151342893175198 197957295635898106 193871802412242758 165302238513147434) (.w4 340092503730360802 208929747298233866 204183318630565506 340092503580024429))) (.seq (.seq (.w4 208929747298233866 145174527090400879 103381729251365338 279018300662290126) (.w4 274095666698584346 197955684770842054 165308908389471618 323632243386945350)) (.seq (.w4 193174858205561170 110945734590271998 94230949297458770 133742029620712954) (.seq (.w4 286756697805885222 230042475037397026 77337463030006 295900588642338218) (.w4 205417357354280074 197959189643859302 11902194171449946 162065113069987266))))))) (.seq (.seq (.seq (.seq (.seq (.w4 417076218999674674 355295725793880063 360230020430895714 103377915196801650) (.w4 19500657057663942 415814950226559310 161078253907160654 340092503836792638)) (.seq (.w4 208929747298233866 145171228241335979 315190562604261518 336301189894837966) (.w4 52144869434923062 775316799948030 193731060627871402 417088236352247174))) (.seq (.seq (.w4 414693388238524482 137572108335522362 323631895494601558 209351959763292762) (.w4 315186446863800114 134203458202305138 244392776726287926 306045353248489486)) (.seq (.w4 143628836898148354 415813180871090746 150237631928938062 161085967642592362) (.w4 209352058669045242 162065113069987266 200062404000061234 124625174472888038)))) (.seq (.seq (.seq (.w4 274097943391834098 390341482392129538 41351513635624442 375279942361750673) (.w4 145312004698612834 58336314054873014 118155462993969754 293660385473004790)) (.seq (.w4 193871802412242758 106050140804288446 315186447843656854 414693388238520946) (.w4 415815139266473550 197959189500596398 26257417983693402 193168578841612770))) (.seq (.seq (.w4 51168119762948606 417076807505224030 137572108335513938 323631895494601558) (.w4 148279599420215898 415809710547339682 209353389958436210 145173874255365271)) (.seq (.w4 205416378251940254 417081935689225982 11902194171449946 162065113069987266) (.seq (.w4 58485765024225074 192324059507786882 340098057108526462 208929747298233866) (.w4 493923699688579 340098048623189614 208929747298233866 128819327084597130)))))) (.seq (.seq (.seq (.seq (.w4 244680681353186898 310682848216296274 40608763597367874 160796083107995998) (.w4 75789785464767638 39762925349050026 197952193325371206 193590284500539206)) (.seq (.w4 193174858205566338 198522917000647166 39794326145274458 34413818742116825) (.w4 192324166910674234 414693388612343166 139969808199259506 146442401461251626))) (.seq (.seq (.w4 76043563269301230 77354849079078 22035740185661426 150239483205587418) (.w4 209353054811399390 193174858205566302 417088236416471550 57920482927809114)) (.seq (.w4 144196717573111810 355434848625821614 192464912864057706 415814825843692926) (.seq (.w4 193168591681295882 277719864449765886 15982520413128818 360938601916570) (.w4 58194957892911106 249889128141620846 22027072930910194 197949491758043610))))) (.seq (.seq (.seq (.w4 192324166795204402 193027347416421726 193871802412242290 415811557581591038) (.w4 340092503844627195 208929747298233866 81830012167391 118292395481439298)) (.seq (.w4 76080232554760110 197954263467100278 340098048517412678 72554640050564618) (.w4 355015221396975146 208929747298228030 81068691664462 249886069975613914))) (.seq (.seq (.w4 22027072747671538 355019928810362274 148269592138944686 208925602511922242) (.w4 193027347416291134 417088236372825458 20062995928683098 11622299632081978)) (.seq (.w4 633651750567938 308998216244211206 55240136648369550 118294383860453362) (.seq (.w4 150247235371607914 209355533305450930 193027347416290650 340104752962671998) (.w4 208929747298233866 165308908596170634 260023278 0))))))))
def a9 : List (Nat × Nat) := [(2299,17046757407),(2588,334282500808424189144405893149),(2308,7674768878700193702012),(1957,19554156774455932870685),(2190,32070870918130180509505380379955290141),(2559,27406345050915646337961244725183153505884765937693),(1450,3914901235123313050493223677829151),(288,4981080314347805466653),(2359,40805969341469441686495261),(186,40805969273915448416903199),(1983,2738442246926060064134825435832351)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 279188793729556221 292105521265714193 47508405162541414 298011650919825414) (.w4 329124046396139246 192464384593692194 340098057108526462 208929747298233866)) (.seq (.w4 140673452694384206 303643770522083575 289715101260517378 196833341244779134) (.w4 124774617617203674 296890638969801918 193590456171826478 414693388612343174))) (.seq (.seq (.w4 146442401461251626 208931190377358318 390168563551245682 160801889903775774) (.w4 193168591726122490 146442401223742854 18799446874629102 350647471564718410)) (.seq (.w4 103380994590057610 194855251264082334 364300227854276350 279157724019364014) (.w4 192464904114214666 162065113069987266 26292602616092466 94226615559328005)))) (.seq (.seq (.seq (.w4 193168093494712114 141946446638159238 158403666250866431 279157676647059622) (.w4 141942130277941810 413983623418686198 52009500597096410 55674164535306234)) (.seq (.w4 192746379258562106 340104752962409838 415815285404675594 417075622093988846) (.w4 392446488477237782 162065130044200442 26260042145009370 409198844314751578))) (.seq (.seq (.w4 20340924327209818 141939862369933478 193590297550854502 193174858205572578) (.w4 209358784587829182 18801182833317682 197959253888140818 20904462856033670)) (.seq (.w4 69176558272315398 165308869661109626 149959416871158323 251009109513277886) (.seq (.w4 16407542103480486 192746391966908902 323631917204313470 45389036160489158) (.w4 392446488477238682 5283568016365050 133783551904252146 10344525750667182)))))) (.seq (.seq (.seq (.seq (.w4 2470536074039206 407223929009024590 26249012735709786 162065113069987266) (.w4 145735542887388978 390339613842808134 27798340776832530 159812084761428746)) (.seq (.w4 20202875736625090 10344727430372050 208083879097601958 141805709129225562) (.w4 205134765740199842 417075622097922770 193174858205562202 72247841199922))) (.seq (.seq (.w4 193731069222923154 20899974445208062 88174697566109702 26260042145009370) (.w4 10309544167150170 12606358236240862 2467203176927670 414693388272348750)) (.seq (.w4 39195964079674738 392446488473306378 162065130044200442 407223929009012886) (.w4 26260110800781554 325327375576568410 124635533696109870 161364024060743710)))) (.seq (.seq (.seq (.w4 193174858205566458 129699471991312894 165308680640073434 229202912237493991) (.w4 283234343628640386 380906327929330082 280423747038549558 94224352109997622)) (.seq (.w4 17108098239893334 415814825842382666 323631916950556606 209353055159260870) (.w4 340093612025380934 208929747298233866 211744049135934 129693514759220534))) (.seq (.seq (.w4 26260042145009370 251955811673248346 153478889011088686 208927668493029466) (.w4 152677680125252978 156854144938220837 152634382557843566 235250354705995714)) (.seq (.w4 292390268883240650 12179756487355126 409194795132715366 285486616131346706) (.seq (.w4 278740579538769818 17104048018489970 415814778613603266 205131145028898750) (.w4 340093612025380934 26676130102193674 72136170210570 193731069222923154))))))) (.seq (.seq (.seq (.seq (.seq (.w4 20899858475586046 82977176873534630 165296981466220462 114773636022442947) (.w4 140948979136008358 162065113069987266 17139834033608498 14715367821611389)) (.seq (.w4 141936628334406050 88039899755122130 206255657669831450 408076007707971570) (.w4 17099924819881330 293520047184478226 209780851092696430 140820546965280094))) (.seq (.seq (.w4 2474676595139566 198657353762286710 45389036524472238 197959253888140698) (.w4 11188791565948294 8527045533565522 165308749295845882 48215318130140550)) (.seq (.w4 193174858205561578 10450303092068862 353331491248479194 382745965618073602) (.w4 145172430833392150 204988449291572574 340093612025380934 18794830754295306)))) (.seq (.seq (.seq (.w4 193871931446460418 211447833367938 411868283302128950 252135798539653722) (.w4 208931787414243342 165308869705143666 58899417655911406 78184474540049354)) (.seq (.w4 12183553194133642 266631760995880870 199780367538521482 81004790585824806) (.w4 17815131397621694 380918139351281006 128430588448409146 45389379817638078))) (.seq (.seq (.w4 48202591973606134 205136866153409914 208227155086869226 193027351727380286) (.w4 414693388408001922 415815285375702386 198657022996065870 99292682839757402)) (.seq (.w4 144049120752767098 114780344594796938 337982498088357874 37097017856431894) (.seq (.w4 209358784674857706 392446488473306458 128425361338865146 193877514919937966) (.w4 165302242610714442 414693388608545042 49931569843475826 390339622528953037)))))) (.seq (.seq (.seq (.seq (.w4 114776346073829794 193172568857056810 385700963502330366 128429334198162938) (.w4 409618570959195750 214558958132367962 386959581863287326 140948966374841754)) (.seq (.w4 278737135155221938 145594230983033458 297883381767939510 415815311189551690) (.w4 340093611827992078 26676130102193674 72136170210570 193731069222923154))) (.seq (.seq (.w4 407223929037591038 297461182205724982 165308749295846086 417076347786953746) (.w4 150386083141551499 264696977059026738 193168578874511545 110243005062255102)) (.seq (.w4 21607561845738242 339671579779340662 138136720440889502 192746366428063594) (.w4 323638544133854574 37085447054364638 193877866725835286 409618570959195206)))) (.seq (.seq (.seq (.w4 352066687738252138 381050484261063178 197959889738601998 44824909675040702) (.w4 145182399536373914 162065473641452122 180046510126732998 178812500303090698)) (.seq (.w4 177827380833096742 176982994557015122 197108506930386042 187819879953929382) (.w4 185145837609620694 182190260156830834 179938383031243810 177686514496115690))) (.seq (.seq (.w4 191162087128372142 244677954102302030 135470867565488922 320393696525356294) (.w4 208931160346923430 140812802934249246 36666477557256794 320428477195420702)) (.seq (.w4 320400740181284173 381615487321052458 176138359183709438 174731813216392062) (.seq (.w4 172760552075236186 171071650673660706 168960528217084658 167840117276611258) (.w4 166427176114655898 320534665732625006 212203422811755858 0))))))))
def a10 : List (Nat × Nat) := [(1983,19037909176112179445798),(121,120899666119234746499457052),(398,40805858579940757033295903),(186,608056322600312863),(354,58335651993824790980173855),(1880,477885660358527830627751026716),(1507,7174400915215729369452447322269590938448251248719910264101668531611127548972402380859637545438381036340044011862068201603867164354337511714968559636)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 128006851140851597 228915389948177974 192884230465456758 179101143592932230) (.w4 323630323567105134 164316045211010066 208093104671625782 162627139371340334)) (.seq (.w4 192463491239187810 409904310908824274 185005825964316170 128425309814200006) (.w4 81147662603587290 388648710949112466 353778788668922 382740000049792242))) (.seq (.seq (.w4 162065130017591326 201751335333631682 158834167828913134 328553601598565490) (.w4 329119781463592862 44827649558259478 122380207669970878 388658202851477446)) (.seq (.w4 49895869896272510 414693388612343626 323630323518608754 417076347786563550) (.w4 198522448845674178 76744808142654 193731069222923154 411868283302121982)))) (.seq (.seq (.seq (.w4 145744665428464218 137300314199625690 118159165403893210 325044845244514322) (.w4 11900605211414558 193027351727254894 146443415071303106 26670035554735810)) (.seq (.w4 193731069404053506 409618570959192306 411868283317461254 49896273969218590) (.w4 208925907568498034 165308908233360402 356946218455999470 159811848419217214))) (.seq (.seq (.w4 19643267259504614 141936628334401946 192603696064825798 193590310255138150) (.w4 323630323773812194 385703815007503366 54677087798761278 165302221310328834)) (.seq (.w4 230638504877561222 82124840685087317 332918830125619754 407791307160227118) (.seq (.w4 22033923308327358 159527242330219910 24985480538298778 129693677932319126) (.w4 50456156993423670 48202591909382062 197959254267342202 414693388408001922)))))) (.seq (.seq (.seq (.seq (.w4 415815285375702386 323630899097179658 417076347786560518 230327192897226123) (.w4 110136711899056906 287742178271498498 76212728149383534 160804514033108918)) (.seq (.w4 72561009382853494 415821564783695686 159389567403102810 157838212177265670) (.w4 37090717140059530 162065113072206570 55246922744900459 308291698226173706))) (.seq (.seq (.w4 165302242600228682 417076347786170802 193174136474248414 49897815695888894) (.w4 124625157278835259 197954263514024050 310226839816056362 637749004797570)) (.seq (.w4 143628699534306130 204112951113487866 165308869841324138 137574049541332630) (.w4 161075161525199854 158693451827193054 417076347786560906 209353389958436210)))) (.seq (.seq (.seq (.w4 93945299384311447 211448017923374 74768955678998 69175871038892710) (.w4 134619490113490014 200064449412148050 193731026109406870 142924977863464326)) (.seq (.w4 165308027775160710 103381561602414074 391043696582136290 49896303706575262) (.w4 36246292166284658 275535194095026922 248194484292095709 204151634842557438))) (.seq (.seq (.w4 160796083079548378 161078253849484950 158693451827193054 36241022136947122) (.w4 209353389991854826 417088236372825458 349205695368204890 133915493530013622)) (.seq (.w4 128565815263038914 413280064931044350 200071067964747306 146302728922011182) (.seq (.w4 323630899096529750 16402627240235050 399347465930215682 247495538652155866) (.w4 128427482996353742 69175123494899434 390621299453265862 192741109498063654))))))) (.seq (.seq (.seq (.seq (.seq (.w4 146584156856856034 11898427543323370 209359703476998318 162065113069987266) (.w4 197959189599819570 301777479620039258 142499780023494846 86768026678005878)) (.seq (.w4 69183318275205274 133775413005716574 133219940650258162 160938160608709498) (.w4 160793252671988478 197951742353802258 417081437468038494 143060458061112302))) (.seq (.seq (.w4 150237631930504758 209359703563372558 162065113069987266 7396583331698482) (.w4 63692675110864210 43424514061043202 50596383382897186 211108380476638)) (.seq (.w4 67914486056681746 192319214536171314 193027351711520094 413281551053297022) (.w4 199777666120224650 72554760135841314 340098529761759834 208929747298233866)))) (.seq (.seq (.seq (.w4 6551558524671535 74769070887030 365718086707124774 133774382212779098) (.w4 103376596616154866 160797423085226950 75790013047448318 161085967548616642)) (.seq (.w4 72554760135841326 209353054986376762 414693388406822238 415815285375702386) (.w4 323630899097054798 199816414951182406 70020987349314341 235527564857771958))) (.seq (.seq (.w4 272972747632740770 193174858205566458 198663654489002494 323629090867188314) (.w4 405994009284905850 133211410844946141 100701278678617150 406954063559330414)) (.seq (.w4 57921763975700850 193731060643856646 193174858205566342 198522917000647166) (.seq (.w4 197959189599817698 323629090866532954 199640191722949498 76072695035663910) (.w4 405957287649019822 192468134052957050 146302715987963434 323630899096529750)))))) (.seq (.seq (.seq (.seq (.w4 160934647615128178 414693388251891606 208929747298228030 50461843745317631) (.w4 74769317168446 355302950183307886 134338015066785710 104648237710118602)) (.seq (.w4 315186190130023726 192464904110277846 414693388407870846 415815285375702386) (.w4 26252014971596366 165302221308366910 94229977523790830 277997955184921790))) (.seq (.seq (.w4 153197573026939326 277753901031948290 76494220170700954 133773119531714478) (.w4 199640192543690482 148270566884713490 140948957523939502 22027502427771358)) (.seq (.w4 146308531427283418 192464904283559418 162065113069987266 165308908596172594) (.w4 199777665868309486 129135203652117247 76633883904772014 160796083079551338)))) (.seq (.seq (.seq (.w4 199786483449661322 414693388422419962 415815285375702386 26257418009515534) (.w4 328700480792073775 162065113069987266 158091461740926770 142497593969290194)) (.seq (.w4 279019228469596582 150664019053315334 140951242681681826 280423347886172746) (.w4 340104752977480310 146443419159965194 143060458061112302 68891281876391622))) (.seq (.seq (.w4 193731069404053506 69176394799059454 228911739052043642 209353054986119890) (.w4 280467319554905906 280424370034118833 414693388440635406 385703776469587314)) (.seq (.w4 209353054954001966 140677149694727986 162065113069987266 103234307752957746) (.seq (.w4 15415601978215366 141936624129216774 328696993307110134 114776345996761734) (.w4 193027343137054498 208930696692311490 261205546 0))))))))
def a11 : List (Nat × Nat) := [(1638,596745133167780463231195521055),(186,74225625178143),(1450,9335137981520124412039),(1419,869268950352240671),(2335,4981183893288729698333),(1992,101328017608510829619936967589296439658636297442582166878833783149083377262597)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 146587970660544077 15698489999688426 392446488475140630 162065130044200442) (.w4 199789365287128134 396961121012126298 14711893028048494 169664202772779702)) (.seq (.w4 171634592036098794 173323493437543194 204004326030381906 176842033728656246) (.w4 178812418697139126 168397913280418798 167835006434350102 167272099261256778))) (.seq (.seq (.w4 166427721575240810 165442606400476314 167975932872955082 153484966498210382) (.w4 181205295224787522 381893320140982894 182048930152519206 86633839191592178)) (.seq (.w4 382887957471365134 144191520522442022 191341577174062386 161637024900908282) (.w4 278732681200866630 208370409368003974 175857382427137822 192604215800697378)))) (.seq (.seq (.seq (.w4 413281508075050774 184019731501624874 48206955620410350 409903830063719874) (.w4 198657353762286710 209634744692578098 164035944517932170 9224655984853062)) (.seq (.w4 193871931446460418 212384136238466 409618570915818806 133178465253660206) (.w4 118715265038489130 235106545368404030 150382363648262770 199501482261679818))) (.seq (.seq (.w4 415813855180560178 162662328022543950 68758580281020577 133212488889863034) (.w4 228915630292413134 193168093494841870 143064126215106090 18794830769367762)) (.seq (.w4 193877866725836710 146300577108661634 323631895708111386 409618570959197294) (.seq (.w4 165296981221250606 199642237036171799 329116714746456782 380625905314103314) (.w4 162904005948941426 133776598487739222 69172756911165030 392458257018191874)))))) (.seq (.seq (.seq (.seq (.w4 143065753810179782 193731541680199162 193174858205566342 417088236416471550) (.w4 323630323540497930 401846811430817862 205136865846036302 197949371208896946)) (.seq (.w4 340098057108526910 208929747298233866 16686000598920782 160803500770394114) (.w4 141936636913583318 69174797044493878 124767586977000286 209353389991858210))) (.seq (.seq (.w4 193871785231587146 417079874305462782 146017241550263822 96343480525849194) (.w4 133775047992741850 72479784767078 193871802597453178 198522955845669374)) (.seq (.w4 390339897298327054 199788785703523834 323874248691876586 69175956955401338) (.w4 134338015364974534 33577322175991982 18797124402876378 415821521697576442)))) (.seq (.seq (.seq (.w4 390621372440057354 160946046090154586 26253638432786330 193168591917753794) (.w4 157101703715951102 283949313955014818 69176394808896598 160936799005386906)) (.seq (.w4 68895864750147482 414693388406691646 415815285375702386 323631895708110918) (.w4 165296981270801246 149960164273458347 113646890099744498 69172494862582950))) (.seq (.seq (.w4 409626503639269382 204990412069874998 209353054863954354 340098057108526462) (.w4 208929747298233866 199788785790561834 149507063329653482 284086319172486066)) (.seq (.w4 74945171886242 392447957686234482 340104752962672002 208929747298233866) (.seq (.w4 323637766701395534 390629283600600366 382880767353886254 355436828608890798) (.w4 200071029373217350 118160960616599270 198516268461132970 141523425875825242))))))) (.seq (.seq (.seq (.seq (.seq (.w4 150241097813923818 140961086648685018 141937311422810054 118724456322509382) (.w4 144332399789935902 208931199081712810 162065112879142718 390341486484729386)) (.seq (.w4 199788785703523834 160766062398079722 193168591726118822 283941385488503294) (.w4 371584257244343850 328274548972788250 18792537103601354 72479721193734))) (.seq (.seq (.w4 205136866175689866 22027510872610498 390625564212529062 193731541669325654) (.w4 193174858205566342 165308908403495422 199777665868309486 94083481407364999)) (.seq (.w4 37929777601776070 52433383910743526 68468790382625214 392458256656959390) (.w4 197955942618304958 193731043448133438 414693388612343174 415815285375702386)))) (.seq (.seq (.seq (.w4 199777665885744718 250310279693246343 152915797622860570 94085650593026454) (.w4 270288058217467842 74522714354551238 69458526806933950 400478554118094850)) (.seq (.w4 385703677536699738 159390074056551314 283939963731773314 197953623210399278) (.w4 193871802427316030 162065113069987266 140820585622345522 323630899097179658))) (.seq (.seq (.w4 101826332669412075 122383093891008446 389073075226742746 47083478310787298) (.w4 149256008613691730 260298200311338554 192886609942485354 385703261223980990)) (.seq (.w4 340093612025380934 392446488434912778 11194542527288826 69176395063558150) (.seq (.w4 114777810661617018 208929747298226482 165308869939102442 330951872673524811) (.w4 149254793035057778 36240287660713146 193590297561993506 2474676595003298)))))) (.seq (.seq (.seq (.seq (.w4 414693388272348750 197959253888140378 11188791565948294 209351732329381894) (.w4 162065112828021950 415821521541732146 407087889502278234 88043215485209486)) (.seq (.w4 323638582740716846 69176558077422290 114777810661617018 155168125738094898) (.w4 12608617403722826 162065113069987266 29350914600572722 337008373562810654))) (.seq (.seq (.w4 335740894443932958 10356628726029770 192324175225094502 198514524619740522) (.w4 48215317899581122 59040190647576002 193871931446460418 211447687353730)) (.seq (.w4 409618570959203638 323630044408647978 165308354302643674 208929747298226482) (.w4 154155158772712170 382735962767170426 154326599758450834 155167270768553266)))) (.seq (.seq (.seq (.w4 208085103251762250 197959048031055402 340093612025380934 407223929009024522) (.w4 409618570959195714 209353389831950634 165301125908082146 199642237036178507)) (.seq (.w4 26252259959057962 165301125908082146 200240637631469050 145175424471477073) (.w4 149252469706661634 197959189591691802 48215317899584494 211448068646338))) (.seq (.seq (.w4 409618570959203638 209353389831950634 165301125908082146 46521875829724730) (.w4 152349965428400402 141936623950698442 286334974952418038 415815019081303946)) (.seq (.w4 57915016246265178 165302221310328834 42577533551580550 398922109788956098) (.seq (.w4 209353389831950634 417080492575763938 68610215295227451 278736705422426470) (.w4 41881577006106158 39028334 0 0))))))))
def a12 : List (Nat × Nat) := [(1158,1257824460501580209481462292615),(1155,691503620826112223863092514296878359486492),(2775,76473302770659719415603245),(186,9060065311),(297,3187976874197152528285702191674518137610928959057784201221)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 70375233619109 154612107853890906 209353054953997034 340104752962672002) (.w4 208929747298233866 270155664644222542 392446488473316942 193871798080837114)) (.seq (.w4 209351731989779842 193174858205572578 225638180485403134 153907187500263490) (.w4 32581748693209374 244256935524634586 382747228340555158 26252277037862942))) (.seq (.seq (.w4 141799421366964230 47223489843499206 139263827144934810 145315822942619566) (.w4 72136144258662 193589129143724946 145594231111619974 55674332082407326)) (.seq (.w4 413282023513854250 26295454236874098 239188096906105117 99576469701600926) (.w4 146023822222887714 147425398959446142 13018628202631314 22594953237827494)))) (.seq (.seq (.seq (.w4 207944082228315694 415821564783695646 165300791109160894 57915076358379206) (.w4 193871931446460418 94507626542077314 154612631525068030 193590791255562046)) (.seq (.w4 143072269235590514 228771001516196587 414693388358713714 154464111850761770) (.w4 413280580390163838 78221235227399674 207941853180397665 151094383360677658))) (.seq (.seq (.w4 154464111850754650 413280580390163838 277224043761833466 155305534273432725) (.w4 78613039511310394 147433537924964242 232010450652835130 228771658693546218)) (.seq (.w4 208227511569165046 165300791109162330 198522736776648386 5278134708278798) (.seq (.w4 77066202362611538 409618570943596734 277187038436725050 83024182056294) (.w4 197953666279615378 114773807788529030 413281542426799658 144086379733652850)))))) (.seq (.seq (.seq (.seq (.w4 345022602033037749 155030561972100362 144047441546518302 149262201865965018) (.w4 154885108553686726 340098031337805154 417079874307829258 6550548982337734)) (.seq (.w4 392446488475140542 5283568016365050 69176395063558150 154465782377819514) (.w4 162065112864069426 107746445542010338 297881621053640990 48063306264422978))) (.seq (.seq (.w4 22589168026982130 209634529849574958 141805674955871618 204989196369342030) (.w4 407223929018062346 208929515385065770 413280580390163838 84093911464577199)) (.seq (.w4 208227464265401686 69456542902330818 154465782377819598 78184384293442942) (.w4 413282010575089194 26287671785099866 147429706944817173 46658834843248222)))) (.seq (.seq (.seq (.w4 192746336255810118 9230960925152618 193871931446460418 117025624673422406) (.w4 213573427485542318 106892688760711746 412574066759112474 78184384293443358)) (.seq (.w4 204989196369341994 154465451716317482 413281529578329906 345621032863864646) (.w4 6126047174005045 250306324139026470 208362270400118966 340098027042706778))) (.seq (.seq (.w4 204996880055479818 14003579992354178 197959253888139710 211267474232710) (.w4 93946922911477046 116603154527366738 86345711211981526 278453413715717674)) (.seq (.w4 78184384406955614 84941424485535942 209351732334364598 193168110689784102) (.seq (.w4 385515593785217534 155167279605818398 199501482167836254 120131062372179654) (.w4 208086773986691414 204996807227414302 392446488473310730 129695507722475002))))))) (.seq (.seq (.seq (.seq (.seq (.w4 84947574789181146 209351732334364598 151084328892174630 165308912591638834) (.w4 193164588765752874 345628699394642430 105906946684948765 155314708352274398)) (.seq (.w4 154883304619058782 154331388492581494 69455962774636718 407236513437646854) (.w4 154464004308276934 193590804191842602 340104752962672002 208929747298233866))) (.seq (.seq (.w4 78219903981006378 301956741824319909 414693388290040182 142925295454721394) (.w4 153587467178935854 251713827762413282 319695119916930602 337985508609034494)) (.seq (.w4 47651324628113914 634686918168578 208086417456702602 414693388407871262) (.w4 417079874071500146 105908204907991642 93946605142742538 415815285419748086)))) (.seq (.seq (.seq (.w4 133783410169807442 69457633819297710 14711746060725710 93949955286176138) (.w4 392458295291480694 193168591726122490 415813855181215106 221704411253517902)) (.seq (.w4 192324127949652042 139968378004116830 221772142103440938 355300909848265285) (.w4 294073118858090258 382887957239893230 44411639300296706 294212219977007110))) (.seq (.seq (.w4 198517909024346526 193731541680199162 162065113069987266 417079874307823410) (.w4 251747414391589038 132648276447792849 145316037412589286 299569427032770494)) (.seq (.w4 160233863538748050 369651911710672014 293660355401031898 44404084225943626) (.seq (.w4 209775623931757082 414693388408001922 56230886900045170 193590804191190494) (.w4 417077932610621950 127024381771688487 69747097173560534 229198586928764490)))))) (.seq (.seq (.seq (.seq (.w4 209351444432621822 417079874306774858 208930696455719086 415811784977356158) (.w4 157004494651300763 21607561737474302 54828240643758454 144187135220843038)) (.seq (.w4 94231335791042710 341642303978803250 216531203947040838 211744096593834) (.w4 48062352912230950 157701194173843006 192746379317023190 193871802412242286))) (.seq (.seq (.w4 193174858205572578 417088236416471550 294751071869405358 145175050800794222) (.w4 412583807996727782 84937674889824198 105916545846680562 209353389991857102)) (.seq (.w4 142931609056646514 211203089927119 294080076790830866 141938157474350974) (.w4 387947806684942366 69748016538658674 85219145571567558 193731541669316974)))) (.seq (.seq (.seq (.w4 193174858205566342 415813180885373438 198515272152715198 309697757995832846) (.w4 64811827752669170 94087853681086938 39204206243289730 67483627828478486)) (.seq (.w4 208085240856780966 193027343121323838 414693388612343174 139969808199259506) (.w4 165308908340981290 401561217688209582 16407799567945786 141379394859110326))) (.seq (.seq (.w4 199076679912328722 72554519676917290 70019363918646290 69738979809888510) (.w4 94508549995171350 380765732178822994 213217273654034 409629050607184926)) (.seq (.w4 64815873681730258 209634529970425794 209353368526460706 413281551051986762) (.seq (.w4 162065113069987266 141805709129226034 198512613333478990 142922164626200078) (.w4 211203089925939 220700998 0 0))))))))
def a13 : List (Nat × Nat) := [(1174,1105951),(555,1105964),(755,76773910849016904910168150),(2697,1027567006960441006438228869182),(460,42207147233086423435340245856227770454),(1683,388377802342392718644730513002738451379378422282436624)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 384147374880530709 21746001581246382 159394184465418354 197949255564597614) (.w4 340098057108526910 208929747298233866 417079874307821450 106331534064554586)) (.seq (.w4 146586015175906826 401596409592877502 66086294580827614 351863181214242) (.w4 48071071727812622 134335296328762618 70025862186602434 144196704785082170))) (.seq (.seq (.w4 55943660931328806 197949255339414994 193027347430971162 413281551053297022) (.w4 162065113069987266 165308908596172594 106338758311741614 262838638006079454)) (.seq (.w4 144196374002340030 339252571216223522 69456482404076902 412574058110320642) (.w4 161225614230104978 208930842688554802 193168591725467418 162065134339036542)))) (.seq (.seq (.seq (.w4 417088236608105954 106331534064554586 66082261963549223 44543924018421802) (.w4 197951677903741202 269021424903466466 348114179611891518 193167105859069378)) (.seq (.w4 417080492576151346 84938757401249587 104077350834079670 238765987415263478) (.w4 160511678883898794 21746001708384258 160656702765475494 209631734106627550))) (.seq (.seq (.w4 193590804190533402 162065113069987266 78184719608911666 139126133762789342) (.w4 270297292246551742 104077586804973714 64954991726891058 67494133436455554)) (.seq (.w4 207950391596747786 205129250889994174 414693388605926098 141938402401912382) (.seq (.w4 71565279832822 193731069222923154 407223929060001450 409618570964307674) (.w4 412574066781521990 106331796179718358 193589459851745074 67209384589890046)))))) (.seq (.seq (.seq (.seq (.w4 151795678515889338 57916802998143598 392458295291482050 106331796125978854) (.w4 193731060643599866 193174858205566342 417088236416471550 50281713709290074)) (.seq (.w4 150244723037638642 47218967396948910 192327100064137750 417088202178893186) (.w4 206960423201605806 204989071854869982 162065112878356286 145170721712546283))) (.seq (.seq (.w4 94228333556343990 146580145118717802 340098014157545962 78192403304230410) (.w4 161220700889093538 193168578841614018 336299453918319102 160934651568654190)) (.seq (.w4 88746147094003714 355012459776905390 153197663146281074 141934416304347502) (.w4 197950509482451434 139976087607252318 142921305667612202 151649563768200670)))) (.seq (.seq (.seq (.w4 193167247305807554 305512278921253374 353327612877671577 50325431276212230) (.w4 336299210225559282 197951720622328434 139976087607252762 193167247348018730)) (.seq (.w4 209353390058051082 217626193828975998 355578171606238762 72554992269070594) (.w4 158686103098034422 43700530196060802 70847650530394 159395829184268158))) (.seq (.seq (.w4 269024629017485802 204990472025216762 340098048533138382 208929747298233866) (.w4 78184719608917546 364587749021814750 150241793587611518 86345062673617330)) (.seq (.w4 204990098321903830 193871802412242750 162065113069987266 165308908596172594) (.seq (.w4 106331473995303086 33575191946766459 150241793587611518 86345062673617330) (.w4 414693388422418646 415815285375702386 140950980596149838 238770535782719979))))))) (.seq (.seq (.seq (.seq (.seq (.w4 414693388247696454 417081922770900338 399347490555136174 641357035409658) (.w4 325038037721219546 290274340611498258 347696842064728174 415811544388274422)) (.seq (.w4 6548594691084890 392446488462819590 60025176591111674 290565045276315202) (.w4 193174858205562198 407223929060005682 205133906950161982 193871802365059562))) (.seq (.seq (.w4 244676754629431806 335588560638780554 290280160385639446 80717590424916106) (.w4 78184719415449414 18788736200675238 133777023918735362 48070719614814126)) (.seq (.w4 208930696692311490 56237054086022994 305476978665270862 162065134339035102) (.w4 21753328637747267 85641401245438038 65099955455330718 78184719607727926)))) (.seq (.seq (.seq (.w4 417077262919995302 193174858205562198 392446488462825266 162065130044200442) (.w4 407223929060001450 364620009594888682 109148027704774345 124770013501922626)) (.seq (.w4 152071488618302070 128428002950584126 305483219041980122 67206624031214542) (.w4 340103266785494910 208929747298233866 157558888978881859 152911940608664758))) (.seq (.seq (.w4 159530815828995158 263533581987817606 67204210188822170 69172954535110778) (.w4 305482695373029378 193731060627740154 193174858205566342 417088236416471550)) (.seq (.w4 106331534064554586 21756653236693115 75250114953478 152219570253007234) (.seq (.w4 208930842674532838 193871802411849534 165308908596171262 238737091908274350) (.w4 21746001418985942 85925096536215666 151508809000094082 142922164403906682)))))) (.seq (.seq (.seq (.seq (.w4 193174858205566334 417088236416471550 149642380488151642 198651843516116366) (.w4 149819542586856970 238762164887294122 39205743742223430 36380643171828246)) (.seq (.w4 193595038854612862 162065113069987266 140950980830631730 415811531503110550) (.w4 16683403193786859 193027347507388690 78192403301863934 293406930855567419))) (.seq (.seq (.w4 212973004967446342 34000011380723366 67214071635972058 158408901574987846) (.w4 413281542462055606 417077262771492546 197959253888140630 65937345278449030)) (.seq (.w4 133771577913966598 159812291049359278 411868283303436082 340098529522949042) (.w4 192742376336600586 290311199939696434 22030083796046261 159675539041354342)))) (.seq (.seq (.seq (.w4 6687691511242526 204984158296408214 147991531731234170 305478331453220506) (.w4 209349648970746250 162065113069987266 165308908596172594 151759520250661038)) (.seq (.w4 21603876765511186 87192936455286350 151516406781249994 193167247348012414) (.w4 290312630178877950 204147095062125349 290281161072775374 86910039842164578))) (.seq (.seq (.w4 192745859506446130 78192403304224106 193871931446460418 774359035221378) (.w4 69176557974138298 280283344607587706 5283911819404738 407223929004822438)) (.seq (.w4 209351641936105682 208929747298226778 38501089776667051 143060320548488202) (.seq (.w4 140950980523271834 56237282035838238 65937345134669390 193589039144304646) (.w4 193167247491272918 406421058072023550 148971295384479577 2657591568158))))))))
def a14 : List (Nat × Nat) := [(755,17047216263),(2084,13798705064517816729654),(465,520013603216045907354572316979682633039958),(2170,1144002826709557375),(2062,1121493074842804273),(2887,1144002825098879001),(618,1741069100195253865431116072825910655464003143266403074053)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 406383988095125929 151657212925378842 209353390091997394 415813855180952946) (.w4 305508288855617102 9218969447638873 85638763960668350 160656488330234262)) (.seq (.w4 208930842619482598 193731060628526910 417088236372825478 84064788293292634) (.w4 69456542848454666 160656488149626318 208086752607539686 193590310270342942))) (.seq (.seq (.w4 106332217277747710 69456541584171498 209634547340879774 340093607626476494) (.w4 208929747298233866 252980305170895078 208368197456429670 162065125748578098)) (.seq (.w4 159213886905986638 196966347704173578 150809437937013202 329119506629726278) (.w4 351863066134358 44833688297209870 351500967507330290 387949258369738826)))) (.seq (.seq (.seq (.w4 88175556299918878 69174612337822822 84796937416017846 209634530109098350) (.w4 193590305959909182 106329558438850018 417077262771495402 193174858205562198)) (.seq (.w4 159952800717541886 38501089776674719 159246527544754558 48074580461294974) (.w4 162065113069987266 274341937043150642 192740490947528566 340104752962409838))) (.seq (.seq (.w4 417081922799873546 54817833824225454 205133846480355338 212550465903072646) (.w4 341647337570766882 236371766469136842 414693388407738430 417088236416472434)) (.seq (.w4 51721037762201774 193872150259507350 212623243002188286 160515686063742769) (.seq (.w4 192742522383834782 414693388407739754 9502166512899442 145179676440985610) (.w4 212624106368210630 84798015591483733 165302569031112474 340093607626476494)))))) (.seq (.seq (.seq (.seq (.w4 208929747298233866 275821182880649446 39478882026856997 158540791370160026) (.w4 293509704902968770 193590310269947934 205129534435956102 69174878937616834)) (.seq (.w4 307626287731515038 84938757374806357 165302569031112474 340093607626476494) (.w4 208929747298233866 120728470713077990 158545674809844101 153056908604676466))) (.seq (.seq (.w4 21744601248897970 383021505104252866 88184382450501558 200488968215005374) (.w4 209634529925736350 193174858205566334 78192403111547390 120370619361731050)) (.seq (.w4 120825730139099146 209634530138064830 165308835388397338 269025767327075278) (.w4 193590804191187394 325605874237149694 193731060463895574 193174858205572578)))) (.seq (.seq (.seq (.w4 18790840938207026 192469216236996114 33996673274581502 260720782202184826) (.w4 37229929867451730 417088202178888714 102529796632807598 350647454428758278)) (.seq (.w4 325603843859091870 298011638037807178 192322049363088770 85218686276276162) (.w4 145183370206457386 84515453834831582 208089698953795174 269025771521903566))) (.seq (.seq (.w4 144191464742524722 162065091357904222 93951268474032730 141938402400733814) (.w4 160796083062087867 326163714192771086 294779533473553026 212306737307438)) (.seq (.w4 355296219743985942 69174612598917234 84937662019602358 197953623373842786) (.seq (.w4 193731021987845914 193174858205566342 165308908596170634 152216915981830318) (.w4 208929682944366094 144190502655170366 328556581269769566 80439658995716270))))))) (.seq (.seq (.seq (.seq (.seq (.w4 3166673248129438 414552972861833218 145174148902101270 70020484933035890) (.w4 84093241384437686 192324132435465722 340098057108526430 415813180870700554)) (.seq (.w4 305473963395846746 159956365530829030 162065125763651378 201715680715673602) (.w4 139087498397552650 133212093726789218 118715874718195202 148975272272398350))) (.seq (.seq (.w4 36393352048749718 151373470533355390 207944069581178390 78184002347148738) (.w4 56230667828661198 386962055849258574 213118811972074 411868283303439670)) (.seq (.w4 409618570964307674 151516496975824966 165299854559090046 208931190378272114) (.w4 352337412720593871 196963757919636086 106338796796969478 778387721880106)))) (.seq (.seq (.seq (.w4 386963984200171526 151650706428472762 305475363594506450 193027347432412990) (.w4 340104752962671998 208929747298233866 78184719608917546 118161038002397675)) (.seq (.w4 18230145587152378 380906521406153346 192746392135740030 417088159093036398) (.w4 205130951908722862 133783551904252458 193589039146534830 162065112837722326))) (.seq (.seq (.w4 407341393327494974 150945446865477294 270289217703315866 416517143078046150) (.w4 114775220887168798 415814778612289578 385700409137114702 6685191949063674)) (.seq (.w4 9934420417118658 69176395067883542 412574066749418874 145179809717096658) (.seq (.w4 209352908925112534 147108135113266994 148977363865902878 94377197098962866) (.w4 193870191689803550 78184002348199394 6685191949194946 407223929052661206)))))) (.seq (.seq (.seq (.seq (.w4 94517792653115674 193589039146534830 340093439973466386 74525132258225674) (.w4 193167247348018010 417081922814939646 147149056692100095 118716527668700410)) (.seq (.w4 151369901154962318 68616112037236874 352339182261052842 141805709383767430) (.w4 205130951809114602 212877955499422 774651048176950 129692479667252666))) (.seq (.seq (.w4 42585590794227418 337985719113549358 78192402986373338 151649074239046986) (.w4 390488816879736638 165302075110527186 252174089345504638 319976771044446413)) (.seq (.w4 192321976319938698 392446488611335286 69176558073484678 81006440046341498) (.seq (.w4 198520954367313854 151795695696816982 47642026051045446 151656560224837906) (.w4 197959932809647934 165302075110527186 350973433963550078 262972487595790557))))) (.seq (.seq (.seq (.w4 148975250772003226 416522949870168822 124633755767741438 151786680733602018) (.w4 145179809581172806 340098027042712410 78192403304230410 774651048174058)) (.seq (.w4 409618570959203770 165300808080888018 208931190378272114 86773215135443803) (.w4 290281822314762462 390480492936637174 204984158236901566 209351637602086198))) (.seq (.seq (.w4 193174858205566334 417088236416471550 84067382453539418 70019501167946454) (.w4 208086417589741426 415811544462202654 290318170776210398 116746348751948253)) (.seq (.w4 208931199176616610 88920230858657110 75653050823939881 76352323042483002) (.seq (.w4 208086417598516302 139976044491773286 305473980890155414 240135649395288922) (.w4 240210110035471222 0 0 0))))))))
def a15 : List (Nat × Nat) := [(1071,1909652149777784881),(2170,2080903),(2774,1294471),(2062,112712895299719),(631,1004419278827479089),(537,2468105099903631495),(1706,10304657529931275820380830907728007)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 50285798374056425 240173422331889538 133914054706401266 110693421237864390) (.w4 340098490913462850 86346720630877706 390485483767934506 51721037755261202)) (.seq (.w4 269025969041252502 193871798131955506 29766757473686014 104361746171889290) (.w4 150103860825623454 6967319830921578 51439571321290910 160379325177202118))) (.seq (.seq (.w4 383451633294053406 120122158768264782 192887129634967562 414693388408001902) (.w4 415811544592749146 204984811209567066 79030488725919430 69739160036510130)) (.seq (.w4 193171061286963302 22030362762745650 87367127443910222 137017546668321513) (.w4 417359132759624774 229193566108584314 122375225493491902 138136153430624722)))) (.seq (.seq (.seq (.w4 106898980918464970 208086752607537558 193590310270736158 305475763301585406) (.w4 21603868167187290 75683970605843058 88180590268453305 147985630073129390)) (.seq (.w4 140951216665593774 204995961181384058 159390074050254350 21603876695380398) (.w4 193590804128793194 162065113069987266 165308908596172594 280244184402430126))) (.seq (.seq (.w4 407223929003507902 159389721869227714 193174858205566782 140953639221531134) (.w4 159714554755746186 6689615574674741 30197681200890810 340098529438270722)) (.seq (.w4 208929747298233866 85643063094085806 416486903583157802 411879076547723546) (.seq (.w4 209353389957386422 21605590467810674 78488644391095 147012283433550778) (.w4 150520833587220598 193590804180963770 340104752962672002 208929747298233866)))))) (.seq (.seq (.seq (.seq (.w4 85643063094085806 150566618012649866 354447388054466109 208929326348447162) (.w4 78184620616128318 390478783599149670 235669495417777706 310828984515236026)) (.seq (.w4 339255419059116566 19498247552831194 786758852478894 205137458858896762) (.w4 208086752596662038 193871785247446846 21605590705312254 415811522940311054))) (.seq (.seq (.w4 290275663328652122 251123567322009642 19504853313332650 192745863678329114) (.w4 193174858205566314 165308908403495422 128394945346601914 407517915450116014)) (.seq (.w4 114783338294479862 150522946552802858 416240444173000762 339248796206144043) (.w4 416238313881403858 193168591726124426 21605590705312254 107746982727749542)))) (.seq (.seq (.seq (.w4 330670432062221631 392448597255327298 416235986185170298 208930842475171658) (.w4 193590310254483262 417080492576413058 390485483741188698 415812412027241062)) (.seq (.w4 339252557570089018 213569140801602070 69175076469942950 355296653474334662) (.w4 290283772459030894 208227464325436922 162065112863020862 78184719608917546))) (.seq (.seq (.w4 416272364598010346 31035216915929045 388652597885601734 145179526215969406) (.w4 31745247895951958 18788456845738574 16406270442275822 208930842477662622)) (.seq (.w4 192324166795335450 162065134338512222 417079874307821450 390485483741188698) (.seq (.w4 75479423658689126 339252287740774786 385691110478256662 197953623458917818) (.w4 193168591725336370 78192403047322110 416233993103420250 72557155915771434))))))) (.seq (.seq (.seq (.seq (.seq (.w4 80460093657254 159390039907314578 209353389991862410 193731060628526426) (.w4 165308908359849350 94227251019843758 157529379572100662 229902385971007086)) (.seq (.w4 374995044229652354 152923708967431286 209353389991858610 193871785231848802) (.w4 78192403301863934 145598994234802790 416233993084275902 293098255678123562))) (.seq (.seq (.w4 15380238443031386 149115824968900070 75508276130422154 124064414689990178) (.w4 234962905468968566 387943369884238378 351491883610603522 407236492137147282)) (.seq (.w4 209353364232279830 193168093494842722 162065134339036542 21605590447238626) (.w4 94227251135321610 388237051496696434 124486137548838394 305482635134971198)))) (.seq (.seq (.seq (.w4 142504228880486650 157837563610474938 15834571826339302 193027343136003874) (.w4 107738990499802702 152920603688247434 416233993355727106 208929747298233898)) (.seq (.w4 355397813977945918 150248888920902018 9368137956790274 209353390002738682) (.w4 162065134339036530 415812412076525742 390485106090774558 298058586464788970))) (.seq (.seq (.w4 150239483240061285 68470323756208134 150523655284004602 229895157840550174) (.w4 212341076460958 152923051598618902 94091955614453202 145596434637064822)) (.seq (.w4 193027343137052154 414693388408001918 139969808199259506 21615121133809194) (.seq (.w4 377398422319312439 208931199001626638 305483408151484222 246475472010292058) (.w4 123640449854803722 141515330634188750 238204282927516914 293510336576301638)))))) (.seq (.seq (.seq (.seq (.w4 145174522502916586 410191257858410414 52148082143990242 38360408195535238) (.w4 238769376005397782 150238293387837810 209634529970430090 192746392145303330)) (.seq (.w4 305473104718009734 143065714984692570 416237510724487070 208930696692311490) (.w4 3166672981525074 415813180844742426 2643773740750170 69177270982219685))) (.seq (.seq (.w4 137161200200516418 107746395382809666 158682542620348894 261987419836981894) (.w4 197951578861280650 78184719608917546 143060316554338794 416237510724487070)) (.seq (.w4 162065113069987266 65805476029372210 382886449706369558 150238718722251550) (.w4 329120563121684498 143629635852637914 50596899123691594 209775267301753982)))) (.seq (.seq (.seq (.w4 193731060627871066 390485483741195854 209351920992584294 193174858205572662) (.w4 262793276843168254 150239397055367486 293653170035305234 295905411992721102)) (.seq (.w4 44404251997578442 39336134446481946 209353389991858650 415813855181084018) (.w4 198522143784775246 381338387701804598 147847121911089422 215684657145520018))) (.seq (.seq (.w4 337983172282880422 199640974146995758 79598665537754662 207941853452116106) (.w4 340098052828501830 198657023044824586 52566996132501186 234973664297289330)) (.seq (.w4 129693166858078518 774651354877658 213574084306873786 412574066759111258) (.seq (.w4 208227464494522858 209358823029018546 416231781475620658 94509589653295038) (.w4 413276835380266926 284371114097412111 144473613970118994 11019890661366))))))))
def a16 : List (Nat × Nat) := [(153,1105969),(1134,9150508404047470452800),(2209,7563890223986078392345),(1890,923326443357216792),(1669,293578664845341),(2895,9408893432617168527495),(2957,16174915719),(2082,936861433173614727),(279,112709002182721),(515,923325895078371393),(2565,1190383259377615224748656536031518104226857910846402287391158609824381356746390340133890169978241933494384126567538458629)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 42574788950960149 72554747379911670 207951448145465266 413282023513200410) (.w4 208930696692311490 305475763046395434 416237179882384218 52566996132499426)) (.seq (.w4 234973664297289330 117026105711331470 69456542897604526 774651354885582) (.w4 417077932631993786 276350489288479230 55668263177755074 266068811197908154))) (.seq (.seq (.w4 234967582754670978 6685513929655922 411868266115039382 39342383806229814) (.w4 193174858205566298 417088236416471550 416231781452026458 33994604016862303)) (.seq (.w4 645755046530518 329119450868158266 280987264154800574 86345062917411258) (.w4 192886609927802790 193174858205566334 165308908596172594 21615121133799598)))) (.seq (.seq (.seq (.w4 205131144934403638 193871931446460418 774359132083586 409618570959203770) (.w4 156855880198694555 162065112878354878 100139229605364830 146582880965696038)) (.seq (.w4 45529778062302618 110561724591179166 415399197447491290 192887949810143194) (.w4 12738196582241638 774359260666094 414693388358331834 319687788416537970))) (.seq (.seq (.w4 69737897531878170 347698482779597586 412574066759111258 140673474209065818) (.w4 634686918168578 417081806728668298 305476974246040962 235247205437904378)) (.seq (.w4 320674883514075758 320110000729431954 12738870927893374 300127094320868114) (.seq (.w4 329114635888042138 192886768702129710 193174858205566338 198512613567959550) (.w4 58060474052314206 774359360405510 117025624673430970 209358823322617774)))))) (.seq (.seq (.seq (.seq (.w4 213573427491313458 69456542670071450 208092293204618702 157951806529279774) (.w4 110131764018612978 157277010387733470 300127562413450506 415393919001232326)) (.seq (.w4 340098027042836382 78192403096874506 71569575186498 193731069222923154) (.w4 411868283303432702 386970224799714374 140539071798253374 84940118985349046))) (.seq (.seq (.w4 390485484052613046 158787375299761946 150386379420533202 193168093494843186) (.w4 417088159063414142 274403577561942190 197959189591694521 129982105581887978)) (.seq (.w4 334469820261536242 258750723649765842 293088248489776682 198663474037856034) (.w4 407223929052660306 93954774043922138 95362338036591350 198522002086627278)))) (.seq (.seq (.seq (.w4 274378047964513466 9925659040223262 392446488477243318 19498054340253178) (.w4 417088249490374678 106892688783378606 69456542709916138 208226158824467918)) (.seq (.w4 193174858205570714 355409771225485822 137578022517020214 320112015388255614) (.w4 81002797902015798 382888176283223998 84095058188118742 193174858205563870))) (.seq (.seq (.w4 78192403304224562 774651426575882 409618570959203770 197959253888140818) (.w4 213574084414477702 69456542670071450 208092293204618702 84063839041951518)) (.seq (.w4 123641948832599806 90434494362626902 16403092285099462 158401698903951294) (.seq (.w4 387948974953535002 293088248678263426 42574789018724838 274372601982029990) (.w4 347703774193320218 19495026332338542 776167227064322 411880760558431122))))))) (.seq (.seq (.seq (.seq (.seq (.w4 208227464315213510 193871802427316030 193174858205572578 141805709193449982) (.w4 305473104483528270 416237179882384218 258750787241215070 134202139602130470)) (.seq (.w4 209780743709722558 411873123802751466 39342516910101874 197959194145789746) (.w4 230326242507068938 199638199604282286 85084309451375058 387947269800789950))) (.seq (.seq (.w4 197958794599541378 340098542453331738 21612526843014666 315474996615648778) (.w4 93944659719950594 415810109937623098 193168591915127258 377429135663501822)) (.seq (.w4 327295025706771545 54255738658953598 193871798116222858 21608249287845314) (.w4 78192403059647238 39340992316115566 150249971334852138 209351959763298790)))) (.seq (.seq (.seq (.w4 279403775097646522 388658791192923954 390488889709505150 197959189851215374) (.w4 305475393697156934 162065113067360690 390376984241182526 252557771513729141)) (.seq (.w4 415811544487627834 305474917169433566 205834892679119046 153197671812631418) (.w4 33992898805436850 80460003744326 192329690064561902 40190188692374118))) (.seq (.seq (.w4 192464423233979526 9793910878573146 416236029117530130 78185556918742606) (.w4 411874648787194030 416272682212857202 391885655999982293 86348507311311946)) (.seq (.w4 411873123821891114 39342516910101874 391930637368760114 248196666196436853) (.seq (.w4 69743047024513438 222945664500250 288876113761996802 390347383677589198) (.w4 150241944041230150 86351307563543014 198511428152136114 209353390002738682)))))) (.seq (.seq (.seq (.seq (.w4 162065112863544674 305473104718016042 160195647657683802 355439036179089518) (.w4 278456892648657362 340104752961623546 417088236401798666 193590804247152814)) (.seq (.w4 73257958011376126 116040170229275946 84095058112878386 85082162104437726) (.w4 165308096568428478 315470258371925790 153056912741303854 391609313691242954))) (.seq (.seq (.w4 414693388537106182 132648722884668970 340378514095019630 417077932743000530) (.w4 193590804247151206 278458846815393138 69175879482676858 120125822226861282)) (.seq (.w4 197949749224999254 69738021986701210 390485483822320874 160515303993710362) (.w4 278453959006954954 305473104718009714 193590804247151206 111540831294132734)))) (.seq (.seq (.seq (.w4 208926002014914478 81841343017295595 162065099983230762 81875234578574818) (.w4 213292046687341769 209353389991864182 76351288263388682 355471261068889302)) (.seq (.w4 79591948365795737 159255315208276246 262692893787758314 73256459100559286) (.w4 116040187369688806 208227464315210986 417088159092381030 390485483741188698))) (.seq (.seq (.w4 209353389844143582 245630600369608062 69177056256919914 159253245169828762) (.w4 160233648662843198 643706382520786 329819671923331034 380769675277312274)) (.seq (.w4 209634530036099798 417088236401792794 21615121133799598 208926002157393606) (.seq (.w4 278489250918242110 51447731817881749 329818877338911622 193866880515376110) (.w4 31779698017239654 0 0 0))))))))
def a17 : List (Nat × Nat) := [(279,1679495),(1978,246304833011847),(225,2297254459093499877470288086738889074708529157)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 209353389844136837 78180175296009598 99435846989753934 315470259497800142) (.w4 153053317865873642 110134302551904714 249460460265606046 79591887960867718)) (.seq (.w4 193174858205564826 78192403049033258 269025969269711338 193590804191183966) (.w4 65796344642507262 158547955648496150 383024562967482398 84937193866210114))) (.seq (.seq (.w4 209634529876318134 193871785246005018 305473104483528270 269025968926174042) (.w4 193590804191183966 106933804557472254 19351793343996353 404832392656530666)) (.seq (.w4 414693388406952346 390478547450146382 209355223949443686 193168110634997314) (.seq (.w4 404872945541779966 69172864294530281 70388448043090 193871802249445926) (.w4 204990047018362306 208926002157393606 291155624870221630 12741031605114805))))) (.seq (.seq (.seq (.w4 351846157589414 310827700235208118 208090441832669266 193871772346423070) (.w4 78184719606687170 205125548919038442 150102598167240158 39341073830057342)) (.seq (.w4 329865842939074354 142497156097966521 110139782858084606 156996866811042402) (.w4 142779206317841330 150108885904729246 193168093494709214 305473104718016042))) (.seq (.seq (.w4 269025968926174042 193590804191183966 329786382949356030 278451506705138642) (.w4 193168110594757074 34451876190556670 123925644366777785 69462194828414098)) (.seq (.w4 84947660636627594 79595470147228078 337985968222438354 18789994564355402) (.seq (.w4 81993350582682 292949400616763858 200483814339323338 208086417664185874) (.w4 340098057123469086 417088236401798666 390485483741188698 39344338016338534)))))) (.seq (.seq (.seq (.seq (.w4 162065125763651378 385132335453871851 235106872940105690 158546911930286982) (.w4 209775623821536078 21605590705313138 133915265769606546 213573427207145398)) (.seq (.w4 390485483822319978 70942316238618 278452494472260834 162065125819225798) (.w4 404309995588359998 213292046687341769 115768921660135782 69456087317678206))) (.seq (.seq (.w4 197955775067655250 162065099993847602 39348817862405602 52143748662603235) (.w4 234962660591605738 159249048986780602 413279936045582722 21604405156452038)) (.seq (.w4 415821637554219866 193590331936417218 208931190378272114 89024340870600499) (.seq (.w4 89058021700347586 160205723974969713 160765276515665082 258225986188412102) (.w4 254668142586174493 396820762442011118 71426734416793946 262690608787557642))))) (.seq (.seq (.seq (.w4 364023747906047078 21190181266722830 205556063233835022 69323866861670914) (.w4 156330541203920246 158823262785569017 349105574150476122 251115634427496370)) (.seq (.w4 33572576422461918 86345071332102266 150387195520159650 44543425809421998) (.w4 193589365374001306 93668612259812726 251150517187938919 162201568394944654))) (.seq (.seq (.w4 218082073596200482 52989595230478574 41165953755841974 230040323127053994) (.w4 150100931654919678 22061273652335002 222582576409413185 272503673740535778)) (.seq (.w4 633857734025046 193027347544089278 389070906238477467 356322352055126586) (.seq (.w4 103657328564316981 160375159283191610 356281622932167434 70731220239716002) (.w4 7819385384803298 70465395696054 240591309721765166 53841575039539510))))))) (.seq (.seq (.seq (.seq (.seq (.w4 157700704663573970 160515467259610178 140958037364646482 156011871809769882) (.w4 309450875545653322 201084822037146229 94790664882169573 148130997679364182)) (.seq (.w4 29907607509212850 264942185300303758 123359400069764922 92122901850820242) (.w4 142501468014315586 36526237156742962 350403783791022290 69178520788470617))) (.seq (.seq (.w4 94793117492649394 156994981443603314 148127119202128302 142504792385332966) (.w4 76211516888520502 92122901850819694 156012344205838402 69175599110919986)) (.seq (.w4 103093103137459034 26953013593934683 33988539401306554 297451802078937218) (.seq (.w4 23017500685959866 267473797974528294 91837630129704878 87611897886481522) (.w4 157700670062921846 89446291043325754 353503762403103058 307132547758760021))))) (.seq (.seq (.seq (.w4 323213548350146098 205124951928800446 128256900774960606 43281667607045390) (.w4 195003675404898290 238620413847082746 22880718866030430 143486153739796506)) (.seq (.w4 87471375053659999 87509909406419534 142497611307094381 293653242873416451) (.w4 140111245825740422 314728485179037270 414265377563288238 94791055748829594))) (.seq (.seq (.w4 318000630668266150 18930414149763266 774071218668778 156997562375667718) (.w4 4011153713594486 142497611078631534 22878464332212114 157699025155981338)) (.seq (.w4 273387456789155914 141656566391574498 96478209064372150 111542476200152318) (.seq (.w4 208935455194154926 956105033157047 140669763230566701 326335719295191343) (.w4 309873655124796005 139686537849546245 300270159824228370 16682342638494514)))))) (.seq (.seq (.seq (.seq (.w4 1901100969828406 92120505261818478 209210548147652534 143491324877933434) (.w4 136448771330900346 125612235212660718 103375917907643530 146297025153409638)) (.seq (.w4 112945667874521711 209210002688904638 30199321996073259 131244784211399118) (.w4 200484952490970370 388939922861918134 130118725216578358 209073156207086990))) (.seq (.seq (.w4 226485775055132474 13310707444154406 23152431441317954 153052931607927079) (.w4 226521881984568742 131953273129864822 287605074011426874 69175879397215886)) (.seq (.w4 209069892031942258 145597400751740730 146297025153409638 159245174630188926) (.seq (.w4 309275210290922094 142781358403167394 23187207791513558 45117865085184109) (.w4 130116027939226458 159246527544885906 143491324881601134 140676006984647034))))) (.seq (.seq (.seq (.w4 91976112713932887 115161257993379826 75228570735939118 76352877099558738) (.w4 69033849080712406 93099989653719490 69596816233929562 78324931734640434)) (.seq (.w4 81423846403015002 76357807706411262 88174439553632190 160093370571884462) (.w4 144329920404492746 75093197535512862 134761043605259782 145454971121902314))) (.seq (.seq (.w4 119278154637316054 69174638114442778 146581463654926250 103233788910177334) (.w4 151510973833743438 70020454901811254 70302118852364226 111963078116968394)) (.seq (.w4 92260942021724086 115198524187413438 146721093059812522 273384695056501974) (.seq (.w4 55108099570112306 266487974239338498 285778218399106306 74666127633225278) (.w4 186616258 0 0 0))))))))
def a18 : List (Nat × Nat) := [(1484,135),(632,1342056970744829746876297388172),(2625,42014341632660520386691103),(1834,72543150154280400474218568),(1110,1826653229576507823344853783625260557470196500667456230630946477694988),(1068,1741094542015410857515947533272191780272110965832347394060),(665,129364397782697047877623948),(156,6460772693066757696342678677868308753882767496520051738333112588837322764),(165,18482031321924568164952332991473353526622425175266525479960605),(2342,127219425550638392828244583414057587713023280555311109),(2198,29594284391500446355719793359036539885597740809749350721627198666158100972912340350615557),(1428,1103510567002931400),(528,3334892898311175012062638001819805063470697674410522255406),(726,277703646022355936326708404228399087960122),(2511,123034810148184525157577456365019060217692219939377424237549451481741026107417),(1900,212357300988679690965220756947914595754013),(2296,34231758998235131466750097166782685201),(307,45309182561007851492973553318966480140911380070417),(704,735043811920067039144787504533518351147033),(621,95449660455769787533876129069308830849837354321703046827898822681),(6,2125822183985447064),(587,1020120929978632673903175147659),(2318,188580389318157349588269309722609950812783155756539914),(2201,2676367127468601726794366018828206116188717073),(1610,162609857876165637736718475),(164,12706104578459022167396382480608404853706207485976084734009361),(94,189335986545677076186121060744079012798842366654095377),(2069,343025729886320060935156606201713588953117),(653,262729227914129174150756517183386046021696),(652,2372495427955140373169166106370728328182122298611012583440),(1423,423803965304307825191475877015326430491731263558383555765945890023811557455175907420932763891969597326370064394309607810851048048459468691865614)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 142498848066442813 110411637108183110 103233788910177334 69738241060572238) (.w4 159247696067102650 48213364015566726 273387456724540894 208929279035773138)) (.seq (.w4 349524599967880767 208927483759364798 255089745281452483 95351772287011918) (.w4 324442880798427086 277332285470605658 157708091735092802 95351755106617534))) (.seq (.seq (.w4 48207449582536654 160660186080681438 314337182675149051 148127583279187354) (.w4 69738808043445098 160375227832534970 273387456906069338 289294976437494011)) (.seq (.w4 44263342442488854 26670580824604690 34129276920201954 98591131192197466) (.seq (.w4 204988500592237418 273387456700421830 774204663438187 142223695278051442) (.w4 384566327300271682 297032755088527746 140529180436533286 101827908676426834))))) (.seq (.seq (.seq (.w4 160663630644845734 138138077555927774 352628551215419602 74100544810982878) (.w4 142644962873905030 78746672837102142 111958813093333654 70020454606768054)) (.seq (.w4 141801362641061826 90572775140560778 83248331108060258 100843304658341842) (.w4 256356562803301110 110835631922022814 208935455194679230 139832274898033499))) (.seq (.seq (.w4 59605111616110730 160658734373733414 211184373149674242 83256985598233906) (.w4 127019223350446654 116462386950114414 141801036139530182 246363707249201106)) (.seq (.w4 111540831294133866 160090269605496750 242845613650550362 86631747464137590) (.seq (.w4 69738807915121238 208929206277572538 391754144340154191 82407960644491086) (.w4 372183202285424754 101545192730467122 128708528416819126 70301285363681710)))))) (.seq (.seq (.seq (.seq (.w4 140675462829770698 111537223583338430 242845076694566830 256357808346172278) (.w4 110835631922022814 89590065069361086 268779794412411738 80016780553693945)) (.seq (.w4 360791204066068698 208926916801407082 118892397887793167 61863332718908809) (.w4 494408735458418 58055994210582534 23021817176721006 75226960162918654))) (.seq (.seq (.w4 115197261585654646 275920735981340166 139968330939306050 370358910628075202) (.w4 73256193037510438 77057822992305366 273387456737642462 286194396526612406)) (.seq (.w4 100843304658340366 110838183132601462 244959970201242558 103241747468847422) (.seq (.w4 69175879436536222 119316581957306282 23019214656051257 351355810635388270) (.w4 139825467391417366 115203381777205338 258191669165360678 138700847225442762))))) (.seq (.seq (.seq (.w4 255937494269240042 139967759479937842 76358297453926086 77057303258401638) (.w4 273387456737642462 286194396526612406 69175879365757454 160374841514461098)) (.seq (.w4 242845377516735282 69738807862954398 208929661317490506 323239206785686263) (.w4 101269000433506093 86631751880351746 128706973677324918 287608849390702106))) (.seq (.seq (.w4 349101446611274654 69739473815146558 235987959807551306 291542038898223001) (.w4 12466127651416406 66927876362405066 151649507903475754 193594605417736474)) (.seq (.w4 115619774556481822 131107770163203562 69033849118596394 70159783395535666) (.seq (.w4 69878299823123166 352626120386094786 351319781243692850 142928800057729266) (.w4 159252295754387794 55381668590327494 327153488519598550 156018228262666310))))))) (.seq (.seq (.seq (.seq (.seq (.w4 256498404088816666 205133623174566182 48066712126297802 351324690346346022) (.w4 146728871098393814 286231131302076358 196411163360825681 401463549253193746)) (.seq (.w4 160236831141865366 287601518137515974 160376632288151406 269024568896327890) (.w4 90575876230811114 132647898203491406 131100541997877182 69033849118596394))) (.seq (.seq (.w4 70159783395535666 352626120386094786 353081549926639410 328973941616617217) (.w4 331763485176565834 354168673660928066 86627151988463566 301357375877089878)) (.seq (.w4 158541908336387174 156010347032808382 204988419031892038 139968334926124742) (.seq (.w4 75265288395884958 492592225526065 193871802293618518 71989954811699519) (.w4 342354796274714842 69315392816359242 111255104176196702 111294544899017806))))) (.seq (.seq (.seq (.w4 296182054984286285 351357056269878718 247601466412701382 84798015703161338) (.w4 110552679454279614 45106550887520050 3346864095301746 2783849666904237)) (.seq (.w4 49760067353248133 50913339056394254 110838616902543177 257098582818363818) (.w4 14180425138112313 328841935487836317 325181146210043502 258187400033797670))) (.seq (.seq (.w4 93241427242717642 257064077108645826 151507159902787274 257094249440022866) (.w4 93246890594472105 254390112079913306 194714681033949458 104218938465878291)) (.seq (.w4 9645230702301154 249180514266192070 66928520620213546 106616857450186538) (.seq (.w4 354311250546987346 298582292144555774 194852863016772106 104505523332421022) (.w4 109814654891528034 106753750880422490 1794456958045147 192605143578910541)))))) (.seq (.seq (.seq (.seq (.w4 202738722665239898 142218176287017638 378239544206068391 273387456734502366) (.w4 143061763919779502 51159444145149746 55417076418028690 223002143159289845)) (.seq (.w4 112805355451917606 16968799777105191 363038344897959974 40322860285501698) (.w4 20794648984748622 217233027222016513 3874552404838406 137435059077743126))) (.seq (.seq (.w4 146157799470342958 250593038968099282 20899523492905186 194013381667788190) (.w4 340516464261927426 139553522653403674 18793215699652566 150101154937242734)) (.seq (.w4 202316829283364035 208795684338076138 350229240757296426 111678742628870250) (.seq (.w4 84937662004922286 77202683670891770 222158937915986382 160515896887683162) (.w4 255230645718034222 143488249927635238 403849871479474386 13163840827625586))))) (.seq (.seq (.seq (.w4 72273001692856670 142645061702589126 35399844295413642 3874638319387262) (.w4 121351315067044954 121530388519783706 69456061617736934 84937661952502994)) (.seq (.w4 74250117109848530 403849871490225974 151506330853904398 218391478670363975) (.w4 413144434153296257 160101217546475566 156999448015607870 139966642755015122))) (.seq (.seq (.w4 156008191022403754 247320489594785754 289848971228284422 13585546479215282) (.w4 18792782005349590 39202067250218202 312543857470279642 383169561031156545)) (.seq (.w4 143768247196258766 141098164808915078 105347931000347030 16403092377508162) (.seq (.w4 18788895062429626 142501171637978222 35399844192126034 210484850864525274) (.w4 78612830 0 0 0))))))))
def a19 : List (Nat × Nat) := [(624,20513815343994605297831),(1812,64305319266670789003585004010747461696),(1750,277703645900624335364688791573882649247808),(1909,2274948267218056554463117458344742124417253440),(568,281787699181374526303757622962636886442048),(2563,90059395678355995503851165757145841680),(844,143871470702081848601379020),(1725,18819108528902593047287357963482655151932807118912),(2296,4178681518339249446624767720546321),(1676,2854841154338435373100854042599140397841203264),(2508,348491351847866880348114697446841343606848),(2337,33899370731001203971495206392674451487),(16,38387564173817734320349195),(534,55706729413124584652870384629666685037434442111444153631351193882752946064730854902587397),(2127,115759333124477816443879429),(790,74607343338814958212795509937307525130),(2104,18818417106426192177037689384974549806638660976650),(856,336004892239199460834979030767422703800876836185686046),(23,25578553601559016106972902385454784884438592552968),(19,693282995584776862100202094600),(361,395111123073240018209293452617157124931100505264029712),(100,7748509380825207325281191450861615),(740,1109252612881088642025908445344),(447,217229099961947818295744616023332329854363466804797530769872764958),(421,10709429221161572450188208621715508),(984,1109270748945139196207572574368),(758,135409100721789684856250528),(12,42373280410530410519812289465635971083),(1366,732949365503261207503644729349),(681,10953105364791668906486378140180628),(1942,49145434764554495750151689717755716597088396902417),(393,2819571885945203388572128990593069),(2377,5131999341600316011157538127052939),(147,5731528375647659636180610940119738170447495185),(513,386135676945890113388226542552652577609189118750089233),(96,47135702752189169313263904454193587073933411319825),(1551,792319407653467451461468553233),(2220,386137595211449137137846426154331152446054448171966481),(1840,64162438681676181571234599254853228397817645488514290554748661014492100620271972742701068),(599,1698668364112622792244569333875944184349088681453488483609529491177502)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 81563548595981689 263959531352951066 157699922744384150 144614549275742670) (.w4 38918264401235878 78747248400076770 222195685742021730 1198173753255681)) (.seq (.w4 154466568454085014 262693301767310242 111537369466211566 85079035211090614) (.w4 70300495065058690 69315345531209646 349101463791011786 150101155001213618))) (.seq (.seq (.w4 232575376045310326 142778867016732554 64107143605584406 363710392525459518) (.w4 349075257128986534 357126326902005202 3870326355601818 1519304027997402)) (.seq (.w4 334324877969796301 145736025082236526 157699398800969670 239189952286491350) (.w4 156992713537164654 363740752448785314 148130787188083962 13159348186321106)))) (.seq (.seq (.seq (.w4 15696587216847198 160656316190884374 269306078232381290 312509669558519686) (.w4 410754912009758819 410778877728067466 336581900571453121 363748573849001438)) (.seq (.w4 68048643796177354 139972969280767850 144609102876050046 105205985489557298) (.w4 139974146272989354 267901589688985339 157707078117305546 18367111962362570))) (.seq (.seq (.w4 312371646455946102 150099741916860710 160371585621626838 57354909769471798) (.w4 7952640964891094 634806923231238 336575436749603422 30480564749144078)) (.seq (.w4 39199747884516438 312512491630170182 352900332256165998 132933151891099582) (.seq (.w4 108159390664953626 254106159011924114 403427577588556966 29348578970898030) (.w4 154462595514303274 48775072643490490 21321748823999622 56792479585078594)))))) (.seq (.seq (.seq (.seq (.w4 351074048029951866 352910150781048630 144609102876053438 142501180459258322) (.w4 35396670203171278 39199747884515966 234408506991870819 235106688122163370)) (.seq (.w4 9222662752502626 160515518592123414 53839537871364786 13591559303144798) (.w4 18792811960668094 13621065736979674 69740328264478125 353745801160628062))) (.seq (.seq (.w4 269020123780689002 151508207760773134 157696757419540830 195279220089225906) (.w4 39899578522211722 22450840024586778 38214585357632022 12882060864983406)) (.seq (.w4 208934338587853666 344467559236152427 162210716698347378 400052574993459110) (.seq (.w4 195133315753775490 235108848573420974 118576047812182482 148130787174583210) (.w4 13159348186321106 146579024113762654 142778867115822986 160512323117318678))))) (.seq (.seq (.seq (.w4 70404859678499506 13584889540578398 116893000639122806 235102874242584414) (.w4 105064153711055214 150101155001207726 38918216951464310 160512035546273866)) (.seq (.w4 35399844290306738 39195964018066046 69182144862852914 129983378056613534) (.w4 209070330014404994 150104741258791218 357126279556173814 68473136919946006))) (.seq (.seq (.w4 225261119879710590 235109969415573958 143060737388511698 39195964018066046) (.w4 16437477780685934 231021194926566585 352909609578862758 104079953469833254)) (.seq (.w4 139967896803152282 18788572940010110 266807807327143002 357132146534982829) (.seq (.w4 139967905440935322 67801618606129790 262692893787626537 69178602401500814) (.w4 136589892372334518 160656737193889562 84798500961554203 148130997757217662))))))) (.seq (.seq (.seq (.seq (.seq (.w4 79591398347440966 160098683531336471 160374519195176778 320850637882071830) (.w4 120265069364714973 146160462538411338 352906285367632662 64107143572688778)) (.seq (.w4 142920090065375702 157700721742254490 232569805602364910 33707824630400902) (.w4 19921468179059154 67772198113712102 3870966126543806 233097151246041622))) (.seq (.seq (.w4 136697855991808566 353888067567421374 42859515303104970 269025973240801022) (.w4 351317260097884630 135997544528159790 150103976806125386 142507352185447470)) (.seq (.w4 160655513140793754 403289339852793599 137856521053212334 85786944627740270) (.w4 160655513201872850 295626225089744910 16544620080079922 1347960780691162)))) (.seq (.seq (.seq (.w4 54261309080015018 158545194024636458 375980206637778142 143486252541871038) (.w4 69458118993413343 125897129015579086 160234211198439086 160099538384135934)) (.seq (.w4 209071923532727518 40326193266626542 330381938961483526 33718102466429042) (.w4 63300957061452242 206255249810727265 204990411895543518 330383184752477374))) (.seq (.seq (.w4 36244715766091986 269583829323419614 281275344483320906 139968330600481726) (.w4 352938802463188782 353888604586316233 102670108796592110 79591071996775262)) (.seq (.w4 157700979384060550 142920012527764490 208929158857298330 136311647230536923) (.seq (.w4 137157459232361578 160197859740290722 296329282364706650 366414369792528418) (.w4 79734369536510798 69034862952124930 205271886828736442 57915076351037902)))))) (.seq (.seq (.seq (.seq (.w4 160653559087824898 246188177362591198 160093782959791274 95916822543276486) (.w4 102388633879519214 312226120117718622 160373780482033214 129451514892456402)) (.seq (.w4 244960691688640585 401318830363057550 349109882013681882 111396275456903866) (.w4 129412147197584914 70400960043314 111820837255848618 28785710621853834))) (.seq (.seq (.w4 401739973269979958 142786391957639578 403988135130239442 33570471586369902) (.w4 208929167503590334 201196487063279755 349102275727922818 342910289909975738)) (.seq (.w4 334045317677291314 357125600930763206 160410446659397378 38500836374414425) (.seq (.w4 61257167744864226 59602710729268794 107034139248627922 61405039045447734) (.w4 146016963303382538 340205952055838578 157699626460840294 16686233610427914))))) (.seq (.seq (.seq (.w4 156015715862908858 151503981642417659 64952169941502950 196117700761159510) (.w4 301390810977338822 56226269700366486 205126064205009234 32444829363803850)) (.seq (.w4 15698146449494082 61574251073045014 299278271190081826 33286462798501570) (.w4 78894319789900734 144188093343401910 79729984349477706 48624877452994242))) (.seq (.seq (.w4 70584611522545582 107034130768529818 157701026615724170 28922471080464498) (.w4 33710977150681946 33570471572606938 33289207062270362 193731034858198366)) (.seq (.w4 204993285037555822 269061269304712670 296463594396397049 284085670575144966) (.seq (.w4 401743370440090818 379222000803580802 146441679834251882 142501085870102214) (.w4 29489294873399682 71564910069310 132751674 0))))))))
def a20 : List (Nat × Nat) := [(2220,702380194000305231632534734093282500272145),(116,47136249125892879176840252945598075701406304829457),(1895,5753936660875595602670646806924434786065055761),(966,2854835704669055690404042207163405182677123144),(1733,23295158005381948058684076566915270191468207677497),(2279,25913408625355842563761380919277830610403124641720269550329873),(159,702384680144790971571303774841153148682257),(1529,49851566813345119096599337487535579141),(2315,11419063233970535389475850738520501719440931561476),(449,56997134255027632304378758741221479859649932913262077385044904461936386777092),(2507,239475449186031353252303316207309021069821121866637316),(794,42374274431830324092428045468466372732),(1570,239471247368824037208985143151539425342407936731095072),(2436,2776774931691518369156881307071778154582786100),(1139,344399654694678634150696237495939884228612),(273,2596462889916075594227547428356101),(1922,281389490293369900836741892201614128089003654551822341),(1911,18819108528903256626748638627167620810382233673733),(1012,10245456128866153481025960714848427259103948542809389071179781)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 67067668855066577 2472983245985586 36382356715668838 330241996322144875) (.w4 36382356711346242 108731560950596066 79449634411452878 90715964975810502)) (.seq (.w4 242424668308711802 331511824859990626 54399830352791938 32722451877401042) (.w4 379362300312096730 31878396188762266 145311463169789870 367678700582142534))) (.seq (.seq (.w4 206536742042149174 330240583189993202 154459911033786578 158551133932167374) (.w4 205271886817464290 56228953958061442 57915145089516054 204985262317305858)) (.seq (.w4 373835623306954610 71286989183329846 156959660557535146 29489024410397038) (.w4 150062230676505398 89158081756211446 403856511578835431 89159309915918410)))) (.seq (.seq (.seq (.w4 72416632985849838 140955413211451398 38496283963363290 28925108209779794) (.w4 73256334512163186 69737536521701694 349110139624949698 143486338424965606)) (.seq (.w4 39197106525902174 204985262317305858 144187225547671410 89198759265240418) (.w4 98872498860920945 79591862552173054 142787225136340490 33292626097672362))) (.seq (.seq (.w4 310819252262740010 154470966392071490 205129358332463590 56230543095828462) (.w4 50455830554411454 72247847355858 54680867366314298 7952920120201246)) (.seq (.w4 321235329363412254 46128758394259190 277612411814479989 142780391839697506) (.seq (.w4 379362420458723742 16683411900537398 150100832752435542 146719452512067506) (.w4 289567457702911654 21181346337457438 66357740792512942 48485978445514586)))))) (.seq (.seq (.seq (.seq (.w4 141799283918835682 43700186286327358 36389773987874414 250416980555273922) (.w4 416661093507727502 146441653793783878 56230890998663026 214555354383746058)) (.seq (.w4 30054044658501298 141241646911000498 59605498170908934 65093070641239538) (.w4 205271886817467150 34974079767220158 142646577696146522 36389787016562194))) (.seq (.seq (.w4 493042980685374 44543425863419126 293650137401066178 44865986626659242) (.w4 69182935983793857 160240086677785794 221875079292848138 287179163762364586)) (.seq (.w4 206677887311741506 44831180065545742 5279487662166226 15129625750603606) (.seq (.w4 44402692608819206 293657915627865330 205271886816289706 192745868144611310) (.w4 3871996901266818 299278271189025882 142639491190948874 57955036853110290))))) (.seq (.seq (.seq (.w4 287035948093998037 281408922289117178 59606636671475974 103941200068411974) (.w4 17523833810387370 492587801182806 51863338873323530 297879851303503294)) (.seq (.w4 205129358335215214 141798936015869642 34974079767217726 36389773987873882) (.w4 54680867237861058 360929722061194211 98874676334895578 59607139205712630))) (.seq (.seq (.w4 5560966949048370 351863048701782 48485643187324354 205129358468784278) (.w4 193871776641521354 54676993120994878 156997047230074842 39199739197588402)) (.seq (.w4 143065912811782146 142532958693688330 196962125752239929 278871889415837426) (.seq (.w4 321233826398150982 146438424065019858 56230538800207206 36389773987873302) (.w4 127967608975201986 201329114335907294 383732687343259314 136345504304271138))))))) (.seq (.seq (.seq (.seq (.seq (.w4 13452888010985669 147426919321246138 209498491127016006 396258027454140234) (.w4 69737562340134702 98026656470730678 204987577134554618 394000656894072554)) (.seq (.w4 400754720541971982 193729411281129430 400791558534009346 98457501925706453) (.w4 69175461716921758 70301801043140090 107315227899923870 98731726985440190))) (.seq (.seq (.w4 287283412293194010 2469916774205486 383301000181094787 393618159868127218) (.w4 298857892683391433 323064362661519670 204849687119734846 193590314521401014)) (.seq (.w4 16959990847312166 145182957891948502 36842755650686910 145319649737647601) (.w4 133775030824931230 338827116120182070 313635603841222458 8235164161344998)))) (.seq (.seq (.seq (.w4 492588013922962 40885655617340750 362479260376043522 145182957891945022) (.w4 154606515621924798 155305525793460510 389213615106065975 155167807619537470)) (.seq (.w4 154745341717186422 12745827645238406 71987906277347474 287742294125121770) (.w4 80152243971235334 43005892078143894 287779355567001902 140396899939455209))) (.seq (.seq (.w4 287742496081511458 247632019918623022 154321291087644714 208929515321239174) (.w4 153758435719028723 210193549938991090 247636306279476014 110693451484829826)) (.seq (.w4 78885954318174778 140810023981484182 105907406165968938 346992987052118302) (.seq (.w4 273113393792128818 403037671653704902 198661945107360333 364019693440800570) (.w4 155171711962221007 194433566891386518 193304999916012742 162206232615654778)))))) (.seq (.seq (.seq (.seq (.w4 64398509970888062 301531647202100642 154745298985878862 288446182465973382) (.w4 142779228103053590 193452308780097866 66645478022387062 320999265219842362)) (.seq (.w4 154041877647663109 320961474000526210 193452308525679910 66645478022387062) (.w4 320999265219842362 60455553810108697 153905379328984774 265502807522215706))) (.seq (.seq (.w4 320953154544805482 257202495434196838 80151458073481506 204708580425404398) (.w4 162206232615655102 46375744845190526 149264345054257518 364019693536872446)) (.seq (.w4 52002521597808926 50737829547540482 51721037769541238 51861779517735614) (.seq (.w4 78286811802050938 84796623868594366 77197134692292530 384569883735429214) (.w4 101826676071926410 107738217503198894 352133679485246 201185654843838610))))) (.seq (.seq (.seq (.w4 301541852174157822 354735717984182638 154747034007439866 80160588928724102) (.w4 71428649898152222 116182204789361294 217055293934741610 4580765204023194)) (.seq (.w4 8796365895964058 50741763822652290 45389199352070414 13022510533902338) (.w4 154846691445641518 141516237041632802 389212631716007742 107742199139991802))) (.seq (.seq (.w4 204849657166106530 21190181155048290 352090723123214 193307340723520754) (.w4 146443264512300754 254669194745024178 253269348935736554 119137941396458762)) (.seq (.w4 201049882645435970 202454963804114922 8837661977029198 274511956530105921) (.seq (.w4 125893873181205566 8800704017273138 143353370530225386 381050385735026738) (.w4 110988690 0 0 0))))))))
def a21 : List (Nat × Nat) := [(476,277703644683546034115294647491696943030277),(887,10060709061557904863800512759570544),(968,3298274640104442662134561344056128689123853851530030465100),(871,11277628876860230181348436912521270),(701,859447453416996490781278343084243039974687022472489348840610314240044),(2041,1064705511587901903059299737739),(1632,747749032103260390206841602079),(2796,318538693370778537485707461307429921587242),(261,2230308660542729905445656807324491464007082028),(397,104499784846053882887499356296009614229454355722083839239524565002),(148,2609468975262508307325392676755170306199978028),(560,27319381323143145554034019503540225381653603089165957726683180),(2863,500937849692950489490177842655480053768239),(627,1341989572060583168011840610348),(675,737771221755924786653649562198688267714604),(846,222978674239151560413474193624185502214354194441921439108721639453)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 117453163012885817 209217939535505514 370037678165399350 354029861521654118) (.w4 69175849343065762 155307660552375470 44684167604935754 153760024898248858)) (.seq (.w4 382184016586018818 154744598742378602 209212656794152070 73819009592397694) (.w4 143353344952569018 208930709342066386 142784906026716647 36251197167833026))) (.seq (.seq (.w4 143353344824250642 12598086163042450 284185602885357870 46799542140996594) (.w4 162203797434732834 114632881215444350 92117060925466246 125188115578162250)) (.seq (.w4 142788632709271698 153755708384024766 343751700006503438 401036195518285694) (.w4 143353344824255762 346992832419929626 154887513813620406 86631433079466234)))) (.seq (.seq (.seq (.w4 69456276548292898 149254303350853094 143353344952567858 382147957131907378) (.w4 220326864114223030 154321299621747538 154751359047903438 209212656925092998)) (.seq (.w4 114632937114765310 400197637723984178 140956103606767594 154189337008345378) (.w4 382176470073806850 128567640604740702 209212656925087094 73819009698435586))) (.seq (.seq (.w4 48347702046959238 369088790196850990 362470816793005659 36954210143109602) (.w4 343762531758575106 154752132142665306 143353344940387462 162206228319768722)) (.seq (.w4 76216858741413246 140948979052122402 154745268985080430 400193432801979526) (.seq (.w4 134056187108233194 246090032161163382 251469092021930398 381051068520015577) (.w4 122233264197150434 20163401696745274 41451517515994586 48907778340231358)))))) (.seq (.seq (.seq (.seq (.w4 82545176315110198 201190370802731318 388939665175807918 114356547373698182) (.w4 144471320405673910 228629134525276606 41588273558257850 351845869879898)) (.seq (.w4 44685511951187982 154189203800268954 140814241763104118 204568186606915454) (.w4 193589365373998782 12599847162810410 129272122784944418 149262695709739058))) (.seq (.seq (.w4 401036195518557294 137293584129239311 155167103245560838 149256481197720882) (.w4 46836775249580350 364029176721122365 128567614834935726 209069037246294286)) (.seq (.w4 400197637448996666 46834344322338794 369823323762263425 153901144681025825) (.w4 391323646628924202 141938406445746134 242562820189530382 162204681981077126)))) (.seq (.seq (.seq (.w4 204285186708018558 86349691720543366 151086403325724906 154752175011989366) (.w4 346990530623903406 13029503013005603 139684154207438134 401037707357660806)) (.seq (.w4 46947236381955454 85641383880757342 256923936539485962 89441953104593126) (.w4 44266632339849218 318138731008427250 112804758656852122 73821071236075522))) (.seq (.seq (.w4 154742180739229318 162206232615660678 373310798584550782 208931035752763350) (.w4 139123463507059539 44263578978418690 316316514052942402 205548414035499674)) (.seq (.w4 143065564791772886 52819055773028418 293657971695486454 52988886568345410) (.seq (.w4 17382310361236918 50595129211421842 322363952502474138 205553001024786302) (.w4 154741265911452162 316282159776339630 51730216053441954 89448511751783962))))))) (.seq (.seq (.seq (.seq (.seq (.w4 13027304051511570 43001206257946606 204285191332761902 382174769325084738) (.w4 383441415303925466 125053369644291894 143350841025693614 223004977795997967)) (.seq (.w4 47791941639277550 71989839050648130 82966933653622930 69456061544728942) (.w4 318148755773139602 209212656747745346 73829051295797118 205553005355542150))) (.seq (.seq (.w4 80155907496941270 154885959232065734 361488977396209326 202030792823212402) (.w4 289156790217673962 73823193006549930 346990474549341294 141521956982065362)) (.seq (.w4 245950321001039846 76211942045321202 382184351331977150 73823197305966462) (.w4 22588995108179290 89720791067329518 51729193851228086 384011439132317262)))) (.seq (.seq (.seq (.w4 204568104885226634 209071446830421694 85641186240301106 400199286993391814) (.w4 346994511824097258 50458845852240375 332492318516512010 289153281231627190)) (.seq (.w4 133775030721643854 139403014209998306 69456061544730942 382184519128124034) (.w4 154189315333491190 271135171553733546 154742180739223594 71991591322851126))) (.seq (.seq (.w4 371199736264329426 149256481197730950 155130322445604526 60310568827558554) (.w4 151083689001033754 295479445627414126 193454267130915066 154742962434802886)) (.seq (.w4 72007647696558 44684167639532778 353860255287078 205558717755491570) (.seq (.w4 139406381533827586 133773514920888246 209077240655187642 69176291852621626) (.w4 145597306500492078 343302030870646814 333900088694482354 293650128810869006)))))) (.seq (.seq (.seq (.seq (.w4 193589365373998454 371203949688169015 265787215959494802 380636406463531318) (.w4 205548414035502726 400193428492587522 204285186728202218 265827120348867718)) (.seq (.w4 117870217139259773 155170328769923458 371206522307285190 146441014085357714) (.w4 346990530290458138 58344023450519454 193311901746921486 154746776325265106))) (.seq (.seq (.w4 112807331342265478 371234684706168194 351644883552905269 139543416659840294) (.w4 80294179591755574 49577231820328274 80295291963244914 273246534628084730)) (.seq (.w4 152352662675588766 236234589625058994 54968552815527746 155315082227024886) (.seq (.w4 346996388954974518 400188360431046698 53693445795680234 50737829540855810) (.w4 153757065385674582 44684167639539282 162206228309287066 301120094989653374))))) (.seq (.seq (.seq (.w4 112811827066410670 149254303356365738 155307488524310714 142642055415273434) (.w4 265787452243388718 58337237513343250 44685511910424586 139550409060323358)) (.seq (.w4 205548414035497002 400189301029016066 154742962566402026 58377249547818670) (.w4 226380392740228973 276481757344500418 102675984573336094 123360413727657850))) (.seq (.seq (.w4 92959703153052218 383451353799395262 73823197305973358 141796689667885286) (.w4 135568223752490510 261712056297654986 84937747925372714 209209177813747638)) (.seq (.w4 107736993643038770 141804339016306974 155308193197002254 231832502578779822) (.seq (.w4 117171945759639718 92959230812031342 141804338985904750 73823197422234758) (.w4 400193428656563846 151086398960766954 58025157609328958 54099974))))))))
def a22 : List (Nat × Nat) := [(846,6043849075700176059313662125138608228948869149),(918,38883975784522907988743380371482337308),(1786,45309394430341888948380185494887207575283729268813),(332,40047739952095849815043599609842884636),(2627,7139962816313078616226305321181209),(1723,13307995985190065450617909177309421867543042683832472160233483798636232733),(2632,68791991142140225040029057714886385708),(2260,2676387545574928854975272286091745679181881388),(1013,2676407962516944111283080088568191585274568748),(2794,2676386183282122966442640048744144467506241580),(672,190835578903966597394153187076031416035669663802294411),(564,33234188813260745626845510549786427420),(2189,23097932887182390377333660526070685725),(570,23112548373741885201672133433582143805960179769374),(414,495228004653099347746501435436),(660,472486912882242399345710356179463605350516232059767501565770769124231506693668894),(622,39050129291433637527451332177440489516),(1426,21924955613447982169474882663137001873560316510238),(412,4252017)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 51448470547540349 155170878424941506 129983158809339494 58336378582929718) (.w4 85924946209874802 84235941724752278 77337842107882766 382184518835701678)) (.seq (.w4 162206232614869942 73823197305967998 120263471671748230 42999677489451206) (.w4 401037707357655346 340800326325868338 86345071505641762 72939408658342))) (.seq (.seq (.w4 69455520393006890 126315931201118586 43007391013210766 401036195617509682) (.w4 73822720520951482 154181206365382278 204285203984878938 114326114309319790)) (.seq (.w4 112944735902566326 143353344952571566 30188395268706071 292246125476513026) (.w4 147432262217046718 86345071328039202 84238660446785446 84939242732068110)))) (.seq (.seq (.seq (.w4 135893708055447702 154748485940088314 193589365373217926 346990530445252406) (.w4 120264889036638438 400193282428047558 154295561063305194 238341571636692882)) (.seq (.w4 69456542643325274 154744710421490286 73823197305973894 154181206365382278) (.w4 204285203984878938 343016591492197486 131803293151201786 68614260918389626))) (.seq (.seq (.w4 146582241057245066 346990530623901998 120264889036638438 400193282428047558) (.w4 93103974370742250 126596044761008734 135894133335730478 143353344698164498)) (.seq (.w4 204285075139798662 372040360101056279 144331029605984554 253264882177743202) (.seq (.w4 69457534778281274 53696061486074222 271135029816657530 154190157146695302) (.w4 354732281927898798 396393318746759534 492630734875758 352915375195382)))))) (.seq (.seq (.seq (.seq (.w4 193307340723520754 208930709342066386 69457586332139567 265226855690865026) (.w4 346990530357169658 204285169584769254 265259355974602074 155165200574393033)) (.seq (.w4 146589400686725486 154883386200494370 112813194022559090 154745479220629506) (.w4 154182293290167430 135923605448364350 46798704663924025 73820255389033534))) (.seq (.seq (.w4 373310914580779326 400197637570498326 345133469264318442 209210651089642962) (.w4 269414119176473786 152358868990231358 131807841515801474 68473523430694374)) (.seq (.w4 274515852082087826 401036195708211270 400193282427653626 274547737879449578) (.w4 345300533964640529 155023243509171278 263254172910297022 133353127557533974)))) (.seq (.seq (.seq (.w4 125894148075097918 133388664153910382 238484366591207701 114636592143997170) (.w4 400197637570498866 142929486327418858 311533754298991446 204572129386898030)) (.seq (.w4 224697955185918914 52433091870271058 46944145053123006 69176558003883934) (.w4 385271685556022062 128568405187832074 209071923776653238 82581600937022))) (.seq (.seq (.w4 46801114026811938 162204102468112690 401036195518551422 321908678420009278) (.w4 345303741996532742 155164114060644290 369655287563488974 133775151033297606)) (.seq (.w4 118997839267962318 52433091782574758 11901700122149310 46807453531575670) (.seq (.w4 128569603491172658 209071923776653238 400197010677237678 155307965538701290) (.w4 241823790505857310 111538541936840534 388930168700735046 209212656937282158))))))) (.seq (.seq (.seq (.seq (.seq (.w4 155308523670285422 204284611486355762 284224049015530558 154323017554659898) (.w4 103235249410607030 396676777820366562 149252117205289178 331935506128897470)) (.seq (.w4 89872605413581178 111540625082354826 373310914591269950 154745127051398934) (.w4 209071446830427270 346992652336957490 135923605448364318 204285156909456641))) (.seq (.seq (.w4 303223653032633990 155028277143998298 147422929521678302 261285905584300750) (.w4 76212161120248414 73823193006939062 114635127545467166 125619033927394950)) (.seq (.w4 162209797380582510 47781792668521854 352485865759086 67488056205968830) (.w4 401037707357654806 12605833211254578 69456851894469646 401037707357652302)))) (.seq (.seq (.seq (.w4 162206198197988462 11338557021689214 145179921254121482 149254303613748559) (.w4 162208946984265982 193447824815753870 198514614778140030 347561808289933894)) (.seq (.w4 71427683505081794 145182957891948414 209071773240461818 125611655391545394) (.w4 354733308601337839 73823193189781270 354770399755839110 201327088174573557))) (.seq (.seq (.w4 124485755297144338 270861286029303315 354733553461300690 154180661082401926) (.w4 114356547435042478 125611706674513846 354774613082311818 198521207765145801)) (.seq (.w4 303230126522149491 315328705789500934 66645958889115570 155163723031709526) (.seq (.w4 86349662725144586 322504664046045814 47789566659990018 382318101024150906) (.w4 80153669911253310 123360332220016482 84937885381627058 71426394972817526)))))) (.seq (.seq (.seq (.seq (.w4 73820310998420978 346996552027017198 202033108051235118 154180660965086834) (.w4 412821685697844910 155308373275772478 140951208219185434 153758938090900470)) (.seq (.w4 73546764713535670 401036195708211106 198521972248355178 202175666383301742) (.w4 353860216886894 204285182653957566 155268925206630430 401036195396787758))) (.seq (.seq (.w4 125471506105671215 275077719752121902 323912039025936274 76212818246180070) (.w4 71848607436179406 139552268833859522 114782402148633082 47643078045542022)) (.seq (.w4 66077799129096554 79737113722945546 401036195669807250 362088749235376158) (.seq (.w4 76073262002409565 69172860142299694 107316112438399258 375139548473002950) (.w4 89868503556230830 124485811331208898 300973061069409410 15698494312486250))))) (.seq (.seq (.seq (.w4 149261432970215426 145182957891953138 362049437352660870 154612343706685638) (.w4 271237895507355270 56226686316253122 51444291525224666 362051455912710418)) (.seq (.w4 17530413686132934 305616405961572362 154612343888877258 271135029911817354) (.w4 154190157146695302 253929061285697198 82968668662470194 380908123406931834))) (.seq (.seq (.w4 149258023075645854 359798891677290498 205274811838567950 154745586840966854) (.w4 94228191971055278 204714755619399302 11755894809100954 782347642536178)) (.seq (.w4 359655796165246978 141516236906768110 392317807266041858 139547282385742478) (.seq (.w4 48346202866261530 209210655532847406 154327986904827954 346994511828683914) (.w4 46805344709552111 331970784947279230 0 0))))))))
def a23 : List (Nat × Nat) := [(1718,3114402131593565714753526179682947530273199472379324923981),(965,60452637286762437425971244),(1924,22016489053425815662490258545603237687888724983824),(2716,2654071827952355159736027868063800564342939692),(67,581894085523378779787896119340),(802,72846451502310544068001836),(2172,328071085809333000273504470748815302164511),(2555,2687518861198004071355537156046803835254202382),(2358,40047740011525435399243505944863539231)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 23407738566681817 78660200763314 122100472427906990 141516236983566418) (.w4 395131474701389826 198661945254423438 73820311202369830 139550550654392122)) (.seq (.w4 112946277692415514 346994511828814454 357551056111837683 76354182926504082) (.w4 144189291437295550 73828510340688862 154745127040390970 112948068693781638))) (.seq (.seq (.w4 346991780420982286 214558658274299623 27520705496686042 49470732605004278) (.w4 286473144025292946 254248309474534318 48343402446921246 192882430936421842)) (.seq (.w4 8093477185328514 35150989480363862 73684001861610457 42152709598679314) (.w4 492591946727430 44685511951189230 362332097672193222 154749142831140866)))) (.seq (.seq (.seq (.w4 112946277692419206 198519558464801398 154611111175722510 204285203987893990) (.w4 66930314935244594 147427249993484143 70587205685153938 370923866382607322)) (.seq (.w4 154182610813660102 401036195430074998 394005187999508466 134197913359291918) (.w4 131099292023066942 69738241188497326 394317633983687274 140528815467991185))) (.seq (.seq (.w4 60036571136721894 70375225884994 44409117880025098 380625900950586602) (.w4 154749142831146182 94228191741160582 204988526398613126 154322751376918066)) (.seq (.w4 193731387010785778 50463977212714198 272397411003600990 66648432985709822) (.seq (.w4 155167442637234178 263823956133354714 149254539595942302 48346202866261530) (.w4 198655704683450670 204994741138302962 82967071005544746 11904666966920770)))))) (.seq (.seq (.seq (.seq (.w4 127022023640289182 383732420753950654 154190157146692822 154601834095905930) (.w4 155313149360279270 205270575825393326 155307913795409362 369193712843428130)) (.seq (.w4 122241311896995574 69174595209465410 256216448308677178 253543277657008430) (.w4 44543425812439882 162206228473127066 193590314413919418 305756288847129710))) (.seq (.seq (.w4 154190157146686814 154321531606862986 208476736839685806 153899813011393306) (.w4 294635879954714586 236375872479495678 249601309360982130 94235987107323418)) (.seq (.w4 154321291042687018 64393304678274734 193311901746790410 208930709342066386) (.w4 84801902681168491 313501201501952903 103099833368776982 210757496426139610)))) (.seq (.seq (.seq (.w4 85079859948104418 144197258523380582 154745161310214762 193306172293590150) (.w4 155304456397592374 128426718548398594 110556510822142266 75370974605807910)) (.seq (.w4 112949400054466674 154321531542638878 204289795304917034 347000490386333210) (.w4 69738022018389507 144192280948447078 149258156142701130 76072531683903486))) (.seq (.seq (.w4 162206232655103918 193450058113158330 271135485415855486 73538213251453214) (.w4 154327986938775958 154008047491159726 66080947662298354 155022354220522370)) (.seq (.w4 44543417255790306 155169233588916074 48063555536366486 288305299938419050) (.seq (.w4 389073504800021666 127299646302920018 102529955462319702 70300486487313810) (.w4 76211688624949174 114782423382691842 86348498752448498 151083937944505282))))))) (.seq (.seq (.seq (.seq (.seq (.w4 271135480835940850 154190157146695302 305793612113710218 155031103037182185) (.w4 233276606886513266 155166888742823166 402161927800300730 122101481738938958)) (.seq (.w4 401037707357658650 114775796362973226 205270576895567494 118152584654062682) (.w4 13028313138007514 271134205517435026 143353370589466926 192750579651389426))) (.seq (.seq (.w4 287011197262565890 265364865910375250 124776241124023550 330815614838706270) (.w4 401037707357651314 192750579651383274 41037580606604378 154038600549472474)) (.seq (.w4 155167438510559170 394428001723293114 261142964535893294 85079688136695810) (.w4 402169031729024362 76071144445120066 59041333085013934 193731069038625882)))) (.seq (.seq (.seq (.w4 162201671493157898 204990416044101906 271135029920606646 154745608005947434) (.w4 151084139801816198 359799763589469870 48103412847545534 290704807925457357)) (.seq (.w4 376297257124964810 376266410429458377 144190249411874962 143493567089675602) (.w4 271135146075817302 155307265484853550 80160588928721394 48103270934057158))) (.seq (.seq (.w4 336725012980245461 178530935146087794 176138367763420094 175153286947476446) (.w4 174731104573527042 173745976487253018 172760857017390146 171916466446210150)) (.seq (.w4 171072101644833938 170227736843457730 168961133806818554 168257463544261222) (.seq (.w4 190916070319789350 176420908027160102 197812370322166994 221600210215572966) (.w4 175856673611908662 179798393009804666 112807481557980982 202457051201344482)))))) (.seq (.seq (.seq (.seq (.w4 223319341209218 52706835795215598 70568501772302 167412360177845482) (.w4 250728918754202254 166143051117297894 164602231623717478 162767885449892410)) (.seq (.w4 164035755499524618 346992888255944374 155167111750681910 401036195447908750) (.w4 353808859992382 205553001154020594 144194746082857474 64428819583275302))) (.seq (.seq (.w4 153767025514588189 112807331205424774 134054782421273938 141935954086668002) (.w4 55952186223955894 293652430946895654 139545620003365230 73544668626751530)) (.seq (.w4 193307645533423846 400190546700211578 205553353258378886 48066566180246018) (.w4 323033620553471662 347411355572830222 142778953250571038 376684761608951950)))) (.seq (.seq (.seq (.w4 36390452736102678 140393897643020522 219486957252710674 71989838985895194) (.w4 154749142933639314 73539703635520646 193449912030136550 204713266161460498)) (.seq (.w4 162206228320032438 20166893505156478 141934399223304230 202316318138761226) (.w4 380911945911961022 362471108803240314 193445737316814718 204572528673105170))) (.seq (.seq (.w4 162206232615655102 204703074216908158 383441415247038834 76071144534120246) (.w4 112953703611697118 141797725027374454 321514794342220810 305756932993126694)) (.seq (.w4 204890837372834094 138313986601069333 155023719988536277 313497254290591578) (.seq (.w4 73547576365224238 25411733718279814 345310923415560158 374296085774405866) (.w4 39197347055346638 321514794301325722 151083753321858058 3499431368058))))))))
def a24 : List (Nat × Nat) := [(2358,4888640130871075416891382659645471),(475,2832499554318099176862009301028380224128262169),(2623,314469112323239501353822953479),(1761,1332094212069337975657090769038),(2172,628946385117077286096613097516),(2673,1557130717602906522058838943407340347341987178722307055632),(341,5152328788391287568549888087392286),(1373,5152328792622527937201090198863902),(1454,1395346747083590753157383996031217898141451120052234710082472089206812),(982,686092665921705958065225980189783006822569),(814,18940950324415867512087298850627845522093555537041335305583967470120662652572285042281409648382238610789819801604)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 205553237210506885 117029129446037206 382174769316564622 71567609327059314) (.w4 209212656971220926 69174638113524022 400192947381152558 154182658034438438)) (.seq (.w4 305764432151515438 107456923062151983 92265292902246702 209212175934883774) (.w4 151083160853485366 112948068693780102 374161880790369623 193594605086254298))) (.seq (.seq (.w4 193631838304407854 244261153175314873 293657005405709718 50463265438504978) (.w4 378654214608192830 362330916849127698 271142447542636546 48345386822471966)) (.seq (.w4 36533616881631590 114782402022675978 305753660363575590 346994511790281022) (.w4 412720137796687666 639617328946678 12597480831788594 71908533933442)))) (.seq (.seq (.seq (.w4 47253726322172218 399207939847688473 124767406308533238 401036195396782990) (.w4 346992991373567986 79734051514160490 372717939668226194 5851255271136754)) (.seq (.w4 86495369406386458 12598064967782270 79728902070800686 152323797407961402) (.w4 141936628227840998 401036195447907974 154606395319193594 82234110140421942))) (.seq (.seq (.w4 145317557787365338 399909900609723654 154745608005947362 346991780420988038) (.w4 204285199688206554 89447317614668903 399917756161396662 379504935929322994)) (.seq (.w4 155174868492821134 21181346337465334 492600577950126 65937534138384390) (.seq (.w4 79729228173225110 140812562366140562 122091882136405342 127019060112329022) (.w4 381050484261064378 380907715367867974 154465456007353734 50454589396555134)))))) (.seq (.seq (.seq (.seq (.w4 162209088577537822 401036195447903946 378658604218781994 155313149261317134) (.w4 8662155727705774 335025915612175862 64959304115493838 11331384304666282)) (.seq (.w4 44544770126970886 50460512364209266 380906014433149190 205270576896614714) (.w4 209069930699888326 143064100309379594 12597480660207486 198652079731052846))) (.seq (.seq (.w4 305753660363575590 378695631042318654 66078082588683341 351850306535854) (.w4 124775008551108622 44685511951327558 328278478780174650 347000765470287182)) (.seq (.w4 193589128971093342 9224217644701566 205270576994779138 204996390442960766) (.w4 155304933138960682 66510717871953582 344033148972761110 2474135290577190)))) (.seq (.seq (.seq (.w4 48347624427687806 193731408374989158 284466008232890882 153757954789025742) (.w4 154470373697463942 155313149261321598 211464538222431370 251291433884035594)) (.seq (.w4 346992609102201926 401037707357652862 284542281443251906 145322106230087841) (.w4 379507319843794022 5563866351207722 132645089217946614 113649441100205594))) (.seq (.seq (.w4 69737437734046006 383732421063542702 344037190516803318 2474135290577230) (.w4 9222860374349698 70568507148062 162205841762623802 144893962474297034)) (.seq (.w4 154462896368457530 48343711683646846 155313149279405398 401036195708211070) (.seq (.w4 112946277739073822 345724653422678335 198520816757320838 208930863943461822) (.w4 152358860597929571 413990903381960290 379925215785059754 193731039206250178))))))) (.seq (.seq (.seq (.seq (.seq (.w4 12597476605104438 401036195576222210 26538127301908142 193871802291521302) (.w4 283240214771992347 633784721409690 259453998986495402 155025618464217790)) (.seq (.w4 249609530233393434 205131144909493774 192892966444402010 205270576896611714) (.w4 155164186868125630 251297717352240814 250450364341757518 346995894854815838))) (.seq (.seq (.w4 162205846068072418 366099283337746122 141936628333878246 145598822622236490) (.w4 143070246261958642 154742339663888742 205270577089549998 141942455568663558)) (.seq (.w4 204285186792554662 411591480296451206 147429144119810890 39478263848963914) (.w4 351867368179106 5277821174874118 346993012784829806 204285186676041714)))) (.seq (.seq (.seq (.w4 79734051514160514 198514606417849270 117025753521524642 69176476409466434) (.w4 382034040424180378 118716135720325122 131804847682293210 61713733411901502)) (.seq (.w4 196126647187211710 245764740768401130 411591283816728986 68189746530296546) (.w4 314243865824923950 63976782905417585 206259746631653402 379500211469746778))) (.seq (.seq (.w4 64105932388769278 26671139217278606 10344207552020806 62278419688661194) (.w4 133774158954562858 144197267112790326 141793094713681458 359798835924111230)) (.seq (.w4 155308287440130342 205131144909492130 192892966444402010 205270576896611714) (.seq (.w4 204285169623435482 126041362336486791 73687394640536818 145597637163421970) (.w4 135886759068765322 73717493815775298 381050789250406633 209208529507519994)))))) (.seq (.seq (.seq (.seq (.w4 149258022792532266 198654411668399750 155308287440130342 224376658270295726) (.w4 381049208714104142 209208529507519994 198661554245669162 393724602202361339)) (.seq (.w4 124775008555706426 330808201703395134 335452504336698346 12597111342441806) (.w4 73686664502777354 192746052782599102 48206887067652610 146441503568498170))) (.seq (.seq (.w4 154745573688545598 48244150386235054 147427220282085609 153899091455707926) (.w4 142779227981286462 44261942241336794 155164517860582598 149263850999981614)) (.seq (.w4 128427135236906018 396248509506063430 106049913073904130 154749142746075426) (.seq (.w4 346991780270779526 192886790270954430 154463235509391874 112946574037946134) (.w4 48244150202994974 139552964658407609 205270576901068298 360475637906475238))))) (.seq (.seq (.seq (.w4 316626408628232998 496938490463313 35822245858056214 13018666523625782) (.w4 152358860321394970 383723126632164402 398228502319536358 198518501890922422)) (.seq (.w4 205270576907095998 80159661291014034 384853055307583802 143492849530637302) (.w4 346991780221488634 401037707357655238 398502928301922098 379499988159373466))) (.seq (.seq (.w4 47086785545961474 85641383880757342 154320737084313510 204996390442967846) (.w4 205270576896480614 209498929213802726 359797633201154746 114775865014685678)) (.seq (.w4 204285075318313254 244824518716004146 85077957111910198 384853115202898298) (.seq (.w4 48207200477580278 73679917135899582 135886758918694898 346991724395958338) (.w4 112983394846445854 211602995120908905 70300503778072442 3895))))))))
def a25 : List (Nat × Nat) := [(335,115248082996186377769546415770377273198648582092177413),(454,63145875480116532422623393983417253893),(739,153542988070078707693740189),(2734,38219463268018526528803600997867937871),(802,8892231458020806574124),(973,167758713145067643409490079)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 85359883122846625 253224531969380222 329540413278727158 153757825659507202) (.w4 136589905200743610 209213747679799734 154745127103698814 144189003675544710)) (.seq (.w4 86347158649506942 154188898656660650 211640232582514730 204568216419244101) (.seq (.w4 377670083092229210 253260716064972870 153760144986407554 395127346947887030) (.w4 362340378408070030 154323210991512142 402302411953867138 144188990769663318)))) (.seq (.seq (.w4 154893844588469786 143347194421120138 80160979781757114 154181206613887018) (.w4 149221323491055278 140951208330210346 204285186728208006 397802857162845318)) (.seq (.w4 138955226241499506 384714426630999690 77619097891442966 82545047681833802) (.seq (.w4 199083779775860882 140955112573048358 211328641156976702 131100928292629114) (.w4 71576723121442678 380636196010659630 366838527759029634 73537783984621946))))) (.seq (.seq (.seq (.w4 204988857026553478 151086094300418346 154883699864835594 401037707357654154) (.w4 100277841002731314 85923348488071046 147426876327659478 397666231271231722)) (.seq (.w4 149256837572133234 131810809245011770 375710027434889530 82976425450868606) (.seq (.w4 69176046874069182 69739598136421018 70020321479961194 380625991458032878) (.w4 366838527759029634 73537783984621946 204988857026553478 144197254307452426)))) (.seq (.seq (.w4 401037707357655238 775848365496114 220185396127406026 250165534997152378) (.seq (.w4 86344693416664790 774272241084038 369789127238418610 249605570039841130) (.w4 12784165767811374 64673336509531929 641820633794202 144893975462219602))) (.seq (.w4 154745603711374722 357970355505835142 46518161803247978 213573873911269258) (.seq (.w4 112102118987079202 192886640167945546 70303325435136750 153758027535290158) (.w4 211464332064916666 388789422622969074 380776950757927350 383309852099553898)))))) (.seq (.seq (.seq (.seq (.w4 154749142831140866 198513674180701318 359797994219705870 107745136646359270) (.w4 208931035752108230 112672288708922359 154182529240992250 350616879921436334)) (.seq (.w4 11893857799307266 58196835074213275 230780530890580586 153902445765270629) (.seq (.w4 154043514022470222 359517030037002654 75369574448565286 380629036316040918) (.w4 50461358416273994 149256798663673146 136737604970417950 70020299994499942)))) (.seq (.seq (.w4 116463834423953342 380777079598288106 271138388571007902 359799763589600778) (.w4 145176889099751490 143485904604957178 346991771564709686 146301324380802566)) (.seq (.w4 154893844588464010 102709558196505738 80609855435910113 255796718198268493) (.seq (.w4 141938453686065566 341085010450518250 147425549232447190 102677423186586194) (.w4 392873133530091574 69737755603045894 116603154560126186 111404551936478150))))) (.seq (.seq (.seq (.w4 380629002019212534 114501751629225618 145175098004674906 151082056804143082) (.w4 70028035298493754 89863345538272494 202175464512362294 359798827424876594)) (.seq (.w4 154893844588464010 208930859705109642 304628301452578879 110267970435750418) (.seq (.w4 271696369211084894 37095299807774814 137997262834307354 275364511842505014) (.w4 271132843682109786 132227339328491826 114501751629221382 76353469827581870)))) (.seq (.seq (.w4 71567184065531694 50454752608454590 116462408700072082 112662612327077390) (.seq (.w4 151086124141848562 139553458357735402 111404551936478150 89863345538272502) (.w4 154325036340416798 204322024789059206 225954366124923853 3035238606774934))) (.seq (.w4 280001564567732370 399625131449188354 228354978006634466 336152927666509486) (.seq (.w4 140526745382225306 71576147597660306 144469160017463238 386820536643161326) (.w4 126314355033582150 143488249620925622 154751457941065598 4399)))))))
def a26 : List (Nat × Nat) := [(606,1027567309191873391548100083851),(1001,272254475204521799597163233563718158131244),(2826,37783101264017017004367901),(1073,631411384863271514983436222494),(358,7159953062696697320315070674345994),(1639,15347317268010457248588432287402719759839678292009),(572,631415616362043228400980729995),(1099,31707923365959677354613101522151343267498562632866982374374196167778934515695531241865247)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 55 then (if page < 27 then (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f410a11e683cc07978f2e1e503c8c78c8ed51a7a33505420a7714d829905318a30141c25c442a07f80fda1f2c3e187270d8018bc31705fb0a701474206040a08100fe01e503b106d007b00d2818b0270006800c0014 else (if page < 2 then 0x287650e8a1c9438286e50d8a1a9434286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb else 0x28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca23144528865108a209440287e50f8a1e943c)) else (if page < 4 then 0x298a5310a6194c229825300a5f94be297a52f0a5d94ba297252d8a5a14b3296252c0a5794ae295a52b0a5514a92950528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d else (if page < 5 then 0x2a10541ca8315052a08540ca81150029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a14f329e453c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6 else 0x2a965528aa495482a8e5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca851509))) else (if page < 9 then (if page < 7 then 0x2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15582aae5558aaa95542aa65548aa895502a9e5538aa6954c else (if page < 8 then 0x2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d else 0x2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd)) else (if page < 11 then (if page < 10 then 0x2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d else 0x2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d) else (if page < 12 then 0x2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e else 0x2e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b7cb6f16dd2db85b6cb6d16d72daa5b50b6996d22da25b40b6796ce)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x2ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b899712 else (if page < 15 then 0x2f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba99752 else 0x2fa45f44be817cf2f9c5f34be617cb2f945f24be417c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc99792)) else (if page < 18 then (if page < 17 then 0x30266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d3 else 0x30a66148c289850309e6138c26984c30966128c249848308e6118c22984430866108c209840307e60f8c1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6058c0a9814) else (if page < 19 then 0x31266248c489890311e6238c46988c31166228c449888310e6218c42988431066208c40988030fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a9854 else 0x31a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a9894))) else (if page < 23 then (if page < 21 then 0x3228644cc8919113220643cc87190d3218642cc8519093210641cc83190532066408c80990031fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d4 else (if page < 22 then 0x32aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c9199223242647cc8f191d3238646cc8d19193230645cc8b1915 else 0x332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab9956)) else (if page < 25 then (if page < 24 then 0x33aa6750ce999d233a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996 else 0x342a6850d099a1234226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da33b26760ceb99d6) else (if page < 26 then 0x34aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16 else 0x352c6a54d4a1a9335246a44d481a8f351c6a34d461a8b35146a24d441a87350c6a14d421a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a56))))) else (if page < 41 then (if page < 34 then (if page < 30 then (if page < 28 then 0x35ac6b54d6a1ad335a46b44d681acf359c6b34d661acb35946b24d641ac7358c6b14d621ac335846b04d601abf357c6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f353c6a74d4e1a9b35346a64d4c1a97 else (if page < 29 then 0x362e6c58d8a9b1436266c48d889b10361e6c38d869b0c36166c28d849b08360e6c18d829b0436066c08d809b0035fe6bf8d7e9afc35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb8d761aeb35d46ba4d741ae735cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb35b46b64d6c1ad7 else 0x36ae6d58daa9b5436a66d48da89b50369e6d38da69b4c36966d28da49b48368e6d18da29b4436866d08da09b40367e6cf8d9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c36366c68d8c9b18)) else (if page < 32 then (if page < 31 then 0x372e6e58dca9b9437266e48dc89b90371e6e38dc69b8c37166e28dc49b88370e6e18dc29b8437066e08dc09b8036fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b6036be6d78dae9b5c36b66d68dac9b58 else 0x37ae6f58dea9bd437a66f48de89bd0379e6f38de69bcc37966f28de49bc8378e6f18de29bc437866f08de09bc0377e6ef8dde9bbc37766ee8ddc9bb8376e6ed8dda9bb437666ec8dd89bb0375e6eb8dd69bac37566ea8dd49ba8374e6e98dd29ba437466e88dd09ba0373e6e78dce9b9c37366e68dcc9b98) else (if page < 33 then 0x382e7058e0a9c1438267048e089c10381e7038e069c0c38167028e049c08380e7018e029c0438067008e009c0037fe6ff8dfe9bfc37f66fe8dfc9bf837ee6fd8dfa9bf437e66fc8df89bf037de6fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df09be037be6f78dee9bdc37b66f68dec9bd8 else 0x38ae7158e2a9c5438a67148e289c50389e7138e269c4c38967128e249c48388e7118e229c4438867108e209c40387e70f8e1e9c3c387670e8e1c9c38386e70d8e1a9c34386670c8e189c30385e70b8e169c2c385670a8e149c28384e7098e129c2438467088e109c20383e7078e0e9c1c38367068e0c9c18))) else (if page < 37 then (if page < 35 then 0x392e7258e4a9c9439267248e489c90391e7238e469c8c39167228e449c88390e7218e429c8439067208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038de71b8e369c6c38d671a8e349c6838ce7198e329c6438c67188e309c6038be7178e2e9c5c38b67168e2c9c58 else (if page < 36 then 0x39ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc439867308e609cc0397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4396672c8e589cb0395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98 else 0x3a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd8)) else (if page < 39 then (if page < 38 then 0x3ab47564eac1d573aac7550ea99d523aa27540ea79d4e3a9a7530ea59d4a3a927520ea39d463a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a3a7274e0e9b9d363a6a74cce991d313a6074bce971d2d3a5874ace951d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d18 else 0x3b367668ecc9d983b2e7658eca9d943b267648ec89d903b1e7638ec69d8c3b167628ec49d883b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5b) else (if page < 40 then 0x3bb67768eec9dd83bae7758eea9dd43ba67748ee89dd03b9e7738ee69dcc3b967728ee49dc83b8e7718ee29dc43b867708ee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89db03b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3e7678ece9d9c else 0x3c367868f0c9e183c2e7858f0a9e143c267848f089e103c1e7838f069e0c3c167828f049e083c0e7818f029e043c067808f009e003bfe77f8efe9dfc3bf677e8efc9df83bee77d8efa9df43be677c8ef89df03bde77b8ef69dec3bd677a8ef49de83bce7798ef29de43bc67788ef09de03bbe7778eee9ddc)))) else (if page < 48 then (if page < 44 then (if page < 42 then 0x3cb8796cf2d1e593cb0795cf2b1e553ca8794cf291e513ca0793cf271e4d3c98792cf251e493c90791cf231e453c88790cf211e413c8078fcf1f1e3d3c7878ecf1d1e393c7078dcf1b1e353c6878ccf191e313c6078bcf171e2d3c5878acf151e293c50789cf131e253c48788cf111e213c40787cf0f1e1c else (if page < 43 then 0x3d3a7a70f4d9e9a3d327a60f4b9e963d2a7a50f499e923d227a40f479e8e3d1a7a30f459e8a3d127a20f439e863d0a7a10f419e823d027a00f3f9e7e3cfa79f0f3d9e7a3cf279e0f3b9e763cea79d0f399e723ce279c0f371e6d3cd879acf351e693cd0799cf331e653cc8798cf311e613cc0797cf2f1e5d else 0x3dba7b70f6d9eda3db27b60f6b9ed63daa7b50f699ed23da27b40f679ece3d9a7b30f659eca3d927b20f639ec63d8a7b10f619ec23d827b00f5f9ebe3d7a7af0f5d9eba3d727ae0f5b9eb63d6a7ad0f599eb23d627ac0f579eae3d5a7ab0f559eaa3d527aa0f539ea63d4a7a90f519ea23d427a80f4f9e9e)) else (if page < 46 then (if page < 45 then 0x3e3a7c70f8d9f1a3e327c60f8b9f163e2a7c50f899f123e227c40f879f0e3e1a7c30f859f0a3e127c20f839f063e0a7c10f819f023e027c00f7f9efe3dfa7bf0f7d9efa3df27be0f7b9ef63dea7bd0f799ef23de27bc0f779eee3dda7bb0f759eea3dd27ba0f739ee63dca7b90f719ee23dc27b80f6f9ede else 0x3eba7d70fad9f5a3eb27d60fab9f563eaa7d50fa99f523ea27d40fa79f4e3e9a7d30fa59f4a3e927d20fa39f463e8a7d10fa19f423e827d00f9f9f3e3e7a7cf0f9d9f3a3e727ce0f9b9f363e6a7cd0f999f323e627cc0f979f2e3e5a7cb0f959f2a3e527ca0f939f263e4a7c90f919f223e427c80f8f9f1e) else (if page < 47 then 0x3f3a7e70fcd9f9a3f327e60fcb9f963f2a7e50fc99f923f227e40fc79f8e3f1a7e30fc59f8a3f127e20fc39f863f0a7e10fc19f823f027e00fbf9f7e3efa7df0fbd9f7a3ef27de0fbb9f763eea7dd0fb99f723ee27dc0fb79f6e3eda7db0fb59f6a3ed27da0fb39f663eca7d90fb19f623ec27d80faf9f5e else 0x3fba7f70fed9fda3fb27f60feb9fd63faa7f50fe99fd23fa27f40fe79fce3f9a7f30fe59fca3f927f20fe39fc63f8a7f10fe19fc23f827f00fdf9fbe3f7a7ef0fdd9fba3f727ee0fdb9fb63f6a7ed0fd99fb23f627ec0fd79fae3f5a7eb0fd59faa3f527ea0fd39fa63f4a7e90fd19fa23f427e80fcf9f9e))) else (if page < 51 then (if page < 49 then 0x403c807500e201b4034806500c2017402c805500a201340248045008200f401c8035006200b401480250042007400c80150022003400480050001fff3ffc7ff4ffe1ffb3ff47fe4ffc1ff73fec7fd4ffa1ff33fe47fc4ff81fef3fdc7fb4ff61feb3fd47fa4ff41fe73fcc7f94ff21fe33fc47f84ff01fde else (if page < 50 then 0x40bc817502e205b40b4816502c205740ac815502a205340a48145028204f409c8135026204b409481250242047408c8115022204340848105020203f407c80f501e203b407480e501c2037406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c8095012202340448085010201f else 0x413c827504e209b4134826504c2097412c825504a209341248245048208f411c8235046208b411482250442087410c8215042208341048205040207f40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f40dc81b5036206b40d481a5034206740cc8195032206340c48185030205f)) else (if page < 53 then (if page < 52 then 0x41bc837506e20db41b4836506c20d741ac835506a20d341a4834506820cf419c833506620cb4194832506420c7418c831506220c34184830506020bf417c82f505e20bb417482e505c20b7416c82d505a20b3416482c505820af415c82b505620ab415482a505420a7414c829505220a341448285050209f else 0x423c847508e211b4234846508c2117422c845508a211342248445088210f421c8435086210b421484250842107420c841508221034204840508020ff41fc83f507e20fb41f483e507c20f741ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e741cc839507220e341c4838507020df) else (if page < 54 then 0x42be85790aea15c42b685690ac215742ac85550aa215342a485450a8214f429c85350a6214b429485250a42147428c85150a22143428485050a0213f427c84f509e213b427484e509c2137426c84d509a2133426484c5098212f425c84b5096212b425484a50942127424c8495092212342448485090211f else 0x434286810cfa19e433a86710cda19a433286610cba196432a86510c9a192432286410c7a18e431a86310c5a18a4310861d0c321854308860d0c12181430085fd0bf217d42f885ed0bd217942f085dd0bb217542e885cd0b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b12161)))))) else (if page < 83 then (if page < 69 then (if page < 62 then (if page < 58 then (if page < 56 then 0x43c487850f021df43bc87750ee21db43b487610eba1d643aa87510e9a1d243a287410e7a1ce439a87310e5a1ca439287210e3a1c6438a87110e1a1c2438287010dfa1be437a86f10dda1ba437286e10dba1b6436a86d10d9a1b2436286c10d7a1ae435a86b10d5a1aa435286a10d3a1a6434a86910d1a1a2 else (if page < 57 then 0x44468889110a220443e887910ea21c4436886910ca218442e885910aa21444268849108a210441e8839106a20c44168829104a208440e8819102a2044406880510021ff43fc87f50fe21fb43f487e50fc21f743ec87d50fa21f343e487c50f821ef43dc87b50f621eb43d487a50f421e743cc87950f221e3 else 0x44c68989130a26044be897912ea25c44b6896912ca25844ae895912aa25444a68949128a250449e8939126a24c44968929124a248448e8919122a24444868909120a240447e88f911ea23c447688e911ca238446e88d911aa234446688c9118a230445e88b9116a22c445688a9114a228444e8899112a224)) else (if page < 60 then (if page < 59 then 0x45468a89150a2a0453e8a7914ea29c45368a6914ca298452e8a5914aa29445268a49148a290451e8a39146a28c45168a29144a288450e8a19142a28445068a09140a28044fe89f913ea27c44f689e913ca27844ee89d913aa27444e689c9138a27044de89b9136a26c44d689a9134a26844ce8999132a264 else 0x45ca8b91171a2e245c28b8116fa2de45ba8b7116da2da45b28b6116ba2d645aa8b51169a2d245a28b41167a2ce459a8b31165a2ca45928b21163a2c645888b0d16122c145808afd15f22bd45788aed15ca2b8456e8ad915aa2b445668ac9158a2b0455e8ab9156a2ac45568aa9154a2a8454e8a99152a2a4) else (if page < 61 then 0x464a8c91191a32246428c8118fa31e463a8c7118da31a46328c6118ba316462a8c51189a31246228c41187a30e461a8c31185a30a46128c21183a306460a8c11181a30246028c0117fa2fe45fa8bf117da2fa45f28be117ba2f645ea8bd1179a2f245e28bc1177a2ee45da8bb1175a2ea45d28ba1173a2e6 else 0x46ca8d911b1a36246c28d811afa35e46ba8d711ada35a46b28d611aba35646aa8d511a9a35246a28d411a7a34e469a8d311a5a34a46928d211a3a346468a8d111a1a34246828d0119fa33e467a8cf119da33a46728ce119ba336466a8cd1199a33246628cc1197a32e465a8cb1195a32a46528ca1193a326))) else (if page < 65 then (if page < 63 then 0x474a8e911d1a3a247428e811cfa39e473a8e711cda39a47328e611cba396472a8e511c9a39247228e411c7a38e471a8e311c5a38a47128e211c3a386470a8e111c1a38247028e011bfa37e46fa8df11bda37a46f28de11bba37646ea8dd11b9a37246e28dc11b7a36e46da8db11b5a36a46d28da11b3a366 else (if page < 64 then 0x47ca8f911f1a3e247c28f811efa3de47ba8f711eda3da47b28f611eba3d647aa8f511e9a3d247a28f411e7a3ce479a8f311e5a3ca47928f211e3a3c6478a8f111e1a3c247828f011dfa3be477a8ef11dda3ba47728ee11dba3b6476a8ed11d9a3b247628ec11d7a3ae475a8eb11d5a3aa47528ea11d3a3a6 else 0x484a9091211a4224842908120fa41e483a907120da41a4832906120ba416482a9051209a41248229041207a40e481a9031205a40a48129021203a406480a9011201a402480290011ffa3fe47fa8ff11fda3fa47f28fe11fba3f647ea8fd11f9a3f247e28fc11f7a3ee47da8fb11f5a3ea47d28fa11f3a3e6)) else (if page < 67 then (if page < 66 then 0x48cc9195232246348c49185230245f48bc917522e245b48b4916522c245748ac915522a245348a49145228244f489c9135226244b489491252242447488c911522224434882910121fa43e487a90f121da43a487290e121ba436486a90d1219a432486290c1217a42e485a90b1215a42a485290a1213a426 else 0x4950929d25324a54948928d25124a14940927d24f249d4938926924ca497492c925524a249349249245248248f491c9235246248b491492252442487490c9215242248349049205240247f48fc91f523e247b48f491e523c247748ec91d523a247348e491c5238246f48dc91b5236246b48d491a52342467) else (if page < 68 then 0x49d293a1273a4e649ca9391271a4e249c2938126fa4de49ba937126da4da49b2936126ba4d649a8934d26924d149a0933d26724cd4998932d26524c94990931d26324c54988930d26124c1498092fd25f24bd497892ed25d24b9497092dd25b24b5496892cd25924b1496092bd25724ad495892ad25524a9 else 0x4a5494a529425274a4c949529225234a449485290251f4a3c947528e251b4a34946528c25174a2c945528a25134a249445288250f4a1c9431285a50a4a129421283a5064a0a9411281a5024a02940127fa4fe49fa93f127da4fa49f293e127ba4f649ea93d1279a4f249e293c1277a4ee49da93b1275a4ea)))) else (if page < 76 then (if page < 72 then (if page < 70 then 0x4ad495a52b425674acc95952b225634ac495852b0255f4abc95752ae255b4ab495652ac25574aac95552aa25534aa495452a8254f4a9c95352a6254b4a9495252a425474a8c95152a225434a8495052a0253f4a7c94f529e253b4a7494e529c25374a6c94d529a25334a6494c5298252f4a5c94b5296252b else (if page < 71 then 0x4b5896ad2d525a94b50969d2d325a54b48968d2d1259f4b3c96752ce259b4b3496652cc25974b2c96552ca25934b2496452c8258f4b1c96352c6258b4b1496252c425874b0c96152c225834b0496052c0257f4afc95f52be257b4af495e52bc25774aec95d52ba25734ae495c52b8256f4adc95b52b6256b else 0x4bdc97b52f625eb4bd497a52f425e74bcc97952f225e34bc497852f025df4bbc97752ee25db4bb497652ec25d74bac97552e9a5d24ba297412e7a5ce4b9a97312e5a5ca4b9297212e3a5c64b8a97112e1a5c24b8297012dfa5be4b7a96f12dda5ba4b7296e12dba5b64b6a96d12d925b14b6096bd2d725ad)) else (if page < 74 then (if page < 73 then 0x4c5e98b9316a62c4c5698a9314a6284c4e9899312a6244c469889310a6204c3e987930ea61c4c36986930ca6184c2e985930aa6144c269849308a6104c1c9835306260b4c14982530426074c0c981530226034c04980530025ff4bfc97f52fe25fb4bf497e52fc25f74bec97d52fa25f34be497c52f825ef else 0x4cde99b9336a66c4cd699a9334a6684cce9999332a6644cc69989330a6604cbe997932ea65c4cb6996932ca6584cae995932aa6544ca69949328a6504c9e9939326a64c4c969929324a6484c8e9919322a6444c869909320a6404c7e98f931ea63c4c7698e931ca6384c6e98d931aa6344c6698c9318a630) else (if page < 75 then 0x4d609abd35726ad4d589aad35526a94d509a9d35326a54d489a8d350a6a04d3e9a7934ea69c4d369a6934ca6984d2e9a5934aa6944d269a49348a6904d1e9a39346a68c4d169a29344a6884d0e9a19342a6844d069a09340a6804cfe99f933ea67c4cf699e933ca6784cee99d933aa6744ce699c9338a670 else 0x4de29bc1377a6ee4dda9bb1375a6ea4dd29ba1373a6e64dca9b9137126e14dc09b7d36f26dd4db89b6d36d26d94db09b5d36b26d54da89b4d36926d14da09b3d36726cd4d989b2d36526c94d909b1d36326c54d889b0d36126c14d809afd35f26bd4d789aed35d26b94d709add35b26b54d689acd35926b1))) else (if page < 79 then (if page < 77 then 0x4e629cc1397a72e4e5a9cb1395a72a4e529ca1393a7264e4a9c91391a7224e429c8138fa71e4e3a9c7138da71a4e329c6138ba7164e2a9c51389a7124e229c41387a70e4e1a9c31385a70a4e129c21383a7064e0a9c11381a7024e029c0137fa6fe4dfa9bf137da6fa4df29be137ba6f64dea9bd1379a6f2 else (if page < 78 then 0x4ee89dcd3b927714ee09dbd3b7276d4ed89dad3b527694ed09d9d3b327654ec89d8d3b127614ec09d7d3af275d4eb89d6d3ad27594eb09d5d3ab27554ea89d4d3a927514ea09d3d3a7274d4e989d253a427474e8c9d153a227434e829d0139fa73e4e7a9cf139da73a4e729ce139ba7364e6a9cd1399a732 else 0x4f6c9ed53da27b34f649ec53d827af4f5c9eb53d627ab4f549ea53d427a74f4c9e953d227a34f449e853d0279f4f3c9e753ce279b4f349e653cc27974f2c9e553ca27934f249e453c8278f4f1c9e353c6278b4f149e253c427874f0c9e153c227834f049e053c0277f4efc9df13bda7794ef09ddd3bb2775)) else (if page < 81 then (if page < 80 then 0x4ff29fe13fba7f64fea9fd13f9a7f24fe09fbd3f727ed4fd89fad3f527e94fce9f993f2a7e44fc69f893f0a7e04fbe9f793eea7dc4fb69f693eca7d84fae9f593eaa7d44fa69f493e8a7d04f9e9f393e6a7cc4f969f293e4a7c84f8e9f193e227c34f849f053e027bf4f7c9ef53de27bb4f749ee53dc27b7 else 0x5072a0e141ba836506aa0d1419a8325062a0c1417a82e505aa0b1415a82a5052a0a1413a826504aa091411a8225042a08140fa81e503aa07140da81a5032a06140ba816502aa051409a8125022a041407a80e501aa031405a80a5012a021403a806500aa011401a8025002a0013ffa7fe4ffa9ff13fda7fa) else (if page < 82 then 0x50f2a1e143ba87650eaa1d1439a87250e2a1c1437a86e50daa1b1435a86a50d2a1a1433a86650caa191431a86250c2a18142fa85e50baa17142da85a50b2a16142ba85650aaa151429a85250a2a141427a84e509aa131425a84a5092a121423a846508aa111421a8425082a10141fa83e507aa0f141da83a else 0x5174a2e545c28b7516ca2d545a28b35164a2c545828af515ca2b545628ab5154a2a545428a7514ca29545228a35144a285450289f513ca27544e289b5134a26544c2897512ca25544a28935124a245448288f511ca235445a88a5112a221443a886510aa211441a8825102a20143fa87e50faa1f143da87a))))) else (if page < 97 then (if page < 90 then (if page < 86 then (if page < 84 then 0x51f8a3ed47d28f951f0a3dd47b28f551e8a3cd47928f151e0a3bd47728ed51d8a3ad47528e951cea39547228e351c4a38547028df51bca37546e28db51b4a36546c28d751aca35546a28d351a4a34546828cf519ca33546628cb5194a32546428c7518ca31546228c35184a30546028bf517ca2f545e28bb else (if page < 85 then 0x5284a5054a0293f527ca4f549e293b5274a4e549c2937526ca4d549a29335264a4c5498292f525ca4b5496292b5254a4a5493a9255248a48d49129215240a47d48f291d5238a46d48d29195230a45d48b29155228a44d48929115220a43d487290c5216a4294842907520ca415481a9025200a3fd47f28fd else 0x5304a6054c0297f52fca5f54be297b52f4a5e54bc297752eca5d54ba297352e4a5c54b8296f52dca5b54b6296b52d4a5a54b4296752cca5954b2296352c4a5854b0295f52bca5754ae295b52b4a5654ac295752aca5554aa295352a4a5454a8294f529ca5354a6294b5294a5254a42947528ca5154a22943)) else (if page < 88 then (if page < 87 then 0x5386a7094e0a9c0537ea6f94dea9bc5376a6e94dca9b8536ea6d94daa9b45366a6c94d8a9b0535ea6b94d6a9ac5356a6a94d4a9a8534ea6994d2a9a45346a6894d0a99f533ca6754ce299b5334a6654cc2997532ca6554ca29935324a6454c8298f531ca6354c6298b5314a6254c42987530ca6154c22983 else 0x5406a809500aa0053fea7f94fea9fc53f6a7e94fca9f853eea7d94faa9f453e6a7c94f8a9f053dea7b94f6a9ec53d6a7a94f4a9e853cea7994f2a9e453c6a7894f0a9e053bea7794eea9dc53b6a7694eca9d853aea7594eaa9d453a6a7494e8a9d0539ea7394e6a9cc5396a7294e4a9c8538ea7194e2a9c4) else (if page < 89 then 0x5488a90d5212a415480a8fd51f2a3d5478a8ed51d2a395470a8dd51b2a355468a8cd5192a30545ea8b9516aa2c5456a8a9514aa28544ea899512aa245446a889510aa20543ea87950eaa1c5436a86950caa18542ea85950aaa145426a849508aa10541ea839506aa0c5416a829504aa08540ea819502aa04 else 0x550eaa19542aa845506aa09540aa8054fea9f953eaa7c54f4a9e553c2a7754eca9d553a2a7354e4a9c55382a6f54dca9b1535aa6a54d2a9a1533aa6654caa991531aa6254c2a98152faa5e54baa97152daa5954b0a95d52b2a5554a8a94d5292a5154a0a93d5272a4d5498a92d5252a495490a91d5232a45))) else (if page < 93 then (if page < 91 then 0x5592ab21563aac6558aab11561aac25582ab0155faabe557aaaf155daaba5572aae155baab6556aaad1559aab25562aac1557aaae555aaab1555aaaa5552aaa1553aaa6554aaa91551aaa25542aa8154faa9e553aaa6d54d2a98552eaa5954aaa945526aa49548aa90551eaa39546aa8c5516aa29544aa88 else (if page < 92 then 0x5614ac255842b07560cac155822b035604ac055802aff55fcabf557e2afb55f4abe557c2af755ecabd557a2af355e4abc55782aef55dcabb55762aeb55d4aba55742ae755ccab955722ae355c2ab8156faade55baab7156daada55b2ab6156baad655aaab51569aad255a2ab41567aace559aab31565aaca else 0x5696ad295a4ab48568ead195a2ab445686ad095a0ab40567eacf959eab3c5676ace959cab38566eacd959aab345666acc9598ab30565eacb9596ab2c5656aca9594ab28564eac99592ab245646ac89590ab20563eac7958eab1c5636ac6958cab18562eac5958aab145624ac455882b0f561cac355862b0b)) else (if page < 95 then (if page < 94 then 0x5716ae295c4ab88570eae195c2ab845706ae095c0ab8056feadf95beab7c56f6ade95bcab7856eeadd95baab7456e6adc95b8ab7056deadb95b6ab6c56d6ada95b4ab6856cead995b2ab6456c6ad895b0ab6056bead795aeab5c56b6ad695acab5856aead595aaab5456a6ad495a8ab50569ead395a6ab4c else 0x579eaf395e6abcc5796af295e4abc8578eaf195e2abc45786af095e0abc0577eaef95deabbc5776aee95dcabb8576eaed95daabb45766aec95d8abaf5758aead5d52ba95750ae9d5d32ba45746ae895d0aba0573eae795ceab9c5736ae695ccab98572eae595caab945726ae495c8ab90571eae395c6ab8c) else (if page < 96 then 0x5822b041607ac0e581ab0316052c095810b01d6032c055808b00d6012c015800affd5ff2bfd57f8afed5fd2bf957f0afdd5fb2bf557e8afcd5f92bf157e0afbd5f72bed57d8afad5f52be957d0af9d5f32be557c8af8d5f12be157c0af7d5ef2bdd57b8af6d5ed2bd957b0af5d5eb2bd557a8af495e8abd0 else 0x58a2b141627ac4e589ab131625ac4a5892b121623ac46588ab111621ac425882b10161fac3e587ab0f161dac3a5872b0e161bac36586ab0d1619ac325862b0c1617ac2e585ab0b1615ac2a5852b0a1613ac26584ab091611ac225842b08160fac1e583ab07160dac1a5832b06160bac16582ab051609ac12)))) else (if page < 104 then (if page < 100 then (if page < 98 then 0x5922b241647ac8e591ab231645ac8a5912b221643ac86590ab211641ac825902b20163fac7e58fab1f163dac7a58f2b1e163bac7658eab1d1639ac7258e2b1c1637ac6e58dab1b1635ac6a58d2b1a1633ac6658cab191631ac6258c2b18162fac5e58bab17162dac5a58b2b16162bac5658aab151629ac52 else (if page < 99 then 0x59acb35566a2cd359a4b3456682ccd5998b32d6652cc95990b31d6632cc55986b309660acc0597eb2f965eacbc5976b2e965cacb8596eb2d965aacb45966b2c9658acb0595eb2b9656acac5956b2a9654aca8594eb299652aca45946b28164fac9e593ab27164dac9a5932b26164bac96592ab251649ac92 else 0x5a2eb45968aad145a26b449688ad105a1eb439686ad0c5a16b429684ad085a0eb419682ad045a06b409680ad0059feb3f967eacfb59f4b3e567c2cf759ecb3d567a2cf359e4b3c56782cef59dcb3b56762ceb59d4b3a56742ce759ccb3956722ce359c4b3856702cdf59bcb37566e2cdb59b4b36566c2cd7)) else (if page < 102 then (if page < 101 then 0x5ab4b5656ac2d575aacb5556aa2d525aa2b5416a7ad4e5a9ab5316a5ad4a5a92b5216a3ad465a8ab5116a1ad425a82b50169fad3e5a7ab4f169d2d395a70b4dd69b2d355a68b4cd6992d315a60b4bd6972d2d5a58b4ad6952d295a50b49d6932d245a46b489690ad205a3eb47968ead1c5a36b46968cad18 else 0x5b34b6656cc2d975b2cb6556ca2d935b24b6456c82d8f5b1cb6356c62d8b5b14b6256c42d875b0cb6156c22d835b04b6056c02d7f5afcb5f56be2d7b5af4b5e56bc2d775aecb5d56ba2d735ae4b5c56b82d6f5adcb5b56b62d6b5ad4b5a56b42d675accb5956b22d635ac4b5856b02d5f5abcb5756ae2d5b) else (if page < 103 then 0x5bb4b7656ec2dd75bacb7556ea2dd35ba4b7456e82dcf5b9cb7356e62dcb5b94b7256e42dc75b8cb7156e22dc35b84b7056e02dbf5b7cb6f56de2dbb5b74b6e56dc2db75b6cb6d56da2db35b64b6c56d82daf5b5cb6b56d62dab5b54b6a56d42da75b4cb6956d22da35b44b6856d02d9f5b3cb6756ce2d9b else 0x5c44b8857102e1f5c3cb87570e2e1a5c32b85d70b2e155c28b84d7092e115c20b83d7072e0d5c18b82d7052e095c10b81d7032e055c08b80d7012e015c00b7f96feadfc5bf6b7e96fcadf85beeb7d56fa2df35be2b7c16f7adee5bdab7b16f52de95bd0b79d6f32de45bc6b7896f0ade05bbeb7796ee2ddb))) else (if page < 107 then (if page < 105 then 0x5cc6b989730ae605cbeb97972eae5c5cb6b96972cae585caeb95972aae545ca6b949728ae505c9cb9357262e4b5c94b9257242e475c8cb9157222e435c84b9057202e3f5c7cb8f571e2e3b5c74b8e571c2e375c6cb8d571a2e335c64b8c57182e2f5c5cb8b57162e2b5c54b8a57142e275c4cb8957122e23 else (if page < 106 then 0x5d46ba89750aea05d3eba7974eae9c5d36ba6974cae985d2eba5974aae945d26ba49748ae905d1eba39746ae8c5d16ba29744ae885d0eba19742ae845d06ba09740ae805cfeb9f973eae7c5cf6b9e973cae785ceeb9d973aae745ce6b9c9738ae705cdeb9b9736ae6c5cd6b9a9734ae685cceb999732ae64 else 0x5dc8bb8d7712ee15dc0bb7d76f2edd5db8bb6d76d2ed95db0bb5d76b2ed55da8bb4d7692ed05d9ebb39766aecc5d96bb29764aec85d8ebb19762aec45d86bb09760aec05d7ebaf975eaebc5d76bae975caeb85d6ebad975aaeb45d66bac9758aeb05d5ebab9756aeac5d56baa9754aea85d4eba99752aea4)) else (if page < 109 then (if page < 108 then 0x5e88bd0d7a12f415e80bcfd79f2f3d5e78bced79baf365e6abccd7992f315e60bcb97962f2b5e52bca1793af265e4abc91791af1d5e38bc6d78d2f195e30bc5d78b2f145e24bc45784af065e0abc117802eff5df8bbe977caef85deabbd1779aef25de2bbc1777aeee5dd8bbad7752ee95dd0bb9d7732ee5 else 0x6138c24d9483423689adc85d1c326f6b86c721c0dba756fbcedd1b9339cd5f16be297c12f815f00bdfd7bf2f7d5ef6bde97baaf745ee6bdc97b8af705edebdb97b6af6c5ed6bda97b4af685ecebd997b22f625ec0bd7d7aeaf5c5eb4bd657aa2f535ea2bd417a7af4e5e9abd317a5af4a5e92bd217a3af45) else (if page < 110 then 0x7204d7c184b38de6d78cef5baf306b7146d8198fc308a7280c601bc6b2a06a9ac00d976b3cf6338c6d996db05b62c0c029807334f705ecc35c23320d600ee461ce1b68371dedad19a1b9fa645eddb1b66b70b64ceca11c0630556136d905c4839056484bff593232b76254dd8dce332cd640ed62dc46b91d else 0x34426466d9798aeb4287602cf8192ab319754acb698deb146679ae9a1b6c3a3663a4c0e9d49b77b6778dab5945b1956462e211915b29775c2cfb1c65b6b27474c50db78b38d6534c9a9d93322761f8eb8db2bb7f066bccefd9b731d36ef2c421a35397b6c32cc45ce131b8)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<12279 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-12279)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg101 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg102 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg103 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg104 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg105 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg106 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg107 : ∀ i : Fin 64, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg108 : ∀ i : Fin 64, wantedMask (6912+i.val)=outRhs (6912+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg109 : ∀ i : Fin 64, wantedMask (6976+i.val)=outRhs (6976+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg110 : ∀ i : Fin 57, wantedMask (7040+i.val)=outRhs (7040+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<7097) : wantedMask i=outRhs i := by
  by_cases he0_55 : i<3520
  · by_cases he0_27 : i<1728
    · by_cases he0_13 : i<832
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
      · by_cases he13_20 : i<1280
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
          · by_cases he16_18 : i<1152
            · by_cases he16_17 : i<1088
              · have h := outPg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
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
        · by_cases he20_23 : i<1472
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
              · have h := outPg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
    · by_cases he27_41 : i<2624
      · by_cases he27_34 : i<2176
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
              · have h := outPg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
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
          · by_cases he37_39 : i<2496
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
              · have h := outPg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
      · by_cases he41_48 : i<3072
        · by_cases he41_44 : i<2816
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
          · by_cases he44_46 : i<2944
            · by_cases he44_45 : i<2880
              · have h := outPg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · have h := outPg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
            · by_cases he46_47 : i<3008
              · have h := outPg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := outPg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
        · by_cases he48_51 : i<3264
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
              · have h := outPg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
  · by_cases he55_83 : i<5312
    · by_cases he55_69 : i<4416
      · by_cases he55_62 : i<3968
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
          · by_cases he58_60 : i<3840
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
              · have h := outPg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
        · by_cases he62_65 : i<4160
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
              · have h := outPg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
      · by_cases he69_76 : i<4864
        · by_cases he69_72 : i<4608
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
              · have h := outPg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
        · by_cases he76_79 : i<5056
          · by_cases he76_77 : i<4928
            · have h := outPg76 ⟨i-4864,by omega⟩
              rw [show 4864+(i-4864)=i by omega] at h
              exact h
            · by_cases he77_78 : i<4992
              · have h := outPg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := outPg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
          · by_cases he79_81 : i<5184
            · by_cases he79_80 : i<5120
              · have h := outPg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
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
    · by_cases he83_97 : i<6208
      · by_cases he83_90 : i<5760
        · by_cases he83_86 : i<5504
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
          · by_cases he86_88 : i<5632
            · by_cases he86_87 : i<5568
              · have h := outPg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := outPg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
            · by_cases he88_89 : i<5696
              · have h := outPg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · have h := outPg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
        · by_cases he90_93 : i<5952
          · by_cases he90_91 : i<5824
            · have h := outPg90 ⟨i-5760,by omega⟩
              rw [show 5760+(i-5760)=i by omega] at h
              exact h
            · by_cases he91_92 : i<5888
              · have h := outPg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := outPg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
          · by_cases he93_95 : i<6080
            · by_cases he93_94 : i<6016
              · have h := outPg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := outPg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
            · by_cases he95_96 : i<6144
              · have h := outPg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := outPg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
      · by_cases he97_104 : i<6656
        · by_cases he97_100 : i<6400
          · by_cases he97_98 : i<6272
            · have h := outPg97 ⟨i-6208,by omega⟩
              rw [show 6208+(i-6208)=i by omega] at h
              exact h
            · by_cases he98_99 : i<6336
              · have h := outPg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := outPg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
          · by_cases he100_102 : i<6528
            · by_cases he100_101 : i<6464
              · have h := outPg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := outPg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
            · by_cases he102_103 : i<6592
              · have h := outPg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := outPg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
        · by_cases he104_107 : i<6848
          · by_cases he104_105 : i<6720
            · have h := outPg104 ⟨i-6656,by omega⟩
              rw [show 6656+(i-6656)=i by omega] at h
              exact h
            · by_cases he105_106 : i<6784
              · have h := outPg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · have h := outPg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
          · by_cases he107_109 : i<6976
            · by_cases he107_108 : i<6912
              · have h := outPg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · have h := outPg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
            · by_cases he109_110 : i<7040
              · have h := outPg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · have h := outPg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2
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
