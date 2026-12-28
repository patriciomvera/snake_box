import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 53).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3540d403480cf03380c803180c503100b202c00af02b80ad02ac0a702940a302840a0027c09a0254094024c09202440900228089021c08601fc07901d006f01b806d01b0064018005d01680570158055015004f013404c0120045010c03f00f803d00f003b006c01a00640180058014 else 0x650192063818d063018b0610183060818105b816c05ac16a0590161057c157054014f053414b050c14004f813a04e013504c012e04b412c04a8127049812504901220484120047c11c0454110043010b04281090420106040c10104000fd03f00e803740dc036c0da03640d8035c0d6) else (if page < 3 then 0xa542940a4c271099c2660994260097c259095c252094023708a4225086c2170858211083820d082c20908081ff07f01fb07e41f607d41f307c81f007b81ed07b01eb07a81e807941e4078c1e207841e0077c1d507281c907201c707181c207041bf06f81bc06e81af0668199065c196 else 0xfc03eb0f943de0f543cb0f203c70f083c00efc3b80ec83b10eb83ad0eb03ab0ea83a90e283890e203870e183400cdc2e10b7c2dd0b702d90b5c2d60b542d40b4c2d20b442d00b3c2ce0b002bf0af82bb0ae82b70ad82b50acc2ac0aac2aa0aa42a80a9c2a10a8029f0a7429b0a60297)) else (if page < 6 then (if page < 5 then 0x13584cb13144c112f84bd12f04bb12e84b512d04b212c04ab125048e122048311f447c11ec47a11e447811d447311c8461117c45b114c452113c44c11284481114444110c442110043d10e443610d043210bc42c10ac40c102c40a10244080ff03fb0fe83f90fe03f70fd83f50fd03f1 else 0x1658595165059316445901634585160458015fc57715b456c15ac552154054f153454b1528546150053f14f853d14f053b14e853914e053714b852c14a8528148051d146c5171454512143450c142c50a1424508141850514084ff13f04f013b04eb13a84e913a04e713904e313844d7) else (if page < 7 then 0x1954654194c652194464e193464c192c64a1924648190463d18ec63318c863118c062f18b862b18a8629189c6261894620187860d18005fa17e45f417cc5f217c45ef17b85ed17b05eb17a85de17745d117345ca17205c216ec5b616d45b416cc5b216c45ae16b45ab16a85a916a05a6 else 0x1c887211c8071f1c7871c1c6c7191c607161c547141c4c7121c4470b1c287091c206f01bbc6ee1bb46e61b906d51b386cc1b2c6c51b0c6c11aec6b91ad06b31ac46a81a9c6a41a7c6961a546941a4c6891a146841a0c67c19d066f19b866b199c6641988661197865c196c6591960656))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1f5c7d61f507d11f407cf1f387cc1f2c7ca1f247c71f187c51f107c31f007bc1eec7ad1e9879e1e5c7961e547941e4c7911e4078f1e3878d1e2c78a1e207871e0c7821e007791ddc7761dd07691da07631d847601d7c75c1d687571d507501d3c74c1cd072a1ca47281c9c7261c94724 else 0x223c88922208852210883220888121d087321c887121bc8502128848211c846211483620d483420ac82a20a4828209c8262094824208c8222084820207c81d206c818203480c201c8031ff47fc1fec7fa1fe47f81fdc7f61fd47f31fc87f11fc07ef1fb47ec1fac7ea1f707db1f687d8) else (if page < 11 then 0x267899d267099b2668998265c995264c97c25cc97225c497025bc96d25b096b25a895d257095a256495725549522544950253c94e253493d24e092f24b892d24b092b24a891d23e88f823d88f123c08ef23b88e4238c8de236c8d623548ce232c8bd22f08bb22e48ab22a48a82264892 else 0x2944a4f2924a4128eca3828d0a3328c8a3128c0a2f28b8a2c28aca2a28a4a28289ca252890a11283ca0e2834a0c2828a092820a072818a0328089ef27b49ec27989e427889e1277c9dd27709db275c9d627509d227409ce27089c126f89bc26d89b526c89b026ac9aa26a49a5268099f)) else (if page < 14 then (if page < 13 then 0x2b74adb2b54ace2b20ac72b14ac02afcab72ad4ab32abcaab2a94aa32a84a9f2a74a9b2a64a952a4ca912a3ca8e2a34a8c2a2ca8a2a24a872a18a852a10a8029fca7e29f4a7629d4a7329c8a7129c0a6f29b8a6c29aca6a29a4a68299ca662990a632988a612980a5f2978a5c296ca5a else 0x2f4cbd12f3cbcb2f1cbc12efcbbc2e8cba12e7cb9b2e5cb8f2e34b8b2e24b872e14b812dfcb7d2de4b752dbcb6d2dacb692d9cb652d8cb602d78b5c2d5cb532d34b4b2d14b412cfcb3a2ce0b362cc4b302cbcb2c2c5cb152c48b0b2c1cb052bfcafa2be0af52bccaef2bb4ae92b9cae3) else (if page < 15 then 0x3468d173454d113438d053410d0033b4ceb336ccd8331ccc132c8caf329cca5327cc9d326cc933244c8f3204c7f31f4c79315cc55314cc4f312cc45310cc4130f4c3930ccc3130bcc263080c1c3068c11302cc073014c032ffcbfb2fccbf12fbcbed2facbe92f94be12f6cbd92f5cbd5 else (if page < 16 then 0x399ce5f3924e4338d8e2c3890e1c3860e123830e083810e0037f0df637c0de43788ddb3768dd736fcdbd36e0db536ccdad36a8da83694da3367cd9d366cd99364cd8d362cd85360cd8135f4d7b35d0d7335c8d6f356cd593558d54352cd443504d3f34f0d3634d0d3034a8d243488d1c else 0x4099023403900a40150044000fed3facfe63f78fda3f1cfc53eecfb23eb8f9a3e60f7f3df8f7d3de8f633d74f583d4cf4e3d28f443d0cf3f3cb0f2a3c94f163c44f073c0cef03bb8edc3b64ed33b2cec93b1cec53b04eb53acceb13abcead3a2ce893a1ce853a0ce7f39e4e7339c4e6d))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x450914144ed13644cd13144b51264491119445d10d443110b442910643fd0fe43f50f443cd0f243c10ee43a10e743990e443890de43710da43650d1433d0cd431d0c342f90ba42dd0b342c10af42b50aa42a50a642950a24281097424d091421d086421507d41f103340c502f40a1027 else 0x49c126e4989261497d25d4961250493924c4909241490123948e12374885220487d21d4865211483d20d48011fe47f11f047bd1ee47b11e847851df47751d347451cf471d1c5470d1b946dd1b546a51a846951a0466d1974639189461517e45f117b45d516c45ad15e457114f4535143) else (if page < 20 then 0x4d953644d713564d513494d213464cfd33b4ce53384cc132c4ca93224c7d31e4c593144c213074c192ff4bed2fa4be12f74bd92ef4ba92e74b952e34b752d74b592d54b4d2cb4b192c44b092c14afd2b94ad12b24ac12a74a8d2a24a852984a592944a352864a112834a0928149f1272 else 0x523148b522948952114835209481520147f51f947d51f147b51cd47251a946951a1467513944d5125444510943650d543450cd432503d40e503540c502d40a5025408501d4065011403500940150013ff4ff93f94ebd3ab4ea13a44e713974e4d38a4e0937f4df53744dcd3714da9367)) else (if page < 23 then (if page < 22 then 0x5519545551154354fd53e54ed53654d553354c552f54b952d54b152b54a5528549d5265495524548d5225485520547d5195459514544d4fc53a54e8539d4e653794dd53714db532d4c052fd4be52f14bb52e94b952e14b752d94b552d14b352c94b152b94a852954a2527549a523948d else 0x59f967d59ed67a59e567759d167359c566f59b966d59b166a59a566859956625975658595d64e593164a592564758c162c589d624587d61b5819604580d5fd57cd5eb57995dc57415c557115be56d15af56a15a25619585560d58055d557055b1569559d564557955a555954f5529549) else (if page < 24 then 0x5ebd7a35e8579b5e4d7925e4578d5e1177e5df577b5de97795de17715dc176c5da17675d8d7565d557545d197415cf973d5cc972f5cb97245c8d7135c4970e5c317035bf16f85b9d6da5b356c25afd6bd5ae16b65ad16b05abd6ae5ab169f5a616945a4568f5a3168a5a256875a1167f else (if page < 25 then 0x641590464098fc63e58ed63a98e763918e163698d863258bf62f58ba62e58a962998a5627989c626d8996255894624187f61d187361b585961618576151852610984160f582a6099824608d822604d80d60198015fc97eb5fa97e25f797dc5f657d65f457be5ef17bb5ee97b75ed97b2 else 0x6ac9ab16a55a8f6a39a8b6a05a62696da576951a4b6925a48691da4668f9a3a68e5a3868d1a3368c1a2f688da1e686da0c6825a0067f99fd67e99f967c99f167ad9e967359ca67259b86679996665597b65d5970658d95964fd93d64cd92f64b192b6489921648191a64619106435906)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x6f39bcd6f21bc76f11bbf6ef5bbc6ee9bab6ea9ba96ea1ba36e89b956e51b8d6e31b736dc5b6d6d7db5a6d5db526d45b506d39b4a6d15b446d05b3f6cf5b3c6cedb376cc9b276c91b236c89b146c39b0c6c25b006bfdafc6bddaf66bd1af36bc5ada6b5dad46b2daca6b25ac36ae1ab4 else 0x7371cda7361cc17301cbc72e5cb472b5ca9729dc96723dc8e7235c877219c8471edc677195c647175c5c7169c547149c4f7139c4d7131c4170f5c3a70ddc3270c5c3070b1c2b70a9c277099c1e7075c1c7069c197061c11703dc0c7011bf96fddbf36fc9be96f69bd96f4dbd26f41bcf) else (if page < 29 then 0x791de467915e3978bde1d7859e077809e0177fddfe77f5dfc77e1df777d5de47781ddc776ddda7761dd67739dca76eddb7767dd9c766dd9a765dd9375fdd7d75cdd6f75a9d627511d437505d4074fdd3d74edd3a74cdd2d7485d1a7461d11743dd0e7431d0373bdce47389ce17381cdd else 0x813a03a80da0358072015804200f803600a7ff9fed7fb1fe27f61fd17ec1faf7e29f817df9f787dd9f6e7da9f617d79f5d7d6df517d0df417cbdf267c75f0d7c15f027bf5efb7be5eb57ac1eaf7ab1ea87a69e987a59e937a49e8c79f5e7b79e9e7779c9e6e79a1e667981e5d7965e4d)) else (if page < 32 then (if page < 31 then 0x898e25b892a23f88fa23788d222b889e21f8856214883220b882a208881e20687fe1ef87a21e787961e187821df877a1db87661ca86ea1b586c21af86a61a4866e198865a1958616183859e166858215f855a1548526148844e10583460cb82f60bb8266092824608b81ee07781a6050 else 0x8d0233f8cea3398cd63348cce32f8cb23238c7a31d8c7231b8c5a3138c4a3118c4230f8c2a3048c0e3028c063008bf62fa8bda2f38bbe2ed8ba22e68b922e38b8a2e18b822df8b722d18b422c88b162c18aa22a48a8a2a08a7e29e8a7629c8a5a28f8a262848a0627689ca27189ba264) else (if page < 33 then 0x90664169056414904e412903a40c900e4008ff63ed8f6e3d78f5a3d48f4e3d18f3a3cd8f323ca8f263c78f1a3c28eee3ba8ee23b48ece3b08ebe3ae8eae3aa8e9e3a48e8e3a28e863a08e6e3998e5e3958e4a3918e4238f8e3a38d8e2e3838dba3518d2a3488d1e3468d163448d0a341 else (if page < 34 then 0x920648091fe47d91ee47a91e647891da47491ce47291c646f91b646a91a6468919e465917645c916e45a9166458915e454914e452914644d913244b912a447911a445910e442910643f90fa43b90ea43990de43690d643490ce43290c642f90ba42c90aa422908241e907641c906e41a else 0x948e4be92f64bc92ee4ba92e64b892de4b692d64b492ce4b192c24af92ba4ad92a64a8929e4a692964a4928e4a2928249f927649c9266497925a494924e4929246490923e48e923648992224879216482))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2222 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 46, refAt (2176+i.val)<9508 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2222) : refAt i<9508 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4454, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2222) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4454, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 127862187879899829 312085820769378986 296187922196008574 34138179550028462) (.w4 60731080311743163 81138437216344754 312376396965809818 122797154700168754)) (.seq (.w4 14426024213941450 186693967089443494 192608738371114242 230602383239127266) (.w4 268181367985475162 65375189777455362 62418602992797610 186690780179400434))) (.seq (.seq (.w4 126736580133459126 128677434042158718 50314513297383010 30751422813511618) (.w4 284644987094896234 71491918562306 193163205672894474 184866694730683766)) (.seq (.w4 37934424720610670 184723839982567438 192603236514466046 311391203367297250) (.w4 52151423737077018 112382898216701422 232575792858989194 187116394380858726)))) (.seq (.seq (.seq (.w4 185845139989271810 110414196938966070 312094015460155490 124343519019344450) (.w4 296187922196008574 62842310125724299 82544141342545470 184860639012130354)) (.seq (.w4 296186028005723230 209074955939286082 493738876013686 184723840009707370) (.w4 311144887996190158 68048725351800389 203719041302331534 294220483345843962))) (.seq (.seq (.w4 111960136151533278 71491911753626 192459518231117834 193308835278427518) (.w4 5564823943056498 185847278804339778 126739745588184118 23014481400758938)) (.seq (.w4 282952735642422474 296187922028105166 273665598807122091 25123529429419774) (.seq (.w4 33285805522226262 113365088435766546 124347345719203002 248895800867724871) (.w4 186416027059422910 130536492319052986 285601069389649250 5005683552624798)))))) (.seq (.seq (.seq (.seq (.w4 311948390488284442 33426556045168282 36522497067253766 192748969173000062) (.w4 186553306982454470 42160354881115394 184723839754376354 262264479407737922)) (.seq (.w4 193590310255137926 23577358284688914 115194336565070122 282952735642428042) (.w4 130537815340556966 294255942716957314 128707815393263837 276486906980403050))) (.seq (.seq (.w4 70018418775623534 203717666966541886 63404182091140466 127863837211041962) (.w4 23433494060273170 111397516926586058 193308835278427518 192603236568600886)) (.seq (.w4 110408729547710690 196123688232362082 37934424720611126 192890252144476174) (.w4 273497619634918530 310259068112800030 304770443385835166 287181899506450682)))) (.seq (.seq (.seq (.w4 108860457980331030 259036845668762526 192465320805995894 186834781959164214) (.w4 302524270100026626 3316808095039530 184866694643393162 193450771005379950)) (.seq (.w4 493738876011694 184723840009707370 310824620875391554 71414758941327) (.w4 283656435731464250 52152737764934630 3314321052732946 193167831501706590))) (.seq (.seq (.w4 193027106963133818 2885163897918722 185845140005134486 312094015460148278) (.w4 311109634897286506 76776226861583370 23293370847134906 294079174686608462)) (.seq (.w4 238342215833161366 86627078835871098 257764169575499174 193449576996347874) (.seq (.w4 155028216998859974 189227250541466758 196261797189193342 131661245548533198) (.w4 81001804472358242 68049202248358578 106891649313080734 239473183804820430))))))) (.seq (.seq (.seq (.seq (.seq (.w4 103381033315797994 111957747998591278 36809907722325098 32863197816225794) (.w4 187113911889892722 184863422040447170 189227254838793402 42159835192561278)) (.seq (.w4 196267844498951234 185847278804342222 312094015460148278 127869502368060778) (.w4 103412747521303182 129235461883632305 214839171175221334 86626237022146206))) (.seq (.seq (.w4 257763186027988390 204283876731194786 36525391875212614 9782327299220154) (.w4 311244857571876034 186412694046448926 189227254836565178 293517070903086718)) (.seq (.w4 196405163209065646 37934424720611126 192890252144476174 311285634184582274) (.w4 310259755263139421 193169257285094506 192465320805995894 188945775563313462)))) (.seq (.seq (.seq (.w4 42159835198461118 282952735406101666 308572580543275686 131663195328941426) (.w4 122802806708838870 296186028115822370 310824620985226498 262124643687113331)) (.seq (.w4 71363060243714 18366270436606990 192745623331471454 310546225211708674) (.w4 493738876011694 184723840009707370 122793727127265858 296186028115822370))) (.seq (.seq (.w4 184866694805660290 221277672083625326 111824281888170614 36809907722330738) (.w4 193308835129262090 223004441090919538 186693919887267166 1486975833937146)) (.seq (.w4 185845140005134486 312094015460148278 121114025617593706 306319157152253734) (.seq (.w4 131663075128969518 311242916264747478 311105992868826750 36489349872817506) (.w4 35122660041491786 8799247916932378 192749488682634658 189227443813555486)))))) (.seq (.seq (.seq (.seq (.w4 296187922196008574 37934424655339670 192890252144476174 311285634182485122) (.w4 70440743118505909 59464112179840414 231170294766964382 186412676728430562)) (.seq (.w4 196264425536165050 37934424720611126 108160095015212394 193027106963136966) (.w4 80853856935808562 291681960068976146 296186028089475086 75755109013851554))) (.seq (.seq (.w4 129269236556957094 13162968814787078 285205592037723226 103371687357127938) (.w4 127863755647815150 221600656577594014 311244470931364546 209071532868439074)) (.seq (.w4 37937654604565622 312094015460147358 310824436188122750 184723586496271714) (.seq (.w4 308575982157632874 310859818124647710 291678902030893493 52008796324695062) (.w4 263394399246686018 89864195767471198 50174450101066834 193726666743416246))))) (.seq (.seq (.seq (.w4 109429038780192094 141661497020949159 248474842578068107 112388378686331062) (.w4 193169300417616238 311281781453821306 293090035284122633 298862926448367862)) (.seq (.w4 191479192087630134 291681814308096891 260294991883469998 108860903807360194) (.w4 494189688854246 110410761057144718 184863422041492574 140069456760212490))) (.seq (.seq (.w4 224828608177971302 155031833443771018 240734216444253318 52006664858733606) (.w4 238344904577849062 232294932064177262 193587814973113290 184863422041363826)) (.seq (.w4 191479191999155210 206257650526888563 112526895649196626 309138923576433478) (.seq (.w4 232569157022589554 36804135266878570 37789160232517634 221879996948092066) (.w4 224234362 0 0 0))))))))
def a0 : List (Nat × Nat) := [(2222,4421882244029259367276038976716831),(759,1109271353555622958310456819857),(2208,510093259611153526316513959970),(2217,1269059724588636433371919131841558304903490041152134168604),(2210,66466511558167342434031403054020263966),(2211,208999167761361693984887443910535249831261092602485009785819480092),(734,209821919273747587992019682479508854098073975338190347888564092956),(1710,1286237873994878514746493379657218000786835816641504923173632847736545442233507638954879763048570692934760610289240113160)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 193587814923575973 193449572766651522 89864195874562274 310826527839294782) (.w4 50316909917439526 49611482964100498 184863422040446338 110410223065074726)) (.seq (.w4 148548434040004706 108446139908686762 201471961710895783 56930047240640746) (.w4 52150830975621094 232575788455366782 185845006572258474 111397181919005242))) (.seq (.seq (.w4 193168089192404090 186978792143132026 108444155495126214 198973459051514362) (.w4 26247552332005853 15980046590477482 147569404889077434 215259652792321614)) (.seq (.w4 311526963861068702 187116394381249630 312091215242005634 112525820883345634) (.w4 110127774209087522 42011353818931418 248759182207549450 206111767676786198)))) (.seq (.seq (.seq (.w4 312094883278293586 192886365114797118 112669398367278450 189083558042998154) (.w4 248446376532053022 245660655464416714 260295258208278290 153763662745108482)) (.seq (.w4 133921244497256586 189090232597028158 310826527839294782 88596046464091686) (.w4 106752204631639798 101544986260604310 192464427394598278 11051232345133366))) (.seq (.seq (.w4 132900898767438238 248473691531445674 224837039070184074 33012431039299598) (.w4 155030248553127178 198970366599959686 205553937262118413 311107079319656066)) (.seq (.w4 184863422150812310 191479187704187914 51018998691634186 110409257671266390) (.seq (.w4 195562237121599174 230742529027017854 37788026395100330 311389400536650914) (.w4 193168089192404502 189083558042998138 311071105825707326 306887063435287366)))))) (.seq (.seq (.seq (.seq (.w4 42152001111264366 33003943894646794 140498790420389094 110980050132344258) (.w4 268744940859101062 69596807689864278 141656557857345218 82692218769050606)) (.seq (.w4 248763013518399738 225115872639916278 198939210872718814 109142259388064422) (.w4 193449576983894714 89864195767870018 255092541125235966 79166982587622018))) (.seq (.seq (.w4 50316909883231142 50737417244312978 184863422040446338 308711032951446203) (.w4 152068795354257906 52150027682252306 245663391358585978 244112585941127438)) (.seq (.w4 193165602433343386 108444125569684858 51442754068875770 293508768598132102) (.w4 192881885457745070 209491941206594690 50174450101067070 184863422040446338)))) (.seq (.seq (.seq (.w4 282952735642422338 310826527948348090 108727592380768482 5981581633454818) (.w4 215262586261147358 148552922280826942 229050960335147278 293092590732515790)) (.seq (.w4 70590177811466 209491941445010446 192745898275440090 193449577061881198) (.w4 191335357856686306 69181961199490370 50174450148902438 184863422040446338))) (.seq (.seq (.w4 37934424655339926 291681814190298474 308574290024136718 311244110357897799) (.w4 64248611327484559 238346643064726158 76332488400114 311107079446922766)) (.seq (.w4 193449572803484014 89864195759345974 245625257457685822 184866694900679794) (.seq (.w4 37934424655336814 184723839982567438 293939188934680759 224837129451409294) (.w4 221874263362049734 108443876361702266 311246798979009018 37934424887725122))))))) (.seq (.seq (.seq (.seq (.seq (.w4 493867723986282 260723993713942378 140111615207079938 232434952182763450) (.w4 308572846831507922 185845139894244666 192889362823185462 233696267151578242)) (.seq (.w4 23718542530119114 232434733309167070 311244110210729766 291684116223566406) (.w4 493317831460014 106750954952269674 50315170409548710 193732937396061570))) (.seq (.seq (.w4 192886365039301982 308575982149898550 240776143722843146 130965529457007773) (.w4 290554475419476130 310828160024384862 199469627629966514 88176037303225034)) (.seq (.w4 192607196534874770 187119529706722434 186553238378583434 32555043752449282) (.w4 263257376894813514 131098660762616946 112246627622520214 308572653557326478)))) (.seq (.seq (.seq (.w4 189368065249315850 308711424060884442 40047848389583074 264376907448387110) (.w4 496006484926170 11048938923957478 308572653557326478 52711968351259658)) (.seq (.w4 296191465368789634 36810852780515983 7529462069789602 258288706538111186) (.w4 5981581633454818 193308830983198078 125328324869135535 22873838429474318))) (.seq (.seq (.w4 193171692714531182 263288026018420090 52146591875270161 263258463600575138) (.w4 51439782015209030 93662909528475014 112246627553314198 42159779255225410)) (.seq (.w4 120963886296269878 109425336637530518 52715610514072206 184721353112231230) (.seq (.w4 296187685827712362 108444155677578438 189367983850719738 209491472219871930) (.w4 193168544500223042 311526314393834874 71363304430786 128394168079811746)))))) (.seq (.seq (.seq (.seq (.w4 209491477418418490 264381756447983914 186553238376489350 55389622902789382) (.w4 112246627423160054 209528809331040898 280990038685322713 209491464464572718)) (.seq (.w4 277887706259982006 187116196811705462 240737171395387970 309133656832713286) (.w4 230742524541870462 62707778985462894 186553238262711990 123359245555114639))) (.seq (.seq (.w4 22595863942073470 301958575589363082 155028251254658402 186553238172800134) (.w4 309133656882775514 230742524541870462 62425101417909358 55100253598320306)) (.seq (.w4 50315226437715490 184863422040449678 52711882542093490 122098904513553039) (.seq (.w4 209212368928181826 186689968431374726 227615737901814966 294359498608153742) (.w4 245666750158406626 188378715267599758 192467730370333698 262269040636922974))))) (.seq (.seq (.seq (.w4 42010181159949446 52714132965368418 37788026364434342 192604890138481826) (.w4 50315226293540206 111823799902379322 111959191199878542 60307918823167802)) (.seq (.w4 55241145705760134 192460124081036602 186416220214595894 260303405897684154) (.w4 187116411559414218 79854403654918 108861729324860458 37788026375045546))) (.seq (.seq (.w4 184723839914153122 311279449244115170 68753568141344793 60589032842271214) (.w4 2042894827199934 124769446377754042 294496606820697098 184439878135516282)) (.seq (.w4 184863422041232754 309695585563511922 299390950789154246 123788085247282330) (.seq (.w4 121674686398010934 15270475001963150 2744421859394730 191755981164969994) (.w4 109429790497510562 193168089192404318 187119529631487354 2785207078822466))))))))
def a1 : List (Nat × Nat) := [(2093,1427402880242588843944266228019076618692829200),(1651,3114212791954838292544712847555030934444176915554225078301),(1710,34064753503866580568940752510898159646),(53,84327298798066943314362397),(1835,46528618738720980070465599745099538457),(2193,34065362015768771376185639725208715294),(1488,2286046912410654822169690730936174775017652252),(19,815633013589490087714499628756897296963164350899748766583359705055238)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 310824663824924749 308715027425332234 64248611315155023 493738876016450) (.w4 192886364938116970 127261958958422714 295626999297286806 230740226702640030)) (.seq (.w4 209209693190293802 52714257766359442 189367983735120450 62700241419442874) (.w4 310822168527963542 54225511700698310 123641652402521514 207805891718742666))) (.seq (.seq (.w4 311279449322362226 72136026868750153 311385466231260618 71363270353558) (.w4 310963288299472034 186691020927339582 308715027425203390 79166527333924942)) (.seq (.w4 112246627423160210 209493624958952066 3595306629896687 23298395880882178) (.w4 268744494044351930 120548786389845470 277887706259986242 187116368610397302)))) (.seq (.seq (.seq (.w4 193027106963137090 240740959350754314 2744825562341958 55107941661972975) (.w4 112525843246553926 52715417312107826 155025743069386078 186691020814226566)) (.seq (.w4 67908729963386038 79027001061613354 89580938246424462 108300609212189158) (.w4 17810381335498202 97184933162716218 193450775282519102 92119232815928690))) (.seq (.seq (.w4 280741810843355714 280280810545285313 100001653131025538 30189490595368406) (.w4 287886626584988762 68894790875546418 280702456036788326 39196981859519638)) (.seq (.w4 232572129121996218 308572846823377982 186834708944718330 262264595267134022) (.seq (.w4 191757518860915846 310824522085504394 39759622551175206 36384057674766074) (.w4 185845006572258326 193168102077306218 260303487444651122 89621942428041294)))))) (.seq (.seq (.seq (.seq (.w4 123639401842415301 52854445446466018 263252205830611566 36804135286541422) (.w4 311382846266998794 233561805640766794 193168089192399162 308572653482481014)) (.seq (.w4 310821485470356874 308715027425334530 261564540409839694 301954800296594978) (.w4 264384612692465474 189367983735120450 55380285707197114 112246627423160054))) (.seq (.seq (.w4 282952735406101666 310824380356958702 123893415999902918 123505029492841534) (.w4 22873520601894330 193171701304465774 311279509445481850 294635544823139769)) (.seq (.w4 55389442579828158 112246627423160238 37930039726118050 282961952377602062) (.w4 192886365114800622 89864195874559174 2753802257900162 123499618040322543)))) (.seq (.seq (.seq (.w4 229050960346680762 123925262109319814 109852741505425823 52850700028282314) (.w4 74248265844859062 93662488616437174 112246627553314198 37930039726118050)) (.seq (.w4 120541674049307310 64396036236050646 233557201322182170 186553319980990542) (.w4 192461824681908922 155028229848108126 308572653653922950 252384848897971594))) (.seq (.seq (.w4 4829681336525446 1628018305340510 152071389747681158 40044503599879926) (.w4 254673429591564450 184723586496275014 193449572766651750 193029469238267010)) (.seq (.w4 191479192093529366 50316909917440202 155028216971593106 255090887495718022) (.seq (.w4 26925467008311938 111257625458183254 111964070257297282 252556856850322506) (.w4 219481708941610106 252419783033297110 110274271208348738 112666263040890238))))))) (.seq (.seq (.seq (.seq (.seq (.w4 189931131327423042 106751465875375494 192464427395122582 137293060047573302) (.w4 79407792331858 5419675375174698 37788026395105018 260299622037394594)) (.seq (.w4 151334434425610822 280563578345428806 111121685519473010 211881549396514686) (.w4 185144806781944318 230745861892278838 153764676099969294 209353463059128458))) (.seq (.seq (.w4 17248977370552058 211950227883178 37647288872534030 185845006606861366) (.w4 119279211409251558 193168089192406334 112669398291518842 240737364623696450)) (.seq (.w4 191619933876983098 104922213777480786 75788668682046426 192464427395646886) (.w4 261534859992961334 107320041406177942 81143913224150010 118294023072455658)))) (.seq (.seq (.seq (.w4 255092541125104918 50174450147199178 184863422040446338 288729363416651583) (.w4 152741809383085370 111822727117741034 296183111777851806 71539158355066)) (.seq (.w4 112669866628161658 206960272722305634 493588620313626 18369663193260130) (.w4 252031547992120606 109423850509504237 240033754388430982 251998180305607402))) (.seq (.seq (.w4 38213623275129978 259033663355814486 21604375037280418 70388102267930) (.w4 291687371745460238 211325058990676182 18375732250744638 184723861296579702)) (.seq (.w4 112103313087468906 262273726370881762 191197674213283182 79174322872718658) (.seq (.w4 50316909878119334 155028216971593106 312478798646023302 37092233261687394) (.w4 42432354887205790 42470958281458850 32588715076033729 41729943050190854)))))) (.seq (.seq (.seq (.seq (.w4 222576902726817334 149259779445563350 193168084897304358 104922213664888186) (.w4 192464427395122582 61687742492512566 242001437713042542 1478866794119194)) (.seq (.w4 33003943894646794 184582844711902402 38389571070399858 136128510863806293) (.w4 206820613356980378 112100748825919650 70863844563555642 138135779708800703))) (.seq (.seq (.w4 195275547932786851 61720954329957954 82548453447636794 259174249210676706) (.w4 32581748898208962 287174860021499054 137009665150230378 68616137779517274)) (.seq (.w4 80997364644911286 312509755414353654 252562392930124982 184583604948508810) (.seq (.w4 112666069863304306 189931131327423042 191479192093529342 86344560371899474) (.w4 58901935361820622 50174450148902646 56648353085327166 192464427394860430))))) (.seq (.seq (.seq (.w4 209391619483570486 312552267267120205 141660186948731913 107313342075178094) (.w4 252560288359324278 23436225674813538 112103308792497334 189931131255332126)) (.seq (.w4 68574516399379774 59604154002380318 80859397393287562 269164733986473422) (.w4 213139942344506 265783466200207238 64108522457596930 223844326052138022))) (.seq (.seq (.w4 141517589958561702 238342215841551794 252560288449759534 70867731604374602) (.w4 221872824468840550 209351130900144818 112103308792499294 262273726370881762)) (.seq (.w4 191338450356344174 69181961199490370 104921942961359254 50174450148902538) (.seq (.w4 66922666478208570 193726666743417474 308713322291336542 120262990768015215) (.w4 255092876170829838 193726683923811238 112384526035653982 195008978))))))))
def a2 : List (Nat × Nat) := [(1994,6110747228073863222489506232569374498917941324),(489,42373929596200811277829048877888667692),(1710,4158295105149604741095119791603742),(2193,279063445633180250993791331389459593936924),(2213,2596430713752473325202272378265634),(1501,5664720069285358143416226046850794228367458320),(301,38882515307422541866487072419993722891),(272,1395255409527183361388670911219163907280752777715960761034861126451211),(943,14136488659149705682759997588551216758857510755964880319895443359179964433),(400,101329950501935680902007826360127232852368583059553215878329969028839051214878),(475,279058460703632933827928318571697108402204),(1487,151396815410815534276757659617968945106935335677687571639435542556)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 209388093323417405 252556856766568305 295904179460839638 193449572803614526) (.w4 106758870590366274 192464427395122582 39759622680285494 192886399330484234)) (.seq (.w4 110557918467298434 119002988991415958 213006646115374798 192608064051683518) (.w4 240737179971687790 104921642435679546 49752413724804502 155028216971593090))) (.seq (.seq (.w4 37506543081690246 282956059689681006 255093468695298062 111825351487857282) (.w4 36810796779504650 66926347252465674 193168102077306218 28085689884707954)) (.seq (.w4 300412889966252250 138137948896174430 4858873050372278 14848520135050390) (.w4 112666263041278386 240737394623978782 104922213666460986 66077764805134398)))) (.seq (.seq (.seq (.w4 308709229090506858 282952885733753618 293936560214835214 34974376209490498) (.w4 191339386707975178 50174450148906306 184863422040446338 36810797036411986)) (.seq (.w4 66926347252465674 193168102077306218 219763710868687986 200061709333105790) (.w4 15279047927729958 293087436790374562 193171739949205802 240740890652513658))) (.seq (.seq (.w4 310826527839294782 106751465902901198 192464427395122582 79789927108918) (.w4 353057088275498 192882770221007922 209777744678589570 288724741995169230)) (.seq (.w4 200205904251653186 92963555761919414 112387914894220298 193449572689713618) (.seq (.w4 310826527837856322 106751465887565742 192464427395122582 39759622680285494) (.w4 282956059710652426 192886399330615310 132757704436159618 252562393089639070)))))) (.seq (.seq (.seq (.seq (.w4 231590308380090506 112669398478163002 191479192139670082 104922432820812882) (.w4 50174450148903934 184863422040446338 282953864947245638 66926347252596750)) (.seq (.w4 238313290378319210 112527329530023022 223709850591764582 191479192095628366) (.w4 91975378378858579 214132803776611478 231622159762265458 139830402076842213))) (.seq (.seq (.w4 295768737415372962 291122265894621070 134904924928675522 493863520510642) (.w4 37507698140708866 308709723137442866 308570381520016514 86351934778841786)) (.seq (.w4 50174450148903846 184863422040446338 215824333589619271 152073275100037906) (.w4 32868991923847178 213713292955421802 73308683305986 153764676310208782)))) (.seq (.seq (.seq (.w4 108303091622682762 185852810724842566 291685207246831758 492750895776942) (.w4 119275470437818218 184723586496273726 112103308792501610 262273726370881762)) (.seq (.w4 191479192139666798 58901841064303698 50316909880215286 155028216971593106) (.w4 211924894203450502 221873872583334921 184866694916408502 191479192092349806))) (.seq (.seq (.w4 213713288626346163 76474074205306 293938200894312594 501525517900810) (.w4 14714762230569122 193449572794174754 191479192204943938 283941316811987123)) (.seq (.w4 282955557177988978 351858988483754 34270731648574098 184724741904602274) (.seq (.w4 255092468219975018 50316909917446786 155028216971593106 247912621776934022) (.w4 14568424069208322 292530314975185958 210902833862082562 80997364644911782))))))) (.seq (.seq (.seq (.seq (.seq (.w4 110275516849917274 308570381514642782 110132928119117078 213713215457106711) (.w4 68616137779517274 187112962713393334 86344560260748602 62700348603828174)) (.seq (.w4 49752692897678742 49892966535595394 184863422040446338 216707318777056314) (.w4 151052834893797121 56510205668301910 210340897559742170 36103682025527042))) (.seq (.seq (.w4 14714688974559386 200061769430273370 11189744907133050 260717419096506514) (.w4 293087436790374562 193591860765198634 112103313087599986 193029469238267010)) (.seq (.w4 310826527839294782 104922213568415662 106751465887565450 74241015871505814) (.w4 192464427394598278 110130415557349686 240740895039887538 118719860460788503)))) (.seq (.seq (.seq (.w4 120125556135625354 107315614183263578 14713254630201506 82826848995972858) (.w4 46233388097806186 311381703724047370 185844899232941110 184724741889400038)) (.seq (.w4 112103313087468906 191338385931838018 106758870590362946 49752967775585686) (.w4 155028216971593090 222477251078460550 254102654107451713 244006951215242010))) (.seq (.seq (.w4 35966384746071053 222583602875276382 243972759023979186 23437067706634150) (.w4 232427977257852774 263531396002029418 109148388499986018 50316068103856710)) (.seq (.w4 50178749490074950 193168076315892818 308570364304889206 310824633752558878) (.seq (.w4 252983440635566778 255831460177714462 50317652907466937 112239442154816626) (.w4 211917090422068574 111116204972515445 62705485541218106 186553238145403082)))))) (.seq (.seq (.seq (.seq (.w4 79308596286494899 75477108740528158 280564123740079946 299988890757571158) (.w4 62418602992797362 186691699302663922 129693287217829046 99439463393894626)) (.seq (.w4 42858488778655894 292386072794170142 76494220170691902 193027106963132006) (.w4 113513823229908158 76493949712107647 222437135865808998 292245391141569506))) (.seq (.seq (.w4 183171123341624470 88172184631317594 185849705474884658 255798156878485382) (.w4 259033663169298854 33004068493008746 23441693131342614 192886365115842606)) (.seq (.w4 187113911890023794 184866694913657986 189371776198055278 308716719690288326) (.seq (.w4 50315496993752407 112247636952419978 308572653653923166 26955185956037250) (.w4 227227952875375702 131098815180118738 215964925112391859 52286431560669818))))) (.seq (.seq (.seq (.w4 107737774152321702 50879894232570122 209208181316846982 65093344396413522) (.w4 15977628497676434 26955169756021542 107878680074191454 50315926494318182)) (.seq (.w4 186553238262716594 88175401679393982 131099936164482198 111115642496391347) (.w4 60448664868165434 209596597873087674 224550603425254170 111121036995396442))) (.seq (.seq (.w4 62418594635913210 186553238193510202 120967236466185406 224590885922475158) (.w4 125329089230604341 111113112507321926 83950562516602454 74522808838196314)) (.seq (.w4 190914360866833814 182748296703970150 131096981172196430 37796925622392926) (.seq (.w4 185849705474890742 109423850427979654 46381637686073082 493429496022042) (.w4 110275542351552610 182788699426198910 0 0))))))))
def a3 : List (Nat × Nat) := [(1487,2255988350671761248659456664591564910217016418054317555740),(1539,1186341743722011321544316942472856473114252567792601336240576951336990),(1472,16308016241984117530797),(1733,2596457943596379775353464173985803),(2193,4158295105451836195998777085280286),(1817,401127031283615175271495516177),(341,2286087746627276359270740204676077792723746846),(1505,18727630835343570540212661445907806483769993846818),(1694,1532675151929541551632051929190290930255827216226016690220),(766,225451801940551798333861462158444722990975400340255696138977689630),(1298,610332159375058599104754598250717285783876285717331335414715046292084003359366768571095232364721316640009649394232156164)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 187113911889761353 184866694913657986 186416288942593390 240734985143915710) (.w4 296183511093020110 293934244288635462 62705704604864138 222472402048714422)) (.seq (.w4 69596605786818513 293934245270460546 110411899226623626 70384052019050) (.w4 67348559717270582 50322132604488402 182755400422070450 192462258434674190))) (.seq (.seq (.w4 187119529706722434 186697764025994370 104782252359787078 91978333365929714) (.w4 115618374367120362 41313541783620730 37788026399954770 288728629043857162)) (.seq (.w4 184725759859556994 187116394380858730 310824663932537986 189367983735118522) (.w4 227188689299251782 127157856255411894 192461940851941082 182792298724136134)))) (.seq (.seq (.seq (.w4 107456927185570745 57359316345357146 107037794191084630 49752254820458830) (.w4 62559718450595214 97181016058304314 127298593745341010 182753480756890618)) (.seq (.w4 36952225738853734 291682303644992006 121949735946099714 192886365039299762) (.w4 308570381514640498 194012518417636638 186693967211733634 48071273460470966))) (.seq (.seq (.w4 111259411002133410 292526208883693370 287604777679263826 50315496833884558) (.w4 112239373466148570 187116377193125214 184866694913657986 186414150157669742)) (.seq (.w4 48071273457849530 125857792240323490 24284267050245730 129549560275206902) (.seq (.w4 82826522413305466 262974381561678938 50878120380925678 302236223758337710) (.w4 186412444910556510 263006546644636858 85359036986758821 90995941011425434)))))) (.seq (.seq (.seq (.seq (.w4 62418594436679282 14850332721878842 185570403810741682 293931286174567534) (.w4 232572039119838154 42011353865852666 493425204593262 191755981118177290)) (.seq (.w4 120685688599549090 192886365039299490 296185465365402994 184866694913660102) (.w4 240740959447749998 186834708944721074 104815711471473926 120720108301913665))) (.seq (.seq (.w4 63411015291574353 62702234191596582 42440833189348758 308572653557320822) (.w4 310824633752558878 308713373860436666 62385184977257814 227227059474598866)) (.seq (.w4 115624614935202090 69426792525141178 280562354262837066 130256250002153806) (.w4 111114723180351038 50596967522834746 62418993835083142 186414502250350322)))) (.seq (.seq (.seq (.w4 127406544623703226 42855422169521794 128286114296039682 82545047372762670) (.w4 108303091604327514 1619196241969290 299279804507823410 184866694806576130)) (.seq (.w4 186414150157669742 308713382450238650 47921280166987094 501216342906618) (.w4 293933708426019894 310116122924225678 104788476835470150 185845006572258326))) (.seq (.seq (.w4 193168102077306218 299316745694547058 299984127607511297 209208181304527246) (.w4 123216124251016542 293939377945906574 282960217305719406 37928763849639082)) (.seq (.w4 184721245731882034 310828159852942698 308713373860436666 125998529713866070) (.seq (.w4 63411462141184298 60452444401636530 30473399908009718 121808298380171150) (.w4 293931466370260962 109427161839376466 209215272530806710 82544154041585050))))))) (.seq (.seq (.seq (.seq (.seq (.w4 287600779156987510 79166750889943354 112246627423160270 187116377193125214) (.w4 193027106963137090 186553238313312898 104780527099385022 99010937534385146)) (.seq (.w4 287324806176638650 287637939273927858 302240690543332893 68723105083495602) (.w4 126033347917710798 69315118027835690 60589324882609542 185140193951161650))) (.seq (.seq (.w4 192467485397681162 262267730671637874 186553238268875910 97462833646117474) (.w4 918639919957474 60308163564216718 34130367834167710 209215306667198202)) (.seq (.w4 185149630004270646 192467292095709306 184866694806443378 186693967211730286) (.w4 194012479635526838 308713459760177794 309694056493285414 260295137912226838)))) (.seq (.seq (.seq (.w4 37506543069629506 308570381437963258 37928768407669798 184723839997777058) (.w4 62842310125723863 82544154170433306 109432423183617422 191755985378287466)) (.seq (.w4 104782352451703970 187116377193121110 186553238378583434 36487661948704006) (.w4 111965693599088642 193168587294313562 212128472434808182 65654040585503586))) (.seq (.seq (.w4 195274366816814094 192886364992769134 186691699424826738 296191040174888118) (.w4 77196498854123407 286052335985167942 61996833060621402 293931466470268426)) (.seq (.w4 49759698011754126 70300791410984758 277891971157789286 108300922643746282) (.seq (.w4 110409274748771398 219480265734561942 37930039726119066 203726149426544798) (.w4 193590288707682722 112103304497271938 262273726440218850 310824663824929926)))))) (.seq (.seq (.seq (.seq (.w4 186553238262717114 109151343406683326 107318546527520086 918322090806098) (.w4 92960077022042570 36944868447291698 492587652025562 291686297999319698)) (.seq (.w4 185849705274868686 311530412692275706 184723826835790950 262270213162603882) (.w4 189227473885926534 273667530596783366 258332561302684298 302515461106499598))) (.seq (.seq (.w4 186550880211378026 249882449480288403 114214220805375802 110409257793034006) (.w4 295626604040757370 112666069761592474 115618318613943554 82827543627664562)) (.seq (.w4 111255486558705430 74242068163663674 62700632070096262 93663270318574502) (.seq (.w4 190069467792475542 112245841686896346 186553238269793630 64534613176816902) (.w4 310826089861809494 300371341559931458 75790640132721434 50877523544311634))))) (.seq (.seq (.seq (.w4 62986745803638174 209206832665265914 113371685546691778 295904041854635226) (.w4 232572038857818530 42011353865852666 493425213375510 37789173407088650)) (.seq (.w4 185849705274868686 184724428201467110 155028247035843946 262273726440213618) (.w4 310824663824929926 186834708944722618 48071273460471042 23439476051642154))) (.seq (.seq (.w4 62704935633100982 277887392722652518 262270183022462134 186553238268875910) (.w4 310116337867458707 34270731903238154 184720309498352802 16926040014263658)) (.seq (.w4 23722618459325170 291681943075495554 500464636461742 302515461263789218) (.seq (.w4 109708211569368938 70863445028706106 287319110869911010 184723861366049970) (.w4 263296378 0 0 0))))))))
def a4 : List (Nat × Nat) := [(1298,1256790778968772533831701039396814003422358157918258692130),(857,7121303487401755131950),(1868,8356860370457169691247083187568684),(341,34064753536047883139041869029993332764),(440,20791029973649263165828971491401715299359083942660052634304542),(458,34065362015773002616554290927320186910),(1507,34064753536047883139041869030865780766),(548,11450702616087687940889029361425855363442554769969754459586589),(2008,16385405698069862279279898905850824051847430061367068347484655360892832797183621795745558570111377142033311571984)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 186414150144040801 48068327008441534 50315565777094606 186549510236741338) (.w4 93662316840555706 308713459760174362 308575913547732362 259035346984542051)) (.seq (.w4 36100280307221406 4999486095559790 203726149426544798 192745898293395874) (.w4 112103308792501614 189227246246763194 62700520349573702 187119976462484886))) (.seq (.seq (.w4 203717666055230814 302377798758108342 262123857867377774 79325928824002) (.w4 493695758435502 209209616040796058 50315565758221670 193590288705068762)) (.seq (.w4 193168089199875202 184866694913660102 186695625134380398 48071273460339894) (.w4 70553293751256874 62981643354703270 209209766368709850 120691031398351266)))) (.seq (.seq (.seq (.w4 34270736198205454 282679189076776266 48063821713442962 308572653557716098) (.w4 186695625134380426 308713459762140342 215545689024791895 155025743098878302)) (.seq (.w4 80859380212896902 123927710175762663 21325515525915078 224268582942613494) (.w4 280284289390022090 37791827611287562 291965591332002018 58197732685057142))) (.seq (.seq (.w4 51723670596945994 50596679741015446 60589342071522998 109423850526936418) (.w4 123637898627850090 252976337784086626 184723861373127742 187113911889761642)) (.seq (.w4 184866694913657986 310826781237908846 240732940669362402 111120739328827974) (.seq (.w4 109424675160653830 23433975278671634 262270195905396782 123893085287945350) (.w4 259028741231411914 123498140359531582 36662835123650566 44270626863121422)))))) (.seq (.seq (.seq (.seq (.w4 111821679290811466 59465396434308134 70868478910470458 291963692797199822) (.w4 50315763119753418 187116364240723674 193027106963137090 263395911199954098)) (.seq (.w4 240734955178631810 48065565320744382 18797892084277830 193449585685370674) (.w4 17241495522575382 211606631153666 184723839892128814 193027106963128830))) (.seq (.seq (.w4 85219832891613783 123499317209925214 86625700136559190 60730066666194318) (.w4 292245202133915962 111394437344724118 296185465365402994 123784314161269890)) (.seq (.w4 109424550395315370 501216254823778 184723839892128822 99010671239859658) (.w4 80862107555137458 109431830636727738 191755985378287466 51724804666234018)))) (.seq (.seq (.seq (.w4 187116377193123202 263395988516184642 48065333620187778 123885753886513850) (.w4 77478330356538542 273667826823435446 30471966299431019 107315618611402822)) (.seq (.w4 28226596039892606 124766255252185194 75930939542543126 86906926175815742) (.w4 93804171024991622 190067513561909882 112241920207167194 293508747099049406))) (.seq (.seq (.w4 291685142824293538 492750895776942 203726149707825366 263393690576159138) (.w4 186553242560431446 192465862154982586 193168089192404350 262273726440218850)) (.seq (.w4 194012544195040390 15556089376252546 111822310520332322 231161820708676282) (.seq (.w4 36943592841092290 493854706172842 110413063159617298 111400016358610918) (.w4 193449568471684478 137295190351352118 73787923908731106 108583570171566018))))))) (.seq (.seq (.seq (.seq (.seq (.w4 8236525379715822 296045925999116514 110409270482767970 133918452531798114) (.w4 109425349522432406 40041428432525030 311523725644336254 112103308792892510)) (.seq (.w4 240737364623696450 191619929581884694 50315797479491110 90989051864876434) (.w4 193726666743417670 89866527898801502 255090887629669830 198622076065620610))) (.seq (.seq (.w4 232575333188834730 193449572689707650 73115828934085762 73151670433024506) (.w4 147566625956894513 254666098189469198 133913427559909406 16399256743778034)) (.seq (.w4 91973230704009186 153614979277324294 312790221103367214 193590709749748898) (.w4 193449568471684226 189088162248729154 50315449587140134 155028216971593106)))) (.seq (.seq (.seq (.w4 263110321554396294 296191529916632894 63968540897089255 71008576244089506) (.w4 254665222037505502 260294992172613646 209914652130090178 89862473497383038)) (.seq (.w4 240740890651335990 55386045148894462 51441083196574630 192464427394598278) (.w4 255090887556796726 150630592536453762 260861021354399882 13304312028528834))) (.seq (.seq (.w4 242423718941755714 36521801316109422 112520624815013898 210199146418740482) (.w4 209914652112528058 23578062874677346 291686976775330498 3034491031847070)) (.seq (.w4 137295714266191738 192886365107459454 112103313087599986 193029469238272226) (.seq (.w4 191197648443477026 104929283241743682 74240556310137818 192464427394598278) (.w4 88283885091361078 89864187219219874 111815962520390778 245658546692103178)))))) (.seq (.seq (.seq (.seq (.w4 42019574385025634 351845902778406 291679597850066958 17808963790381754) (.w4 267199628796297858 193168089192404090 262273726370878842 191338385931834734)) (.seq (.w4 88603734592525634 193726683923811290 206256430768657758 136727881084475199) (.w4 32865594481770506 312792454692669626 201610667707930726 192460695244310458))) (.seq (.seq (.w4 189084150819655990 138035062898890050 115899759126713881 118011723336325222) (.w4 110409270465464250 492592218309654 312796972787762086 194433051647216986)) (.seq (.w4 107315614182741426 252560288435870326 42435786602779818 112103308792497230) (.w4 193029469238272226 191338385884519098 70300065583535426 50316909883230410)))) (.seq (.seq (.seq (.w4 155028216971593106 221876011396174982 186169998394857278 23298928490122521) (.w4 223844235878272066 222582606600408186 299005605248306398 112529086006236910)) (.seq (.w4 245660625274604650 36804135520115114 37789160232517634 186133272065024698) (.w4 192886365130528930 112663780550055282 240734809054454338 255092541125104894))) (.seq (.seq (.w4 60448441398665858 50315449617812390 155028216971593106 2011899238749318) (.w4 2604006460165122 1061958822470242 71375948414982 207807828646626470)) (.seq (.w4 184723582200258658 40190042760615274 193027106963128842 1197860224145171) (.seq (.w4 222576344415407958 214839188430587214 41735720070355410 295619096440144910) (.w4 295660173610779518 0 0 0))))))))
def a5 : List (Nat × Nat) := [(2197,1140272474977465965843341959697651661285290367223909859345),(2074,8843608488873189318159395648339998),(1710,507604382325580251748595154974),(1465,34065362015769073607640543382502391836),(1487,279058460703632933827559275588438697672720),(1476,784723032173951361180315183186572397547565233714153783310),(2100,517458365970724990726001471999939128731208649541068678843760745371518964050387675856421109771)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 18375732140777681 295660169382272286 2504054162528885 2469166183550757) (.w4 207802271233809418 191479192017371518 108156821279705594 310545172952449050)) (.seq (.w4 1477831713817502 282961484219613186 2081506687128710 2049715356765473) (.w4 262273726555554314 55389687340668270 50316909917439670 155028216971593106))) (.seq (.seq (.w4 184866845145110246 295907665902148282 37788026399949930 295627038005469882) (.w4 193449572766651522 255092468156801602 291652283091853954 495933453697698)) (.seq (.w4 109425362407332338 136446586436912658 89863066060003974 296187685827710046) (.w4 36803954012821666 238342275867151470 259030326123627430 306043214228687978)))) (.seq (.seq (.seq (.w4 207242400705093794 238910697718744526 193168591806863522 109292076528113014) (.w4 191479192091564730 60448441607724114 106751182459046090 49752271990883734)) (.seq (.w4 155028216971593090 36070371420738694 77642305309806 210199146420833406) (.w4 184723586589729466 193449577061881194 191338385809411186 295662913694668098))) (.seq (.seq (.w4 222580892839776501 40040758368734330 151754860260038002 2466181096612062) (.w4 152778251138042582 204280866031337674 13589871620850662 221881672238432258)) (.seq (.w4 185852810630333086 291685207266893578 492750895776942 108438675014754154) (.seq (.w4 184583123897620286 308572838241309826 240734809053666590 255092541125235966) (.w4 104922213553480322 193726683923811290 206291615140746590 285346372228809629)))))) (.seq (.seq (.seq (.seq (.w4 103797314412020738 217515537242461838 918227638094854 1766715491549698) (.w4 112103308792501598 109147765700627490 42160354609135866 110408991522488334)) (.seq (.w4 203192491425468686 285211574635922445 239471040620465258 217515751996986806) (.w4 221880804408889442 203159097827467462 184441166691502586 193029469226732658))) (.seq (.seq (.w4 49611483094387746 50316909902236582 155028216971593106 189090163703354502) (.w4 310826527944547338 184723839754376354 282952735642422338 308574289952702866)) (.seq (.w4 111113241607181967 110972624185393154 69598104842863618 221876084295539318) (.w4 110127138538462022 112103313087599986 8801940798510398 155025678567151202)))) (.seq (.seq (.seq (.w4 493867731195014 202703321231335274 149258847573707110 251257789238809914) (.w4 6833866487434330 134479280776478954 233700786537962558 54678178585843422)) (.seq (.w4 192886635622238714 109288576205395310 55382312822707514 49611482964102054) (.w4 50737417253357398 2464428658722378 50174450148908042 191478083993146754))) (.seq (.seq (.w4 184866845052835134 120267508976490115 918223306430082 267197219096035850) (.w4 191479187800659314 193726683923811238 262264578129991006 310544975554614406)) (.seq (.w4 64394531830860866 52149172983896318 107319076047883610 224971398520179762) (.seq (.w4 201612639176032930 296185443899605062 191479192095235358 68189729092732454) (.w4 51441083196574682 192464427394598278 189090163773870390 255095990040994198))))))) (.seq (.seq (.seq (.seq (.seq (.w4 22025921587651202 37934424655332014 291681814190298474 206251221092466702) (.w4 310652114695166650 492751144029194 240737768119541610 130965529638246119)) (.seq (.w4 109423833420860782 310824453467608414 189227250541468346 259001456229816038) (.w4 352838040100734 6579673007718402 7951919371853053 296044998400082114))) (.seq (.seq (.w4 125330734191679866 23295488186457158 193590056901083778 52005244463944830) (.w4 70300065605946782 187113916263630230 233696267148825950 306457493756249882)) (.seq (.w4 211884285423190690 6551296270606542 93662488616437174 112246627553314198) (.w4 42159779255225410 302515246274642998 89862473588875114 111399595508174238)))) (.seq (.seq (.seq (.w4 155028229848110202 308572653653922950 186414150157669770 206256568239461562) (.w4 306598690792055247 50879026638423958 123219435676699474 112382185408367054)) (.seq (.w4 41309865184660606 309136947944691258 71496174339242 37509231444164618) (.w4 9790801277158450 22588910367479114 110267923348266250 192886365107328350))) (.seq (.seq (.w4 112666069767624050 193027106963137090 186834713290020234 89867180765811970) (.w4 121779222566740610 52855828447429270 33006615477551118 312792480462478494)) (.seq (.w4 189227250541470202 55382944017746982 241859496600241846 306599141724588014) (.seq (.w4 186692038662098318 280986309379331262 79449226360332590 60448896658507666) (.w4 112520843905140262 192461940601855706 184866694913660102 186695625134380398)))))) (.seq (.seq (.seq (.seq (.w4 109429506889815782 128283915278780627 257762559189910942 79131739282019506) (.w4 122514258057168278 12035402722252798 18788929290177938 208926062138425874)) (.seq (.w4 268741534810309270 122091384187328202 113506869679951198 309700340095459950) (.w4 42010666422835626 70375187874838 37789160267251722 185849705275269818))) (.seq (.seq (.w4 192464624990887142 193168089192404350 112666069691864442 193027106963137090) (.w4 189368065267406218 240731909872883430 260264911295285754 182721935352603270)) (.seq (.w4 50315496967577022 187119976308219610 51018994335192414 121952708117857738) (.seq (.w4 22871377360131146 112244488741391426 206260206074795358 310821485382667302) (.w4 240731575047099962 207839976648547614 42011353877912017 207804573096149002))))) (.seq (.seq (.seq (.w4 193168089192407686 189228899922679162 207843378276931302 121952759592589233) (.w4 306459760493169146 182749215881502142 310824453243340470 189227250541468346)) (.seq (.w4 274089983456417510 111818019818507694 37788026395105706 112246090678477498) (.w4 50316519236508154 89866996099385554 187116377193125214 206256563992470146))) (.seq (.seq (.w4 275746034826813902 309133425883024210 95777532365045762 50316858538921078) (.w4 227222528284362150 310963008922388738 187116377193125214 189228899924779586)) (.seq (.w4 107459297034213094 71145164796532314 82685046167511374 93664331191485830) (.seq (.w4 277891971148219798 111399595505550518 186412724214893682 107491729388803254) (.w4 114639070228974801 26671195031018714 113505727173435386 69567910))))))))
def a6 : List (Nat × Nat) := [(17,1262775918316568349182509834366),(14,784730515153745263587316278187775946789249748926491377675),(1465,507604382989726098144381968418),(46,10220072740266067959840),(2163,34065362015763632924866869096926642192),(678,181849849425513513595714734755899076890712657036396755947836784668),(485,2453363759703561380799586253905693257101180974),(2209,36224059343087693327048143254606594079),(1298,66465598755637528436804867830946562076),(564,410081011037726160591027643656599054156474168811733020),(1422,279058460683350524223907605158444065325072),(1476,18727641970743413353996565952174476798346322526224),(763,6295090336297390523299768280308901897922056339202856185374493736651849739),(530,2545997383434235564099960342301646870548996942869478950347492631859722611517216836457308018599803576721293328)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 245659139272155757 24699977026311930 27656039634896210 351858860296450) (.w4 37789173374454998 185849705275269818 192886365035633894 262273726440213618)) (.seq (.w4 240737394623976582 189368065339626674 310825084819543782 69321633557154799) (.w4 60589333472544150 107456562095528250 200207888504397798 192461854675501462))) (.seq (.seq (.w4 206258136015770822 18366303620145614 262264410771489410 185852754872702086) (.w4 192889362823185462 280986309292299394 52004462878204422 186414150157669574)) (.seq (.w4 207840380379534522 7951919371853053 243688926146920642 36803954968303890) (.w4 259031081822650378 123360126128955614 23295488186452634 193590056774867782)))) (.seq (.seq (.seq (.w4 112103308792501374 110409845963563414 89300352346038370 207802627489990546) (.w4 277887706259982006 493738876013686 187116128092626794 200199139746059614)) (.seq (.w4 206260206124733698 233696267024048770 23715858133224498 52849841126312146) (.w4 111396464563391886 304494594987594038 55389103090369198 192466995785696950))) (.seq (.seq (.w4 190068836370941366 493738876013686 187116128092626794 2050179197113606) (.w4 240737768282592826 108297524326539842 306456175163804674 79872053064309466)) (.seq (.w4 184866694837897474 186693967211730286 70300220314031362 187118971228194706) (.seq (.w4 95535055924041054 7951919353371901 193308573285946502 76211353616941231) (.w4 113786446172720318 115759107554477854 18088201117306030 262267670590849686)))))) (.seq (.seq (.seq (.seq (.w4 186834708950619270 1477943625458126 291681814057525882 190068857880381550) (.w4 493738876013686 187116128092626794 2049461937575174 240737768282592826)) (.seq (.w4 310825084820857410 115619259320402583 80855282858793282 207807712703745202) (.w4 112246627423159990 282952735406101666 184723827117725242 240740959441327466))) (.seq (.seq (.w4 241550007817409794 260858036429327470 77736864056334 112527900763424410) (.w4 210195439724862722 130965203238855354 122660492962896390 112103313087599742)) (.seq (.w4 186410138473668834 206256568239461562 241018856715917466 291681814021085798) (.w4 5568414462583362 193027106963131402 50316802519271094 37934424720613082)))) (.seq (.seq (.seq (.w4 304485996554420238 310824380356958906 127128290877969606 227230027502651642) (.w4 206256563942134962 304207381765233254 184866694727270558 277887706264704366)) (.seq (.w4 493738876013686 240740766006976362 187119976375719274 130226714684101982) (.w4 306741270851559030 227505562363568634 186834713351227050 193168965385786626))) (.seq (.seq (.w4 237785403516589438 5568414462574678 193027106963131402 277887706282133174) (.w4 493738876013686 240740766006976362 187119976375719274 75479762994402654)) (.seq (.w4 100138101027571530 111959891274697866 261279149313164290 312796435977013550) (.seq (.w4 184580675847922114 109288576129766774 193168965369926838 75931132796540286) (.w4 50035241657371046 194012406753331818 274376634890390918 262264402113400202))))))) (.seq (.seq (.seq (.seq (.seq (.w4 234401596307870854 277887706282136766 192881885457747062 192464225774408834) (.w4 241022232494019770 308575578251264158 206258136009867674 76211353616943911)) (.seq (.w4 285207915351969174 122515048339931138 121952759657471606 86907716412580294) (.w4 190067513562564810 185844572884770522 37937654655949414 3034491031847070))) (.seq (.seq (.w4 192467807588647322 308572653557716098 194012518417636638 186553238313312898) (.w4 304527034879775934 102254665238650793 306738470535233538 195135222800783786)) (.seq (.w4 125330034146482214 18366270254812282 3314686324441738 193449572758785086) (.w4 8799423871126642 1483634347547934 110409846246670494 50316356056326242)))) (.seq (.seq (.seq (.w4 93662316950658778 37934424720610586 192881159698710542 194012406750581890) (.w4 130965533788414594 206256564051845634 33252744109300410 32581748850236698)) (.seq (.w4 192741091995746306 217548393746732402 243688629729691437 89862499285406934) (.w4 310686034086824970 115060668564706518 109291698570989198 110408729549802526))) (.seq (.seq (.w4 64953076084318306 310822168527963542 217513205078889670 185845139989275258) (.w4 192889362823185462 262264578272990338 240731905655772294 115094375553376718)) (.seq (.w4 247210404232892957 12463364959081006 192886635526160578 262264410584585590) (.seq (.w4 264199831373157510 121530525889664842 164878982135087458 166567887831765594) (.w4 168819747776828050 170086432418108762 172479034146493170 163049699738194738)))))) (.seq (.seq (.seq (.seq (.w4 162486797019452274 161501677550113690 160798007287157686 159672137444561866) (.w4 158546263306212326 226521795891368802 180357056421368850 195138478508808202)) (.seq (.w4 108157075563417998 21463027468274810 110267923274728066 193449577053752414) (.w4 155308566631616858 173182210472482126 184723384624420034 192745906781884918))) (.seq (.seq (.w4 186834704655520718 184866694634475970 110418036633965934 88596664890361774) (.w4 192466995785697170 190068836370942490 194012406750579830 89866141308357738)) (.seq (.w4 12604733675115890 192458569039544346 185844418162786554 14152752611918902) (.w4 184866694798316906 52151302429447534 127725672597622270 186692193285644810)))) (.seq (.seq (.seq (.w4 79166948279129278 112246627423160210 115053551892239558 32862214302669226) (.w4 217510860010757314 262264578258969210 37934424795845766 42159779254179178)) (.seq (.w4 492626321801842 304776379311529834 181068070944052482 206256568231990742) (.w4 112106826480294586 269582978927329575 109147821529175422 193027106963128370))) (.seq (.seq (.w4 121395440405224943 243688926285860222 918227512138002 228354071738785730) (.w4 186834713245057074 1486975945220566 73785662311490 352967070122910)) (.seq (.w4 217510860088738726 185845139989275258 192889362823185462 184866694634476674) (.seq (.w4 108444009374487918 64394531653518814 111395313517397522 89864195759345974) (.w4 241859496753202654 269627199979981526 0 0))))))))
def a7 : List (Nat × Nat) := [(14,2430955470155492535323382618873656341029945360),(43,693329843489505342131131326486),(2163,507604382325580251748595154972),(1545,296747494077727150088409423864829653000218),(1333,2832363084217096020801668481669920931854769308126596440096),(817,507613450523669018221897916450),(152,12981638381948247314777432593432530849325435174481543388909077825222083542107382361427101349355943440121323549),(2032,1427413769444483867926036782543790083108233245),(73,4158324820849109575942139730796578),(87,1557118768369528054371736814886492433378841676686264006271483532009501),(1731,544516923444261404128339280651429795209289),(1915,181849849425526236241800336384828596172352172201528767940649893934)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 243690841841274401 52847302709152818 112100718767309094 181064480512090338) (.w4 306324444325811670 22025921587650966 55389103090369198 68190038338635726)) (.seq (.w4 51445425620452758 112243947403937158 310824663821522118 352967070126966) (.w4 217510860088738726 185845139989275258 192889362823185462 262264578272990338))) (.seq (.seq (.w4 304485987880735878 115060243464131842 918094420677495 302553780701828938) (.w4 85506405858346801 81003656848279854 18515709346253490 115619121882008770)) (.seq (.w4 115058246401592538 79166819390789670 277887706272827798 293517508913204342) (.w4 37930039726118050 282952735372148894 14144386299011586 186834790658804766)))) (.seq (.seq (.seq (.w4 240734809065985210 192464157009715842 112103300202304642 310863344294895842) (.w4 279293650970680777 26812087161392214 249465090245073990 42151721733003206)) (.seq (.w4 492591946727538 32863197951234086 102533065049310122 242991178638236242) (.w4 92677425174613246 292666409583184998 138841666366674922 193590293030309914))) (.seq (.seq (.w4 187116196812362874 91551847323079798 155168992980960662 155028216970941506) (.w4 108156829648917638 211185707851446 184442120145536166 22591727873103218)) (.seq (.w4 21180994165047371 146157112193786450 81139562506951510 138982725827895534) (.seq (.w4 111399599903674126 62700395922134174 155168992980960662 184863422040446318) (.w4 108438314255715390 190247511429026930 146863716162277241 184864581672309050)))))) (.seq (.seq (.seq (.seq (.w4 42011473877696803 112383220437811686 285912453366094214 193586002308827394) (.w4 184019877579527538 50316355866658342 182470889034548626 184863422040446318)) (.seq (.w4 261983480089381370 136026912211272554 281412263971327078 135742916182087658) (.w4 89861197897076466 187116196804367646 50315565578130542 193026200661198226))) (.seq (.seq (.w4 110273463710324062 184158312787673730 134586029133075522 21568332609160982) (.w4 30752414683168770 211637363258758994 20591446754791481 211220069425394)) (.seq (.w4 254387393242799294 30757598710271938 190916220749284474 200908741163550626) (.w4 72130430375106518 142787233860617670 223005854017195886 184301446969103714)))) (.seq (.seq (.seq (.w4 60448862396421234 50174450148902646 193726675333614010 192464406043496762) (.w4 110271131570868534 21014122863858974 70478285971698 110269052830155938)) (.seq (.w4 139128222224646247 134624622589936423 42157975300545338 111683101927997454) (.w4 28365095947274698 187116196812625266 50174450131994150 193027033848944002))) (.seq (.seq (.w4 190212357096150366 73683553999487266 59322945316132686 296466326071350774) (.w4 52004703193337910 135604811443544302 192605057696209090 60448862399304898)) (.seq (.w4 193726683923811238 192464406043496762 190242211441611062 192603494374903785) (.seq (.w4 193726683923810038 192464406043496762 250414833181331766 186978873849749630) (.w4 50174450101064902 184863422040446338 134619550380630319 10209272787706158))))))) (.seq (.seq (.seq (.seq (.seq (.w4 184864581672309050 226942608270726431 28640081162077086 192605787795686562) (.w4 184160615067882866 223004441016602938 292985907967628638 290131326573814353)) (.seq (.w4 211603273264635074 200909690491310082 111398178334379110 184019886162252994) (.w4 50174450107877002 193726692514007570 155170698180630722 110273463745713218))) (.seq (.seq (.w4 138982408010929502 190212593284088462 308576428930172546 82830469516533999) (.w4 214701964340826114 296613196816261490 249601511217496718 192606058316238702)) (.seq (.w4 60452367089865922 50174450107877002 193726692514007570 192464406043496762) (.w4 58622968720462134 110277239131676898 214132099309150447 259036278733078602)))) (.seq (.seq (.seq (.w4 110133516552178790 184160670893544798 184864581672309050 283947076334945451) (.w4 60452457358101770 155168992980960662 155028216970941506 211607563937223814)) (.seq (.w4 301251396560820986 186976245323729354 50316446019556550 155028216971593106) (.w4 56229017398383750 21181445144645326 70383796690794 112526448829465774))) (.seq (.seq (.w4 82826848944981718 144473489515282502 289995433942522858 79170453041124730) (.w4 50174450148902646 193027033848944002 110273463710324062 186971035600618126)) (.seq (.w4 296183833274818798 26924895789195906 223702862700676350 42151721973389778) (.seq (.w4 492591946736146 32863197917419390 259035402658317226 111677999657196390) (.w4 138421893524948430 184442386487250802 184019886169462130 193726683923809974)))))) (.seq (.seq (.seq (.seq (.w4 192464406043496762 292945784410935606 190215767329932458 308576428930172546) (.w4 52284064972841011 259735258860552322 289992934152281962 193590056945123982)) (.seq (.w4 42015708879066234 296183833274818798 292985972535140994 135320475927511809) (.w4 223711130756383302 289708268172417970 2885288201749266 33003943894646794))) (.seq (.seq (.w4 23013987488963778 135744848845019114 193168110768033522 91555356311491962) (.w4 193726683923810962 192464406043496762 296605538928759094 310827781846013214)) (.seq (.w4 142892676275053122 191477495540160334 292667015292065082 186978804962762886) (.seq (.w4 50174450147202206 193027033848944002 190212357096150366 308576428930172546) (.w4 251712406179979503 144186551159430338 202592887971971074 183879432148686790))))) (.seq (.seq (.seq (.w4 155028216998859890 23438669603345542 4858748328773247 33002956055445662) (.w4 111682784310922242 193168093495629154 133210397317569435 282820871298680806)) (.seq (.w4 143343650997338614 57316625433562990 28081511993116810 206954929770532554) (.w4 33004068711767234 144186838868230934 195984634338020378 248619325339409066))) (.seq (.seq (.w4 23434576506063106 184305157891230834 79166681968743538 58055745149273846) (.w4 50597895216366982 182470889034548634 155028216998860142 82544471912289414)) (.seq (.w4 192608738378977258 52292397483460223 63404023195961594 223002688629444586) (.seq (.w4 50174450113910114 193027033848944002 190212357096150366 308576428930172546) (.w4 247352708212695278 143455733537901814 248616164131935870 231578486))))))))
def a8 : List (Nat × Nat) := [(2208,61963425576853058074779682),(416,279063445633135680921099687468874902781980),(18,174245343343047671268675121026060972589066),(72,7121168371708835643420),(1503,2596462900192240195341877770534950),(1999,84743355942827738421180068953565282339),(25,174245675650046617799948588858877820403722),(201,8113565542889236063794227824582686),(1782,510089632833771221079243907102),(2123,281787865192835230657243909869887453249566),(1351,279063611786677248228196945662386435768348),(2107,4158295100011153422324492381962268),(415,4178683982734569687584882360041500),(2106,37818719026714027976652774855567580503556887961616),(1766,3454711191296060911133640725435902220623300290871788947988704258646913742956737188740201707610122)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 183879432148687769 23434726865441858 193163076982184859 300549292806870394) (.w4 19351857794059982 211121283342186 112380145063625902 146862375935478662)) (.seq (.w4 191621763489404542 248619346805200194 193449572863115930 183882945356960962) (.w4 104922213544301682 74240556310136566 155168992980436358 192464406163035202))) (.seq (.seq (.w4 296502064576663862 139266786370061517 107601306938444934 36803916249762694) (.w4 81138085018928302 492591946734162 32863198086107002 138704699850163114)) (.seq (.w4 247628325977262642 138559611569379306 184582844808761202 187116196812625270) (.w4 104922213659513962 155168992980960662 155028216970941506 296183833274815622)))) (.seq (.seq (.seq (.w4 58485478342599298 109002617128132843 290132215802561050 41309792394739850) (.w4 135319200479779654 282812826845381598 242983396057220270 32867935165284362)) (.seq (.w4 92683541188248490 52990638712753254 212731287118350634 134619550215900930) (.w4 184442386396553450 186975656892503166 184160627877549254 50315565578127914))) (.seq (.seq (.w4 182470889034548626 184863422040446318 310827781846013214 190243684719469122) (.w4 247390513764437965 221879056608861101 191197717117079518 186971688393185258)) (.seq (.w4 138564477767293815 187118039302999902 52990638695422839 212726876227832106) (.seq (.w4 134619550233595650 296606041444916086 187119529631483522 86344560369798274) (.w4 108019224276305590 50174450148902646 310824311602353538 184863422040446318)))))) (.seq (.seq (.seq (.seq (.w4 144192014565410435 218080943918224842 60452367089866082 239325630150937562) (.w4 49892966564432990 193027033848944002 268919797458867550 309130539565122149)) (.seq (.w4 246224696230478970 280989304206726734 64246743027092022 186973152847660486) (.w4 184019886162252906 90706842447709878 155168992981222814 223001915585664066))) (.seq (.seq (.w4 135606211614283102 5532153047749986 3175228741189646 308575148863193498) (.w4 296187922041341570 254391631525814914 187962137903695510 72134222747997402)) (.seq (.w4 186973152847660834 50315496827062190 49752271996388754 155028216971593090) (.w4 54854031742145670 282959834952171677 117164399311388762 267339064798938646)))) (.seq (.seq (.seq (.w4 296187922041343758 50174450099102274 310824311602353538 184863422040446318) (.w4 268917521036413986 245238644737907393 5560417349340282 111683101927997454)) (.seq (.w4 135466324585679306 296187947856236570 88603665809740994 155168992980960662) (.w4 192464406163035202 268880760528900406 33004231696227131 111678626782583250))) (.seq (.seq (.w4 193168076336078878 89862473479427450 71818547856563 41729741224218618) (.w4 232576406962637074 107315618476791918 222579514170739834 146862375935483698)) (.seq (.w4 42297450142176870 108439821828030538 183882945432196466 104922213544301682) (.seq (.w4 193726683923809930 193030950884544826 109288301291836766 245243279096874626) (.w4 242005164824955962 42152000928815562 33003943894646794 210760962363563202))))))) (.seq (.seq (.seq (.seq (.seq (.w4 184442351960004198 186975656892503166 310824311602356802 268880760528901486) (.w4 191332690816177767 47640298228389186 210092296169391266 261982853935339677)) (.seq (.w4 31456059174748790 54821733613640138 191197721366828878 308570364332410034) (.w4 106752586987017330 155168992980960662 192464406163035202 110269611152445750))) (.seq (.seq (.w4 245276414895267290 291541274126910209 184304406377862554 50316557803918494) (.w4 27659647548720530 111683101927866378 155168786955048938 194610403642643522)) (.seq (.w4 44971565335255745 232575754266543366 5560348452520982 33003943894646794) (.w4 192465088877370562 308572649263273330 310824311602353310 233097847166408046)))) (.seq (.seq (.seq (.w4 23010676119641302 117449795767304602 245236454469211458 50316854272530022) (.w4 182470889034548626 155028216970945154 201790579519067270 214563614858743009)) (.seq (.w4 111823319730949886 36803916425927082 492591951840430 111683101927998374) (.w4 201751332251441130 193167835789073882 308572653552211322 193726683923810774))) (.seq (.seq (.w4 193030950884544826 58622805483918686 43981309097319899 32863077692932106) (.w4 259031747615590702 111677999725355626 60452371384964450 155168992980960662)) (.seq (.w4 155028216970941506 110129264393786502 112105726940717675 79166681968746722) (.seq (.w4 193726683923811326 155029148986181410 19038042940445830 184858779020230722) (.w4 184160572109296762 211043767604579386 2322183620986150 309977614624293678)))))) (.seq (.seq (.seq (.seq (.w4 308570381445956694 184864581672309050 296186461672246306 52005811470012394) (.w4 310018988089347854 36803916434708905 184444383407570954 108024265461175422)) (.seq (.w4 146023719103302758 58900483852536962 155168992980960662 155028216970941506) (.w4 143342920845563014 135602530731367898 310827781970792466 30892722679874855))) (.seq (.seq (.w4 109005645055067362 259029166498972582 144188964962112970 275924244916278554) (.w4 46382462211524858 184301451208754978 106751229670397042 50879477567784342)) (.seq (.w4 49892966564431266 193027033848944002 155028216998856322 135609608923845766) (.seq (.w4 192607458638761962 144188952232756519 191058680257650214 283659103059248146) (.w4 112381055643356262 34835962295026202 275635631788068918 193585130544241478))))) (.seq (.seq (.seq (.w4 184160627952784506 144755312231647182 268883346053341410 90286519901293058) (.w4 275497033209547906 193726683923809770 192464406043496762 5562466004308278)) (.seq (.w4 282952735410029046 310820158333583770 36064560192492898 32863279420605462) (.w4 111677720544481338 275924244916280998 14426170362496462 143342547190750870))) (.seq (.seq (.w4 192606058324758286 112103308792499294 53271284743086306 155168992980960662) (.w4 192464406163035202 58620499114266934 109425215084404186 2323291795293186)) (.seq (.w4 33003943894646794 243554128519042314 111677999611579514 215407331164227038) (.seq (.w4 193166628968667038 186978792143132022 50316377300079814 182470889034548626) (.w4 155028216970945154 226858118 0 0))))))))
def a9 : List (Nat × Nat) := [(1439,2596457948432083053820778039820324),(416,507604382325580251748595122204),(389,279063612009825852595593951235055475327004),(1650,154147008050842878377844862),(1492,2596462900192240145801731509575694),(1910,507604382325580251748595261468),(767,179609236452285803202077312803200937701723957329928265),(16,10668894107375469173943694245724176),(247,316950130963759951331146850332),(329,510093259611153526316513959964),(1730,85576633117966544301843234355096316681909439752188374461742022672)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 108446440539620993 243582995004590586 33003815045627969 143485299150884838) (.w4 289289315456457574 64253434650763198 186971340497295102 50316355825239590)) (.seq (.w4 182470889034548626 155028216970945154 89864195837596806 27655742396138790) (.w4 28641021666590730 259028410448413606 97464118869302126 215407330961327582))) (.seq (.seq (.w4 135463975163860894 187116196908309258 89300081869132918 155168992980960662) (.w4 192464406163035202 268880760528900406 142609693633874426 182470888989204834)) (.seq (.w4 142324937431127406 136029102746444130 50174450101061062 193027033848944002) (.w4 89866527898801502 213430984737722139 71425888361448906 135745432960571294)))) (.seq (.seq (.seq (.w4 89868318882467594 55382312818516194 193726683923810254 193030950884544826) (.w4 268884613086778718 42157411708273958 111683832074141710 145033553216078234)) (.seq (.w4 182470889129973086 27060934468113774 116883358133716194 112520861146880894) (.w4 42151721952286662 32862218563683466 111683101929702314 192886605651843050))) (.seq (.seq (.w4 184160670893937862 193726683923810506 192464406043496762 136030988202610998) (.w4 310820531929815818 222548711704699458 214135518200793654 282952735410029718)) (.seq (.w4 247631194924843674 104923235870381426 155168992980960662 155028216970941506) (.seq (.w4 46380434980672646 186979170285323906 34833814910045979 215407361063583758) (.w4 136026925275614434 155172497801680222 184864581791847490 136065399351608962)))))) (.seq (.seq (.seq (.seq (.w4 102528361958805541 142641015936188826 112103308792503366 50174450138161378) (.w4 268880760501114242 212727404572777226 32862214302667974 192465088877370562)) (.seq (.w4 182470889028257062 239224187451286146 69181140880133365 155168992980960662) (.w4 155028216970941506 27374254572147846 27414245993546502 27377811871309781))) (.seq (.seq (.w4 111957056397582410 283938323274990594 5559974785391246 32862218563682386) (.w4 111683101929702314 193168694811363786 187116196736865654 50174450134747054)) (.seq (.w4 310824311602353538 184863422040446318 243547639041033858 12174627262926618) (.w4 27656039629390182 12634610701374834 33285530584417205 34137497474105626)))) (.seq (.seq (.seq (.w4 352846836990950 2894316467716454 282960646700991386 14432063117660238) (.w4 117449795778451278 189086650496782362 104922213763848846 155168992980960662)) (.seq (.w4 192464406163035202 268880760528900406 12568121333062410 2886121670115338) (.w4 135319110327278806 212451873808125718 305192784899676706 239187504081735422))) (.seq (.seq (.w4 268880386921402138 155168786955044482 184864581791847490 105910769178281603) (.w4 82831259754371734 262827369161232442 250868814376272514 184160614992647522)) (.seq (.w4 50316909910758510 50455933700605330 87612486190697482 155168992980698510) (.seq (.w4 155028216970941506 33151676901594246 27937510278109610 28507242009657350) (.w4 266913046868198246 40325746578492394 184301352555584814 296187922041345138))))))) (.seq (.seq (.seq (.seq (.seq (.w4 493867780738174 197498027027013482 43844127952668898 200909329590191346) (.w4 262126980126802866 71363060243650 40603841313440782 245660719999160298)) (.seq (.w4 32441238793167222 109283091615645710 192603670411021018 193168089199873118) (.w4 186978792143132022 58901054968767042 87610617703893978 155168992980698510))) (.seq (.seq (.w4 192464406163035202 58620494819299638 111255808710970075 40328070149508990) (.w4 183876893664156974 50174450148906098 90706859628104310 155168992981222814)) (.seq (.w4 155028216970941506 112525542733059206 36099502951927679 11086498329466226) (.w4 187118528929668045 493867780735602 215402134225617834 182470889028261214)))) (.seq (.seq (.seq (.w4 43245853003158894 103797344508513414 144052140326459746 193449577166082082) (.w4 50316909917446370 50737417270527378 193726692514007570 43423435950592310)) (.seq (.w4 231164737005486082 259028350193173526 155168954480135270 43458341149021250) (.w4 182049956510110781 181768017639576634 180501350165058598 178671715570226170))) (.seq (.seq (.w4 176982805578585030 174590199555232662 78044982544110558 174304704405113226) (.w4 171775368181125954 169523491056063234 167975335754404550 166004946469458586)) (.seq (.w4 164175307579527778 162767881154662962 161078988343546378 159390082647134682) (.seq (.w4 156997472328421790 111117008173470054 19497062175412554 108158402676327926) (.w4 112382279651887566 227784314461952170 35262190557922434 108301755762678186)))))) (.seq (.seq (.seq (.seq (.w4 11051309692688922 245662480791968486 42152000938123638 32440603119256714) (.w4 33003943894646794 172195007903767746 212731287258338254 97748102160910842)) (.seq (.w4 193587814878745630 193168089199875194 155308566666614134 296185465330013518) (.w4 177968187049055034 308570381512414406 156153863467897962 89300640123788454))) (.seq (.seq (.w4 94648737662043542 155168992980436358 192464406163035202 58620494819299638) (.w4 107321746363485242 262827369162021898 184160615066960514 193027033848943726)) (.seq (.w4 192603700429788294 37091095143817791 20195831727063966 29204220704916014) (.w4 252556723745394766 308432977019607294 308570364290074390 106751075158660202)))) (.seq (.seq (.seq (.w4 155168992980960662 155028216970941506 110130393964942470 296186470385915198) (.w4 192608738394968110 84515445230969407 232293493242665582 40325772316843018)) (.seq (.w4 193449572831795666 191195187374527594 192603700336596290 223112125569240190) (.w4 33429635524003038 187532705588249502 36106057072186574 40606229314475758))) (.seq (.seq (.w4 245660719995361442 32441238793167222 109283091615645710 189085241704915518) (.w4 192886605599151350 296185465365271922 104921487811486274 50316909902891614)) (.seq (.w4 182470889034548626 155028216970945154 144155138842498182 40329349939135338) (.seq (.w4 11051309767003290 4011690614792434 33003943894646794 112663780473904322) (.w4 223004166140269634 144754148357379422 264133322653769954 0))))))))
def a10 : List (Nat × Nat) := [(194,94907539591527852409118746),(89,713262748213646962309657966046251332132879),(416,61963425576853058074779676),(78,12987084341976450539549),(1109,507604382952832609996962865197),(1876,10684641458125586219607855766968024216742716056495302016597252952352333840)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 261392761007185233 40321919870501858 235949794476494906 95920434582851586) (.w4 200909243766216126 138980217764517846 186975635409669214 50037792951575106)) (.seq (.w4 62700348570535306 50597895216891286 182470889034548634 108440023733310830) (.w4 184863422040447170 52152278329133058 192608738394968026 45113173860781118))) (.seq (.seq (.w4 259035724755698662 212100548591938 244110288130473986 301396592171753690) (.w4 32440079149892782 264094328806506510 193168084897174662 185708684597335418)) (.seq (.w4 108440023733314178 212103984681302 244110051907280814 212337958299700254) (.w4 32863305190409237 111676436349256682 249181828616227966 237923203158843610)))) (.seq (.seq (.seq (.w4 2886336172590254 14148518037225486 264098271556607630 223002967805855178) (.w4 193168089192142178 296185465365402998 50315763236414018 182470889034548626)) (.seq (.w4 155028216970945154 156151552657134726 142639035964890451 52712551565725546) (.w4 133106703836319698 301953872790884197 30752092797210310 40321399954672706))) (.seq (.seq (.w4 109423842001756654 111957722333518250 232569036766781658 22026634590094358) (.w4 32862218563682418 215402134225617834 296187947856238494 185712532774917314)) (.seq (.w4 55382312815629426 193726683923810038 193030950884544826 58622805483918686) (.seq (.w4 110275881777957898 35115380089455479 33425499470503546 36662117864244126) (.w4 232577729903264782 39900364572138090 282952735400984658 189085241595593106)))))) (.seq (.seq (.seq (.seq (.w4 193168084897170294 185712532876498298 193726683923809830 193030950884544826) (.w4 109147563803481438 264098662265980546 212727688139539319 187114916861516870)) (.seq (.w4 193726683923810794 192464406043496762 250411414387364150 111964190459502982) (.w4 32862214302662970 215401416828853442 296186281255442334 89299626605352130))) (.seq (.seq (.w4 155168992980960662 192464406163035202 156150032356282678 305017559726103890) (.w4 296186470444769102 50174450132653250 310824311602353538 184863422040446318)) (.seq (.w4 264096639289986078 36776275002852214 111816937588457482 293229965244701890) (.w4 186975382032816106 50174450131997894 310824311602353538 184863422040446318)))) (.seq (.seq (.seq (.w4 14145069160927574 41280218152898410 212305853681566370 221879120827587342) (.w4 237925329304752094 2885855135335598 138837964170264590 108443000289952630)) (.seq (.w4 296187947856237690 55385869164547202 51441083196573898 155168992980436358) (.w4 192464406163035202 156185216728371510 295904969487883453 1900581273010182))) (.seq (.seq (.w4 112526869919368210 146164568232624262 23017406413213550 193168110719671218) (.w4 184305157891233146 50316909991236766 50455933700605330 239333137841723586)) (.seq (.w4 49892966564432990 193027033848944002 5564772373960030 282952735410029678) (.seq (.w4 192608738358657442 31842001750135126 41167152054600406 259169422898562318) (.w4 111676247235038362 113223599317091283 283804457672314882 143623493809410106))))))) (.seq (.seq (.seq (.seq (.seq (.w4 195838270277623310 259030755574486606 32581748653229338 70375212254094) (.w4 184584665632801810 184160627946886338 50174450148902830 223000098682112630)) (.seq (.w4 50034850831211154 182470889034548618 184863422040446318 82543527191053366) (.w4 296186461751152494 141934472251378754 492725354037918 308568732086640490))) (.seq (.seq (.w4 310824620840914178 213289753361548175 184439878159375074 155028216998857490) (.w4 108297648912569478 200910369127074818 295906674667887330 142782513440821302)) (.seq (.w4 82545906344067742 193449585601355622 69173989548954782 88595874662516686) (.w4 90151400185075906 50316407412954482 182470889034548626 184863422040446318)))) (.seq (.seq (.seq (.w4 5562530544028802 282952735410029678 58621929275326882 192608738253934570) (.w4 1900671461524367 146129110232012158 200909574558385374 33433058475705318)) (.seq (.w4 244110288096396190 296186461825337294 4719080314315126 50315277833936534) (.w4 182470889034548626 184863422040446318 5560108151803866 117164408143413262))) (.seq (.seq (.w4 310828159803134294 113230788201518434 249182361208558826 144191687894173562) (.w4 40611005510779882 200059059208916930 295903509247624342 142780344660332598)) (.seq (.w4 32021113899523738 42160075439280106 32440160754271370 117164408143413262) (.seq (.w4 192606058324756994 193449572766649438 187116196908305522 49756369630334082) (.w4 104921942969484674 50316407391061482 182470889034548626 155028216970945154)))))) (.seq (.seq (.seq (.seq (.w4 4754655552803974 359456584703897 259027362380973230 215399174855925610) (.w4 296187917746638078 184864581672309050 102810794753433499 30759913750595206)) (.seq (.w4 284087676202978394 40328903472127298 36803190464127470 351966147970222) (.w4 259028354518417422 187116982812085350 50316068177515634 182470889034548626))) (.seq (.seq (.w4 184863422040446318 156148387476737086 186979170285323906 252556259876177019) (.w4 42157704845266046 139119456326844430 193452364353309962 50316910107104450)) (.seq (.w4 182470889034548626 155028216970945154 4719471180715142 244116357020426139) (.w4 352558867222486 259027362380980070 215399174855925610 192462941526887678)))) (.seq (.seq (.seq (.w4 155172497801683170 184864581791847490 284641714225481346 116883353835179991) (.w4 52994839283571450 184160628018056438 50174450132650538 193027033848944002)) (.seq (.w4 88177678038537566 259028350193173266 23441421693193318 46937376367116706) (.w4 156157660274822270 42156588119564186 111965998538883086 32862214302662970))) (.seq (.seq (.w4 192465088877370562 182470889028255878 58622805519311490 52990638890850843) (.w4 263534509885294890 193726683923810254 192464406043496762 26638133592527158)) (.seq (.w4 237076669348908058 184300085494358110 212727404617602206 186976326831510726) (.seq (.w4 91412325163765711 143067072395026390 91555356311490398 155028255492605334) (.w4 27660626818959818 111683101927866378 155168786955048938 128947266))))))))
def a11 : List (Nat × Nat) := [(1508,2596457948735200015496414549483532),(1109,61963425653421949462519881),(1720,67146347734814253419450522846544190027828789417935511382211747829771844836753213535649832),(1958,673482906870045944367661948945),(33,62267243604877139442933833),(2022,507604382325580251748595261470),(1013,507613450523669018221897916446),(1670,4908850728466029822846983406460958),(829,21468113704489296317286538042726697436084768587792),(1011,13529020345733795376556233558218435113855919735060891638605321996798885923),(983,99564175199366002774333094589810152106511752668385999376537927684)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 138456145788866397 139403001263628037 46658821878127138 111822039899112758) (.w4 14714517352947930 111965998727105782 42151721757770042 32862218563683438)) (.seq (.w4 215402134225617834 186975656892503966 70304042930214086 50174450138155562) (.w4 310824311602353538 184863422040446318 284641714225481346 259174902212169686))) (.seq (.seq (.w4 71363060243650 184584665639748622 143913292524848355 65658515880477910) (.w4 69457234058346506 112526058012476438 200061279677650958 210333518799900750)) (.seq (.w4 142077795374536450 23433511222841310 282821180525710402 4011188106495150) (.w4 252562057885844378 293086268400928226 191476937264271218 142644619367093566)))) (.seq (.seq (.seq (.w4 193168110674583450 185712532774917498 79166982616450990 106751298380303270) (.w4 49752692897678742 49892966535595394 310824311602353538 184863422040446318)) (.seq (.w4 4719471180712990 94794328479932315 237075265071287274 117026810122275962) (.w4 193165568099031506 104925417706558842 50174450112989842 186976326871881090))) (.seq (.seq (.w4 182470889052244426 192464225657099630 192602686678407635 295906673527199082) (.w4 111823031969585990 11054947547022314 259028350193173526 193168076336073830)) (.seq (.w4 308572649358955898 310824311602353310 4719471298286958 42152125487579294) (.seq (.w4 284642002106384398 32588632583145090 217510902838657026 193308835131491330) (.w4 44578872180149362 44402804277714177 36105803832820750 41453295720931546)))))) (.seq (.seq (.seq (.seq (.w4 252554662042606198 142925389801391346 117452789420726434 189086654791749658) (.w4 40885526990625194 493571204383854 284644905253937002 106751173916819590)) (.seq (.w4 193726683923810506 310824311630795066 184583089633168514 193449577061881198) (.w4 296185465357406518 137150269671645763 246616750655872122 52011642941180414))) (.seq (.seq (.w4 310826270094331714 98729059639692310 50315170372060854 196259958713548802) (.w4 218078650471617990 223001949945009410 108443876361704798 111259840665455654)) (.seq (.w4 234829199024001118 48626273395609862 95633870256409758 273102631696273658) (.w4 37788026381210818 130540151619916962 155029149074920802 184723839898293382)))) (.seq (.seq (.seq (.w4 88316177892673155 151934852581232902 108299286419935490 108860458200531902) (.w4 260299656231453746 112241065407744470 200904351617713558 137151429276409426)) (.seq (.w4 111399599838400126 186975639704769658 192465320881364254 109426706640736566) (.w4 113654663718175734 152461103303041602 111399599824379018 184863422040447170))) (.seq (.seq (.w4 200905292462330095 192464156909836482 90004542496346455 192606968866736154) (.w4 305475483872821383 233696254315304290 72975134531192262 48210305798836514)) (.seq (.w4 155025743069381990 282991214270157958 152352976397471537 90004542324772659) (.seq (.w4 95779519856478234 154041783154969142 8057392061288726 85219983128729138) (.w4 261138579362481050 26673144946171098 48344265942179958 192745623332525410))))))) (.seq (.seq (.seq (.seq (.seq (.w4 17806760738887030 27658238652255270 24700582405408082 192886399330615310) (.w4 184866694635656322 24738039057290606 252839104996512037 282961784994333374)) (.seq (.w4 101542555363778458 55383403657889206 6403811284814230 76340943062406) (.w4 213577473166218830 186975631185353258 108442965863504066 308570411684138022))) (.seq (.seq (.w4 262264853083791586 218179046343120006 187113890492783978 184863422040447170) (.w4 77759831208396115 51863467492967942 47924144965355938 48206599236290866)) (.seq (.w4 184863421964944742 188943387495178466 192603257955092506 280983922418425051) (.w4 52010432726899754 131241502609312254 236510103121761530 17812709137126754)))) (.seq (.seq (.seq (.w4 109429287916084510 27655657369010879 111114731695444150 185848468412367922) (.w4 10066125667240870 265082171067927670 200907401130085026 296890406900276818)) (.seq (.w4 192607080513736506 262270015593845890 155028216998860142 282496065560843398) (.w4 95773671388285706 154460980546046210 27273594376621902 141379051291090737))) (.seq (.seq (.w4 27237469509455606 106751096475946006 15131124784367242 76345238029702) (.w4 213577473166218830 186975631185353258 184863422040447170 129240169169751050)) (.seq (.w4 76353916496976346 85645846398700622 49754664321615598 60730062578582950) (.seq (.w4 280985202338105650 131523192342644166 186553242499878306 24285186226984186) (.w4 48492046956170342 109424151008445806 308570411680994658 17808023362672834)))))) (.seq (.seq (.seq (.seq (.w4 24740504298265886 72411535925252317 236514015765529094 69174062696832286) (.w4 108869932865227430 260434724363108778 50174450105781258 193726666743416378)) (.seq (.w4 223002735983527686 192462499080245558 296187921929539706 81560486302489155) (.w4 48488739953117750 200905691867710826 14993071654249090 108447651599418046))) (.seq (.seq (.w4 15133465682708230 60453556866842626 56085420312300454 130539932518253958) (.w4 155028217067017570 28648863451681926 112246236675771482 111681714809938406)) (.seq (.w4 36244582722642414 193308835130836314 308570411579280498 260434724383038586) (.seq (.w4 50174450107881666 296187922028107138 305370806942897502 259598309573599177) (.w4 110411950526628714 98026832645918982 190494012421644230 91979677516109082))))) (.seq (.seq (.seq (.w4 297031144387316394 184582844549243366 187116377200596098 193029469238267038) (.w4 52010329584113858 98730051860893498 50879477567784342 192462499088500130)) (.seq (.w4 90011109410672950 305374204297023738 288870238293924337 216954588659389738) (.w4 148410617148282370 111398388599038438 223007967120659578 55382312771984506))) (.seq (.seq (.w4 50174450141432278 94225262476199350 130539932519302566 155028217067017570) (.w4 241999216391722118 237495067820499438 48493125114728670 90714796964644202)) (.seq (.w4 71912817230862 63267413280753050 192607080513736506 193308835270562938) (.seq (.w4 113651227986824306 223004441090925122 310859568988755294 26951974300353345) (.w4 184578154670129910 18231391174202498 29384841413991710 0))))))))
def a12 : List (Nat × Nat) := [(312,296747494179166437925577468177231751938077),(288,13503584176538449944622),(316,36224059348039452893790271204873199645),(2192,7563894723736945565769),(1752,1228113899115955196763538202769),(2128,191581949209152887937823790769412893379410663563313180),(416,1336490277863378469849388523803255771430683260474961969166),(1083,407111698871988265221527610457434751736744004144283676),(1109,42540468419370363481050239756676513865),(33,371174467796058664249317753457245252661161788951101513),(2022,2854842509651820688480367116939649918666612766),(2010,13915268793735337323799960455833934091678717826008413874508087883865858076),(972,6110724084054075686267850263429733578625728540),(230,10060709061557904985397703839195248),(39,46405531807351702067890207431727025488468598226972),(340,5530933300753352536347326686340436551879491657),(1846,154166228334535736002173615494190410287276194022563913),(193,1712126120622631985474129352923159721605186755941755171603606892298268),(1855,862807983693114929853946982990574731835423610777204130287646943723548),(175,18819119627545292795371052805350414147783233880092),(2208,2297255818894287361349060827177359751967391772),(208,236487956950816251422870422791539159171494038787555354)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 252839444334055245 297030646038987586 108860458243785490 260299656231453746) (.w4 98728917979958086 15130188448204326 195697013055229046 273107747097477122)) (.seq (.w4 260443408992376758 186975639704769890 192465320881364254 310822052477210934) (.w4 113654663707823142 131493141683446338 90003211068841178 131241502609313298))) (.seq (.seq (.w4 308572571953078594 299595682205082242 148978429217804109 281690353489646946) (.w4 82832603193123402 295487782233247562 196401009787734458 50315179124659658)) (.seq (.w4 261139940845623350 111399599875233154 86596710268342582 80855540566525350) (.w4 126742133532985650 48492034166033826 24708571089667438 113654560784976934)))) (.seq (.seq (.seq (.w4 201290547850191426 282961505766411354 152491295632458542 252839607499951950) (.w4 200911451422264438 36243320182606950 192600736757646682 296185465365271922)) (.seq (.w4 71483575569566 55382836837948650 51441083196573366 90706825267317574) (.w4 87616390140069278 192464427394860430 152529894589008990 228777031568399109))) (.seq (.seq (.w4 24421345161838750 136868145900749566 192600839864525050 104921642308929942) (.w4 193726683923809930 184863422068889166 30760062949234014 230042917414702166)) (.seq (.w4 24422148390719306 185845006572258066 283099103748361334 36243315828395110) (.seq (.w4 184442356185367902 193168089192404094 113654560710006134 71483320508994) (.w4 50316287257156842 155028216971593106 184866694642864366 5603800620406126)))))) (.seq (.seq (.seq (.seq (.w4 241999217285341677 193308835270562938 263816627825904754 200911451434062118) (.w4 152489238341291110 71904227296270 192605165079299474 192465320988970142)) (.seq (.w4 17804046333186358 152530143724903710 253687897709282993 63263088248163994) (.w4 131241502609312254 155028221260010746 190636651644294278 4722421907394382))) (.seq (.seq (.w4 305614864207257498 34552524451286126 193308835278030182 69179281008168050) (.w4 193726683923811062 155028217078553818 18229680528397446 192601213489586426)) (.seq (.w4 200908676696442262 192464156909836482 136306729454437047 27655661766643530) (.w4 112243818502881290 185002836763285070 48344433308277470 184582844712027118)))) (.seq (.seq (.seq (.w4 193308835278296194 262267778012089458 193726683923813742 71483292582874) (.w4 155028216998862058 308574874018190470 154424955637924542 284649286235790666)) (.seq (.w4 24419824791918158 50314710830481542 260439375845326850 113651399751701890) (.w4 155028216998863426 259907710676440198 57071652181182925 275778430661891374))) (.seq (.seq (.w4 27235510833449634 184442356296126758 141336454890587590 192600084035869526) (.w4 195701608804322398 60449386409956802 273102631686835110 217933519043233338)) (.seq (.w4 155028216998859970 156152449379964038 217973062956027638 125470776062971481) (.seq (.w4 232152579556444282 49753345744112002 60730062444758438 81137689865166430) (.w4 131382463380523574 186832810509667994 186412500776719542 261561311554639922))))))) (.seq (.seq (.seq (.seq (.seq (.w4 193029469130260986 184863422040447170 34692905480658079 260441372958461030) (.w4 223007967120662754 217972826674238814 249036839010240925 131669143857596418)) (.seq (.w4 124345318438932122 257767360853251258 259873260499830114 296187922196005566) (.w4 230994889559575710 151222446407484018 18373485795545310 276762819992028074))) (.seq (.seq (.w4 255657552727184842 262267709120780342 50316665109288302 223005798145918354) (.w4 50455933700609218 192464393110230402 224652970799862070 147422529806598766)) (.seq (.w4 83534942836429022 96481219990588506 24705560376712558 48626273395609862) (.w4 308570411584787586 98734153636715806 130539932518778262 96199714874791262)))) (.seq (.seq (.seq (.w4 24743652516499706 272827006474978309 193167835789069414 207490569180091766) (.w4 190353279344778122 153058643827562062 223004260491003230 65234838828550062)) (.seq (.w4 277044681483814278 137151171441658422 50316854127825018 192603236576855442) (.w4 184863422040449250 286196647047110339 153195245266342150 113650188418482878))) (.seq (.seq (.w4 36522437065384514 104926603187126274 130539932518778262 148413323054617950) (.w4 200868335371490658 228208532661278006 153336300413978894 48484767049519362)) (.seq (.w4 52284730795689322 88597004418093178 50315170362756006 252977166520745986) (.seq (.w4 137152318272511210 111399599934869118 296185465365140602 192465320988970142) (.w4 310822108311785782 116608561913955007 247496280400956738 50316910027409162)))))) (.seq (.seq (.seq (.seq (.w4 50737417270527378 239325638741133842 193726675333614010 184863421964948830) (.w4 139965637892809275 308289661405335466 295484148766546810 60453556803672118)) (.seq (.w4 50174450148903670 90706859628104310 87616390140069278 192464427394860430) (.w4 308326294198357086 52292560647161757 72271636100221178 63409954556547210))) (.seq (.seq (.w4 69178185865040214 65233357055396246 239325612970543942 111395244645747130) (.w4 50455933700610730 155028216998860162 190919084334617734 255513181689809590)) (.seq (.w4 69178353367322538 200908676696442262 223004256361977230 191091966398371166) (.seq (.w4 137434270040657741 81566447907444022 94226422155516562 50033721155849178) (.w4 50454391769728422 260436253404628362 262267709196146050 155028216998860142))))) (.seq (.seq (.seq (.w4 47645967546815622 10071803537326226 80857649285505558 63409958993987806) (.w4 115197381700421938 48208420302032334 192605126287623526 113654560785241218)) (.seq (.w4 193027106963137090 16929514489586306 118571821442204090 235808696244440342) (.w4 119564156614281506 91974424966011450 119699168773999274 119419317358102798))) (.seq (.seq (.w4 193449585651294466 110275439458585758 50316909878119334 49611483010762130) (.w4 90706859628104310 87616390140069278 192464427394860430 119597322313862238)) (.seq (.w4 301253131734683781 50315496954860786 155028216971593106 275326906105402502) (.seq (.w4 152351258232162870 27655812100591846 109006856270708746 200909690474400886) (.w4 192601187977598902 29771684830844034 58905444494934018 27756278))))))))
def a13 : List (Nat × Nat) := [(2099,37636499654032548734889277626209724284929300480028),(435,479175396598388654044720943327912399192092),(2208,280426735096354675223992061694716879814684),(1968,2158014148071070251642525966815408096273533800841298149404),(175,280426735704869053294877877342480988618780),(579,25613530080505518890568283190107129633943619547420947944554512),(1534,675162755952753740523558997668146689966110),(2190,111907166744816342815595415766226279758040742336340519548526755851),(1357,2297255813908931851247404293379012869285462044),(849,997629931340391965108851150508276778428221453135128510517522070749212),(211,4572821926270592922513346496157817292365867729617556966691556149618586692587028546634652500344860)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 90706842447709005 192464427395384734 190031703283274038 91980407814034738) (.w4 141093646501222394 223004260637410126 50316665104304046 50737417270527378)) (.seq (.w4 184863422040446338 227932100011000655 218079633953595102 134760304843366074) (.w4 113505864570572610 296185465288988002 110275439356744902 98730197872478126))) (.seq (.seq (.w4 94647951683028374 50879477567260038 49892966564431266 5137444569814402) (.w4 192465320944140290 24705259796631862 275318621341819522 154462311967558198)) (.seq (.w4 156150178448478346 223004681545258338 216002733793284406 141093646637407325) (.w4 215965881963746658 308291599543898454 5137444569809742 296187922149081090)))) (.seq (.seq (.seq (.w4 193029469238267038 184863422040447170 119597511171056258 62419921722744857) (.w4 60166820358981102 63404714764338874 189225347811708570 191054789190948022)) (.seq (.w4 184863422040577374 24708914744331378 119841379536508215 192607059160927474) (.w4 92818901396655431 50315496879235278 155028216971593106 190777290381563014))) (.seq (.seq (.w4 95914193980164558 148975345279109799 192608270285214038 88597451025486970) (.w4 192464427395122582 200876598784889142 81138102031292758 134760459632840586)) (.seq (.w4 90285849817850062 50174450147199446 184439878135649666 155028216998860146) (.seq (.w4 311772370832528518 119560291075819274 24705259669882210 113648942967759490) (.w4 102392575750677058 267759232866783454 24737974391997050 213155445257477001)))))) (.seq (.seq (.seq (.seq (.w4 52145449398375722 112239347429740666 285071511594669338 48348002464500394) (.w4 187116128084755802 104921908753009822 65233357055396598 50879477567260038)) (.seq (.w4 192462499088500130 152914027901817142 231408370344596834 111676659688737858) (.w4 260434724367308018 50174450141436098 1763949690164610 213188001206050078))) (.seq (.seq (.w4 111255533876089053 213153057284496750 193029468967469886 184863422040447170) (.w4 213187988291391102 98729558088686641 253998728787592598 96062069854377241)) (.seq (.w4 253965326978715906 187113237423001862 193029469238267038 260434724385784366) (.w4 50174450141436098 193726701104204406 184863422040444542 213191149424283898)))) (.seq (.seq (.seq (.w4 249746393303941261 193590293067664698 253301333606077806 214445589864433) (.w4 10772935674758286 111676243022519442 261561311663948586 193168089122930738)) (.seq (.w4 62700348607763834 192464427395122582 262264865757008182 106152503828485254) (.w4 192465170472834506 191091966398368862 267051482321457333 353112909483074))) (.seq (.seq (.w4 37791449627300042 39204072886962514 112241258914059426 191057658242340238) (.w4 41029506947156658 233277023374737926 48488739953121886 253263615128307050)) (.seq (.w4 106752058619140754 19634084402759598 50033721155846462 49892979367806358) (.seq (.w4 130539932714599826 184439878135651450 193449572766651522 308570411579285730) (.w4 192465320881364254 253301780274942262 196265954721992985 192465170554492358))))))) (.seq (.seq (.seq (.seq (.seq (.w4 184863421964948834 301004384223561930 167975279896892045 192184060630212862) (.w4 169523675738081850 170508820977488786 171916148617450342 172901276677509950)) (.seq (.w4 174027142225531682 175575215944045306 177123298252362458 177686939696698050) (.w4 178671363381465778 179515758247744150 180500890602377846 181345289763492446))) (.seq (.seq (.w4 181767476459278918 196967103727211058 39341683687494646 95636378407212330) (.w4 193167831406150554 177968187049055034 181205394079814854 109146653305280706)) (.seq (.w4 193027106963128826 185845006572258066 182084762883918966 101262373163441905) (.w4 153901144483104930 162345655804302390 160656754402988538 261002532059156934)))) (.seq (.seq (.seq (.w4 7678072233726370 351863061807142 34270731648697350 178392710205473034) (.w4 112243475034999814 227930923134817730 300973636647852714 192745627626571542)) (.seq (.w4 112103308792501610 110272759297152194 48206053888691230 158268722416387054) (.w4 156856726343324034 155590050198655330 36526122198307134 223006498136065122))) (.seq (.seq (.w4 92397174111799702 58055925537768854 90706825267317574 87616390140069278) (.w4 192464427394860430 1762579560729694 184866694642868866 198373786023728494)) (.seq (.w4 22315063267626902 112243956036731998 96061206592954278 141375117136431130) (.seq (.w4 110127138470956970 184723582124758370 310824633824644254 308568418585222174) (.w4 260434724385784366 50316665104308418 155028216971593106 248335392526406790)))))) (.seq (.seq (.seq (.seq (.w4 248372188577729082 18230029538630997 230042625333074122 352288270392210) (.w4 108298543149155334 185849829925000490 32446646376668390 257909580036250462)) (.seq (.w4 111399599779809306 193308835278296194 262267778012089458 48212075298624878) (.w4 50035486669997038 71483310409098 86344560290110698 92397174107342374))) (.seq (.seq (.w4 49752692897678742 155028216971593090 253259058208904326 85222633084191399) (.w4 72129554157209854 23859700966428802 187119529706456854 48344798512221342)) (.seq (.w4 50316287113896514 49611482976945554 184863422040446338 303085097166541154) (.seq (.w4 90003850833234174 267335173557129098 51444330167209898 69174165645888246) (.w4 50174428621505926 155028221265384834 48210318658049158 185813448513357150))))) (.seq (.seq (.seq (.w4 37929790554440598 211739566263573698 297168076419040026 193027106963128582) (.w4 192886609920597202 68583411126965378 52145711268697634 230039387100876306)) (.seq (.w4 50597233806084506 96061077750220174 131381192079247126 189225558266547866) (.w4 155028221231961338 113651232281793670 35396949583536770 300795976499660126))) (.seq (.seq (.w4 192465170560390602 300867207315524702 109431340770198533 300832512625544310) (.w4 104922810765348162 71904199771150 193733100790547858 112103308792501602)) (.seq (.w4 155028216998859970 310822073882580102 308568023448230942 22456280810754402) (.seq (.w4 193027106963128738 115202814819999767 156579941409955862 249746393294741863) (.w4 184862060423875870 193168093495629154 260295030571437343 791))))))))
def a14 : List (Nat × Nat) := [(681,691530205386027917647041873395079693181004),(2099,1569431096744159052539256191310093087624191794203454586908),(2208,34231779186557363013029305900784140316),(175,2231538012971347872839991421729808958218914158392914452491),(1804,64306597224376409119234798871257423984),(1357,694218568987220503721400728582384407003209),(1799,34231779260848273107284897136533323806),(2111,2431034417824633968613345886817957805486784541),(1112,2297255813909337531626523364627609173142814750),(2053,282279648101628686119861461009),(2137,2297255813908972416066611596719860764526264350),(839,3033229413433412366722465593576686649577062429),(197,3925236066885799949315368490690561700564041757)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 278030333584278293 112103308792501530 71483389842630 50879477728746730) (.w4 155028216971593122 118157566479668358 252976084147408159 27799259686443962)) (.seq (.w4 71904199772918 193733100790547858 193168093495629154 155028216998857886) (.w4 253266595833386118 300831159798006766 255369626471932263 203725234611749006))) (.seq (.seq (.w4 193168110674578634 203758589486243102 249746393303941261 300826383615590546) (.w4 192604031155117290 223004445321401726 310824384616666462 108582363152683363)) (.seq (.w4 134341420964055414 230885504005112222 34270731613569062 195698464808698122) (.w4 225962522504795298 266489859666807454 247489619972398242 193168089192404322)))) (.seq (.seq (.seq (.w4 296185465365402998 109151339041199302 11196359177343330 223006498136065038) (.w4 50316909911673238 49753590553183634 50737417270527362 239325638741133842)) (.seq (.w4 193726675333614010 1763949614667102 193027106963137154 82831259892489083) (.w4 223004256266817878 193726692514007570 156189069286249822 242563756304304697))) (.seq (.seq (.w4 218074329734386982 148974056690748062 72979940652424598 92398926606961150) (.w4 50174450131995382 184439878135649666 308570411579280498 184863422040447170)) (.seq (.w4 156578184878427166 14566512588130883 208224943057210738 261842099240370734) (.seq (.w4 192602613627814394 184866694806312318 102916653916296558 77479855206112166) (.w4 196262355357863058 194294225253894202 106334630742661778 90567719901006262)))))) (.seq (.seq (.seq (.seq (.w4 108299024231236998 62138609825942254 72974915585246546 189225558273362430) (.w4 92399858555360438 296185443889776406 192465320988970142 253266595902853430)) (.seq (.w4 305478515000709474 192602072591699406 4963817330121758 81564996156981666) (.w4 94226422155516562 50033721155849178 50454391769728422 260436253404628362))) (.seq (.seq (.w4 156573275631064450 193027373110596962 155028216998860146 156613369250518150) (.w4 101121627040061021 36240347905722530 351884738106514 37793940713311238)) (.seq (.w4 185850371186301610 229053670363562958 193168089192406282 186973174401668470) (.w4 109147813011461318 41729779946300034 58061019564802050 49611483010763394)))) (.seq (.seq (.seq (.w4 239325638741133842 193726675333614010 184863421964948830 253261875705349910) (.w4 156571935457086622 68580903016800834 96337282612270626 214981059752822218)) (.seq (.w4 63829216379212066 113651232281793890 48485557284969502 86344560369799522) (.w4 49752692897678742 155028216971593090 267057391247266950 140808701191586602))) (.seq (.seq (.w4 264656857693227302 200903918008343286 9360088973252534 17811274686991462) (.w4 192886365107454002 113651227891144050 253266595910458654 223006498136065186)) (.seq (.w4 239325630150937562 193726675333614010 184863421964948830 48769854054931550) (.seq (.w4 242883598479331682 194150477067526037 264241598875506254 72129554157209854) (.w4 255513224629915530 50315763161176030 186975631123219858 155028216998857886))))))) (.seq (.seq (.seq (.seq (.seq (.w4 48485553180447878 258717249892847970 19639908530067230 261842099238535486) (.w4 199640089440224042 184579631955517962 124347272704758970 17803346066609506)) (.seq (.w4 242883611249024286 15977632690405861 257628109370362634 36240347893401762) (.w4 351884738106514 41735655529710642 261842099248628750 192886365115848030))) (.seq (.seq (.w4 112103313087599986 184866694634996354 196547884716856686 192603081960527302) (.w4 204568293969533347 6403897188358546 113224179302989826 107038404103052422)) (.seq (.w4 50880018750310598 62559735811343758 101689881331439146 125474881881704550) (.w4 184723586419725662 112663724679697770 82829786654381242 110132962416594590)))) (.seq (.seq (.seq (.w4 262264595182059570 261561668112684166 230921414375839178 66783024206125349) (.w4 50315703018916682 85359926025323934 230883201936459934 209071537056323022)) (.seq (.w4 131387484242775134 124345588980975382 77619328846632290 86349860188915726) (.w4 189790432331236758 261560907755624246 262273348453207134 131384211553064070))) (.seq (.seq (.w4 124345588980975382 200627690420278626 90567256209826314 50597233808574662) (.w4 249037616392766862 209069406637065674 124345589026326294 186694044470940930)) (.seq (.w4 296187922085779422 310822108245464258 48485557284969502 219451490641711458) (.seq (.w4 262270204573064122 119809486217483398 5143616435065174 214982730670473218) (.w4 310826471972210018 223007967120659810 310859568988755294 71712276777604377)))))) (.seq (.seq (.seq (.seq (.w4 98733058382694910 50879477567784342 239614534536365474 48767019474030854) (.w4 186977580997483550 50316909925569734 50737417270527378 293685493618379282)) (.seq (.w4 133633636142483829 36248216174271446 82262107793985690 235954342770052186) (.w4 112239300170685650 284364663095367102 230043166635531670 90003851021060778))) (.seq (.seq (.w4 149960378859987218 184723586596407062 193308835278296422 193029469056732274) (.w4 86350396943041550 50174450107878134 50034850950357146 310824655158969738)) (.seq (.w4 184863422040447170 35396949527044322 257875354698450270 140247653845637054) (.seq (.w4 223001949945008042 193726683923811062 297770982571709790 301112621879857329) (.w4 50315565600809230 87616390366561682 193728552234190222 155028216998863490))))) (.seq (.seq (.seq (.w4 192608291860321414 301112621742465295 50174450107880802 184863422040446338) (.w4 265122333447332207 140252219404918594 48493254058905522 239333060674782570)) (.seq (.w4 50035434930768314 50737387164861862 111399599876408722 308570411579416802) (.w4 184863422040447170 48488081880097410 63826630942597278 130537815172253142))) (.seq (.seq (.w4 293654466903479478 310828160024384866 37789349242118299 260299656358991470) (.w4 189787928537798710 35823289400893722 111402365659447718 193168089192404350)) (.seq (.w4 50174450123210898 153193836398581122 48211044406333242 260434724381328398) (.seq (.w4 308571674304780482 119140174612602142 241268339650925922 276764770006010558) (.w4 277050844818506386 7875 0 0))))))))
def a15 : List (Nat × Nat) := [(197,172125251931714675267259438111391340074438950228574237),(1109,5192928270222106916978117491966025),(1559,673488347036234211298661081105),(2208,4178683982734053102176428942966814),(1799,4315542685272728175359256384240468358414843968),(1883,348491517778289558988020806251890768691334),(2086,4178683982735196876883388484829214),(1968,1250925671106517890655285944694908723979620501392178872600811459926587666029664307974411533570586352078781076005351292945)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 34695259239947969 223006498136065038 94225279656594166 192464427395646886) (.w4 119138856057639222 153195687434981630 192608291860317530 108305943368474307)) (.seq (.w4 14715711159471170 193585495675050938 308570411585049966 260434724353811074) (.w4 50174450141436098 184863422040446338 192608214374489210 237497734156886242))) (.seq (.seq (.w4 186974432870074710 277046411314042054 256498644598588770 308570411680994658) (.w4 50316910109202626 50737417270527378 239325638741133842 193726675333614010)) (.seq (.w4 184863421964948830 28077603775224955 39340648449901202 149678813809024230) (.w4 149400413873575218 273388710889589786 236234834291528986 251011235564819898)))) (.seq (.seq (.seq (.w4 91974424966012574 249602103953393418 192602867169169578 187116377193124986) (.w4 71573662276894 104921908753013994 65233357055395574 94225262476200774)) (.seq (.w4 87616390140331430 192464427394860430 150137357286968414 74102799695679681) (.w4 63408382642166606 192602905812209950 235914868865698090 235984102827165954))) (.seq (.seq (.w4 116182101616165005 235949738623835170 193590293006982746 86348339897898354) (.w4 239325612970543942 49892966564436246 50455933700610730 111400377343349978)) (.seq (.w4 50316665264346394 50879477695317394 223000734470309282 119738291758240054) (.seq (.w4 137716174342658749 63406397214394666 116187139843365426 37647284592774474) (.w4 112243878772413602 218078538772192970 192603833463545530 112103295899733086)))))) (.seq (.seq (.seq (.seq (.w4 310822211393102050 5138440937480346 223006498136064490 98730197872478126) (.w4 50879477567784342 155028216971593122 48206053891708038 150141132463866862)) (.seq (.w4 148693758519345625 110833123677245542 278170255143148222 153898378474883370) (.w4 150100725506183450 296187947856631138 70895167147166 50316287257156842))) (.seq (.seq (.w4 155028216971593106 48344798515238022 110417004734030402 249739121936498818) (.w4 193590293005802422 308570411585049966 70525783974530 50316665214278890)) (.seq (.w4 155028216971593106 109424502186939526 309840940072639026 96760328396020966) (.w4 227932825729043102 276766926079591190 193165602344601586 113651232110351734)))) (.seq (.seq (.seq (.w4 5138440937480346 223006498136065038 98730197880736150 50879477567784342) (.w4 155028216971593122 48206053891708038 118469111857611758 110411864778670869)) (.seq (.w4 249739121914871950 118435172849879338 193027373186224298 5145880063710578) (.w4 70305181051715586 192464427395122582 35403306071429430 229195283082617410))) (.seq (.seq (.w4 215377800135122 268598645661963570 185849585182248834 112241099952559702) (.w4 276766926079597226 141375117183223794 150100837144272534 184723831174006110)) (.seq (.w4 308570411579413866 70895151161986 70300486617603306 50316665056201638) (.seq (.w4 49611483010762130 50737417244314230 239325638741133842 193726675333614010) (.w4 184863421964948830 14847956558912634 245379115926359786 63408382674805062))))))) (.seq (.seq (.seq (.seq (.seq (.w4 193449572767305550 62701186199003362 49753590545843606 156152832579667330) (.w4 87612486148756834 192464427394860430 253369873760194870 111115552262921762)) (.seq (.w4 9360088810193038 236231205184143778 95634076369881830 225959838090202230) (.w4 71573459084973458 193589180639026194 308570411579413874 5146403940015390))) (.seq (.seq (.w4 86350396943040830 150099020356454350 50737417270534298 239325630150937562) (.w4 111395244645747130 50455933700611194 155028216998860162 265046365131838598)) (.seq (.w4 140252219404919346 150099020395912286 308570411579413858 50316910109202626) (.w4 50737417270527378 49892966564436626 155025743069255042 134303330158318726)))) (.seq (.seq (.seq (.w4 278176289428406694 295480291760341658 86349254757519182 112103304422558210) (.w4 193726683923810822 111399363617166686 310823332478782798 156152952807297318)) (.seq (.w4 48485557345393786 90324161102155946 96337282595625645 108303611314115866) (.w4 4574120945713818 82545292374507938 119842560650973474 193027373186224470))) (.seq (.seq (.w4 113651232281793906 70525783974530 86344560290110698 65233357055395790) (.w4 50879477567260038 155028216971593122 48907765648528518 119882572562236770)) (.seq (.w4 239608097480449389 119845768978304946 256498653155624290 106752260479720082) (.seq (.w4 49892975120156046 192605164883477922 308570411579411550 184863422040447170) (.w4 93522703729664642 81141413590795966 262124677081958154 70392396842022)))))) (.seq (.seq (.seq (.seq (.w4 193168084730183846 70689061869262198 276766384829172134 62701392464746047) (.w4 194290780633500254 119838123906766398 150100278922510754 113506255417839258)) (.seq (.w4 193168093495626846 113648942960546102 188945775564759618 293652285060355254) (.w4 130536204556241194 310826570729726178 86907255645771106 187819918515963554))) (.seq (.seq (.w4 307165360357315986 307304886665021690 111399595515381514 186693967159693622) (.w4 124344090136483066 307341367980263410 106330829721377521 50033695385913962)) (.seq (.w4 200342823390088198 193168110678122170 71574429650326726 111965898907943330) (.w4 4997226694904838 37788026395099290 50321595802126070 194294762103049334)))) (.seq (.seq (.seq (.w4 307307927257030330 193587814786076318 193168093494973570 113651232110351734) (.w4 155028216998863426 186553306982454406 127862527442619594 256498056225563266)) (.seq (.w4 275039079088854370 128704594188369926 108297546698260618 126737477737582062) (.w4 248902737375467074 49753345744116414 129832186342213030 91974424943597882))) (.seq (.seq (.w4 193168089200658186 192465320881364254 188945775563313462 82546052525135030) (.w4 273564370774986190 107180825200756481 111964662871690246 126734265141886978)) (.seq (.w4 193587784700598030 193027106963133810 124344090133992634 192603271032016510) (.seq (.w4 129871511189520802 49753070888230525 23575666163781102 193584555086381722) (.w4 127863523723122034 74388147712922978 111112438229175882 128739946048195542))))))))
def a16 : List (Nat × Nat) := [(1676,1833460682733718901031978461577018799954996002214571072139274187063326),(1822,4178683982735233770371535903932446),(1066,42540427911496095310579056638516478100),(851,82513393483248092752117789),(1423,5192893615456793285418751431393326),(661,4888570807739663662637861830934558),(1943,105325098507169205622815464746778275824774445049078418284705234974),(922,191583045335342776649953386105991420688359261600981009),(2038,916743511781628922226584935902535624215909911493546557186692694122508),(914,25662532998534997622070087847797323055408191204424389547474956)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 11332591194279497 214522912121326 129839088303541582 262267777919030734) (.w4 186834704655651974 130537815172253994 131379933708361954 14708547271984494)) (.seq (.w4 196440227141979554 355260401648645 106750430777252106 101965846006666402) (.w4 218216153711577806 249739122093528466 131382463576346018 48767032261414554))) (.seq (.seq (.w4 127862527255842450 188944061815000266 223008036007779450 184721353112360286) (.w4 193308835278427498 296185465357406518 310863344226473158 150661931839983841)) (.seq (.w4 17803346101475102 248481186384644106 36243242602274102 260716199344014350) (.w4 111821683397693246 96059608699440214 35396953785700618 112103308792497498)))) (.seq (.seq (.seq (.w4 262273726371799266 191479187796596078 98730550030965842 192464427395122582) (.w4 299879141526933814 252556259769784469 255096114465677642 193726683923811290)) (.seq (.w4 299882044897039710 150700414645767061 80329230810290149 80294377295911941) (.w4 201465716732924090 152074993000455394 83531090421024366 205553903032274010))) (.seq (.seq (.w4 153481938634217098 48767032261415182 112100809220891190 308570411579416802) (.w4 189931161327705374 255092541125236026 50316909917439526 101544986298615186)) (.seq (.w4 192464427394598278 205661806532956470 137297376331235330 111115887145454134) (.seq (.w4 203020099954215830 48488752982198954 221881594804766042 193168110740513098) (.w4 262273726371799266 191479192093529454 98730550268861522 193726683923811290)))))) (.seq (.seq (.seq (.seq (.w4 299882044897039710 233696332486347581 154887565290182370 188524727046048478) (.w4 243835199803955678 184863421964948830 191338450308240774 62701564036711974)) (.seq (.w4 101543667705644438 89864195633382790 152602063913289178 81137603998982398) (.w4 243836862032451282 189084283892467478 310826527839294778 193726683923811238))) (.seq (.seq (.w4 299846860524950878 308568418573288794 300159813452079447 249739122022219913) (.w4 147986162922360662 252980190221113418 184862361148528250 296187939266172286)) (.seq (.w4 120298106500746398 116328203793927477 116364135246533886 249739122022219917) (.w4 116325712671739686 220330810895567074 193027373179014490 191479187726341490)))) (.seq (.seq (.seq (.w4 308568418573288794 202453348891659611 120264906227914450 308570411450048854) (.w4 310826527839294778 86344560128624006 98730550053111758 193726683923810194)) (.seq (.w4 299846860524950878 252555950705779031 220609102264243478 94513519439710330) (.w4 239748431202029874 111396683479845366 191197798715298102 52990183542560062))) (.seq (.seq (.w4 71148947714054306 220607780455521690 191618808624912006 48352490769418538) (.w4 111397392127690082 113651232281791602 191338450312831554 70301010685402194)) (.seq (.w4 90988317424421622 49611483010763394 50737417253357398 184863422040446338) (.seq (.w4 297171507277963594 225675004392315042 96059608687906702 35399801487825014) (.w4 189090232427021658 104927582375449914 193726683923811062 299846860524950878))))))) (.seq (.seq (.seq (.seq (.seq (.w4 310827906618165750 260013963593290027 109424451637419062 302660244349714694) (.w4 96194629614765582 278592085315491046 221876045695093770 283381661156056390)) (.seq (.w4 154607838493481210 308570411677846006 255092493882170654 98730550030967426) (.w4 193726683923811290 299846860524950878 54543818134233430 80997003755199566))) (.seq (.seq (.w4 203020099943602338 141659371082686326 300268149473084770 55383403665367370) (.w4 189931075426911638 192464427585963410 308570411577315638 91981209942729346)) (.seq (.w4 256638766813513478 39336714446376022 37788026379371626 112238690278380706) (.w4 79032580242345026 50033712763182934 254807131838682542 184723582200256314)))) (.seq (.seq (.seq (.w4 184866694800545130 186553238269662574 96056074020525314 130958163616663002) (.w4 10740496903114370 218899461248086 36241017829654530 262267730671637874)) (.seq (.w4 216068349090010246 109568058206390386 19498496587664982 17663166908670214) (.w4 33006366256207130 36663161785228518 17806653265220966 184866694740508722))) (.seq (.seq (.w4 296185868932945262 68194857421013547 217834928061745354 78886542692780953) (.w4 99437682223942494 28500224128519750 192461876155976790 130961934657590666)) (.seq (.w4 19536365382208574 61440394174858997 120929570740701882 303503733034517034) (.seq (.w4 89723617186881446 96054811245609966 308568414367319814 299850257945005698) (.w4 634449630438018 185844899233203206 209209701778529510 86906934569017050)))))) (.seq (.seq (.seq (.seq (.w4 184723826926619382 112103308792501610 216956100514578987 187116364163121706) (.w4 89725841979542686 122654329656378350 308568414367319814 299850704621604482)) (.seq (.w4 297171163683594466 128530919819649250 110831560426461182 49757713728473150) (.w4 190071830004040830 15979483986465922 183452330958491114 33713661489906986))) (.seq (.seq (.w4 211116973425258 257338783104959538 216105838848447650 192603077503418822) (.w4 35401253084533890 110276860929969802 262264363253828666 103899565848466566)) (.seq (.w4 219342268437694638 112241095553779402 89024942015584894 50316514771274654) (.seq (.w4 98448886070707590 3738242965506802 192460922732351062 89726069544785094) (.w4 96054811245609966 63265244128807946 130684174698614410 296191194961091902))))) (.seq (.seq (.seq (.w4 233661823727504474 55381719989683638 190067917248465510 195276213825380058) (.w4 111399595666511894 193871600540651830 52709498744935818 238587760158770634)) (.seq (.w4 89024942029080266 86906917377214002 82967779576580854 78887225594808330) (.w4 187116364185280946 189227246246759582 130824981106857222 48206586318226782))) (.seq (.seq (.w4 299850257821409858 298296446170210739 193027106963128958 14710724702413087) (.w4 126602658756631482 303508423315235102 193027094014268550 186553238263371122)) (.seq (.w4 35399466487979326 299850635701718666 28506992085147874 108158351118372366) (.seq (.w4 260299656459256070 112242087716659202 277888724193183434 86906934528378418) (.w4 99293311172414878 192461824800130822 192745627619104098 63300153748165994))))))))
def a17 : List (Nat × Nat) := [(2208,510093259611090466574271004702),(1070,1257824460501580230922744209532),(570,990414901806639834013335928972),(1732,2372494681402247827393392194541889641145170978450273017886),(854,42540225003220136122410411676969025662),(1361,113996532498552220055363392657833076057027253894139112846590615993599914483758),(2130,507604382989663038402139013150),(260,1739613310363500776177005878604987016646205452),(1547,23112604137855046737411007545302480361708896469050),(205,2687565144252913314850365602412239829284765726),(138,3046771764006818734991265523832910000899967988169902899229),(1535,6985355976020027365717956085205913855529695072417453017390721547624595490),(2119,1397790843858698714095234243813813576774363500312371904529),(2156,279063445633133205040984331311517349986334),(449,1160645260581338988078633363355113481536764357867789086814559401629896457351824250224958098347100530150563844)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 193027106777799965 35398216536757434 308568414367320746 254667446804219362) (.w4 299850257821409714 229194922224493186 354878130422258 5137083914977282)) (.seq (.w4 109426092292507278 62700426010367394 184442386314889686 1624174269109618) (.w4 91977839360023838 202032055438180815 35823285152186914 207658312281299314))) (.seq (.seq (.w4 33707841805418962 212023213097526 37507689550774274 112246090678469682) (.w4 122653217217257178 184723582201304414 189227263432660330 52989139808879598)) (.seq (.w4 262264359044848958 63269530636850310 98027030258716138 113646992995191466) (.w4 303508165471969858 299850257821403638 119838109862437506 29525583205433762)))) (.seq (.seq (.seq (.w4 25825803723145689 81424589265240066 262270213162994774 16716401590342790) (.w4 104922948156590985 202000991244846486 207658312278021214 211116974867390)) (.seq (.w4 260299656457159730 17944538948111478 83670977420660326 122653217256049754) (.w4 233416115984859974 192886365115848030 189225021454095730 113507522645529862))) (.seq (.seq (.w4 48206586318226414 303508165471969858 262264359221530242 63269530636850310) (.w4 103899948196635266 110410361418356018 109426203961661966 193585010280566174)) (.seq (.w4 308570411585049722 130959164403553466 97045647375539510 296190082512258530) (.seq (.w4 88462662038522358 70723596569742238 5421423482046210 112243818502881290) (.w4 310821755999166170 184723839898293446 28505592831051407 111254850733280342)))))) (.seq (.seq (.seq (.seq (.w4 37788026386581134 185851775457100062 241157111654063334 194852893109984986) (.w4 98734497100924310 192458564733176562 192745627619104098 184866694800545130)) (.seq (.w4 89725846274250094 48206586318226414 97046536301650498 299845207100824646) (.w4 296191529737985334 37789349242110415 259598240986503430 5004438015775838))) (.seq (.seq (.w4 14709479416073550 122654248009407418 214282113979583222 63269530472222222) (.w4 130959164512476230 193590288645424110 192745627619103866 113651232185849194)) (.seq (.w4 193027106963137090 130677496224879874 303545063724884194 20060763768166845) (.w4 70383811502310 185568749990904138 234970563503394282 34551944718779410)))) (.seq (.seq (.seq (.w4 113651408271639910 17812331149852722 185462716000050462 62701662812970713) (.w4 186553238146324122 17249418674014802 83957851171258370 125327603122113626)) (.seq (.w4 290700405504020070 185425637464676518 113651232109691386 193027106963137090) (.w4 92960068192770562 290556287952947702 63546667618735454 186553238265471478))) (.seq (.seq (.w4 303504394522006786 299850257989180734 264939857538490871 187119486644193014) (.w4 227050412831476214 254673820408285870 192460124009338006 89729565648164194)) (.seq (.w4 131099927733275218 299850257821409714 83529586076000898 10064265988998902) (.seq (.w4 259030772747542234 70375216979090 283515827063032870 22456702746690042) (.w4 296187930668504414 1621318115726522 305934006032211230 50316381760986841))))))) (.seq (.seq (.seq (.seq (.seq (.w4 294776587121526174 222051409252779490 17530894766902637 215546578034556938) (.w4 109426478929219158 105630672686351986 62701808841328350 277891971157789286)) (.seq (.w4 184863421964948830 186553238262715786 131099927574549766 106477063683804650) (.w4 14854189603030766 352009270529062 100841835816092722 193168089192404350))) (.seq (.seq (.w4 193029469226732658 184866411332179130 17247164894972723 25825335555719614) (.w4 231027693178913382 129693536168903110 184723861271677266 193027106963133818)) (.seq (.w4 101967537122807274 90426694668064302 243266232579722890 110415609897488006) (.w4 193450801038953194 193875307031106754 89725927881250186 184866411248683602)))) (.seq (.seq (.seq (.w4 254673820408285870 185429670528751782 310826781346696846 299850257821406406) (.w4 279154614300740331 110411860529711566 109429223536525454 184442386274782142)) (.seq (.w4 186553238269007214 204847156508593806 44411463136775254 27662860177708210) (.w4 192886399330484234 112944889242031234 49050126500957130 129690151759056522))) (.seq (.seq (.w4 111255533686163142 352009123076578 277889596167095346 88455437817547726) (.w4 50319607123478194 234259076309255558 98589640784022262 305896794352978666)) (.seq (.w4 263115510028377110 131099807319135382 192462503286612402 187116377193125218) (.seq (.w4 184866694913658014 189368211375068526 296191529924370762 11617064106631603) (.w4 186553238192854366 43699833194383954 258752841174418482 19639908530067050)))))) (.seq (.seq (.seq (.seq (.w4 260575461843337534 22588420594664398 192886360743157002 184866694643253510) (.w4 633581978883438 5982135702585566 187398590851915174 104922522838310950)) (.seq (.w4 264376907428202254 189368189899972314 192467382400125434 111399432462995046) (.w4 99434215142296242 27663066282002694 37789542484609950 101972125179513318))) (.seq (.seq (.w4 9224191911988342 129695486239251742 229721487425473202 213958648104420070) (.w4 54683057868704642 96336402165598206 15974501858711503 226523531007296138)) (.seq (.w4 203301703662766918 88596329877671278 194995000668784166 50316510425188110) (.seq (.w4 190071830163038246 230320763099619034 185425036157980246 122656678922617350) (.w4 89862495050735686 192886365107326046 184866694800411762 130821274485462382))))) (.seq (.seq (.seq (.w4 295345391143552366 48488065545866890 263399626278642098 310824616574787914) (.w4 47647432223334626 122659419335753874 255798105407430766 295345391327583542)) (.seq (.w4 48767019453320846 296187917856874930 262273726371796166 299850704556070022) (.w4 52707072035037619 277888075621927662 63830835496420758 81141412314977478))) (.seq (.seq (.w4 110411950509301827 121247719267043714 1760264462729630 95773061539761574) (.w4 35396953765514914 193167840084034906 113654560710006134 112241507949155506)) (.seq (.w4 252837734894701943 19915567957478774 185845006572258326 89447154367274214) (.seq (.w4 50596662570715534 62841202005181830 192464899853059822 113651232185586818) (.w4 193027106963137090 89483008823465146 0 0))))))))
def a18 : List (Nat × Nat) := [(209,2920949262574717050080859091247116),(1748,1569465522324295151951017425279701373106402351715489759356),(82,23386869886712563827475783638493178983293314482206),(1577,5172611198599586629745337066217610),(1317,2854842515467639388001507860478490671317590046),(1636,2074124490999976915053638277807755522451193885),(577,2231245814387798974227816628166681),(2156,507613450523605958479654961182),(205,191583958785054595680272943361990708613105678080147486),(2064,1020139064493278324732644769940),(861,830090882150019683677472503096864832143588588446133366935650331449315383950262283),(635,701043778502388081855407598711325876219380643357343192442209095139358)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 310820351581686253 123183217491117846 131945370603299070 108447385381839490) (.w4 17806021805016854 303506284358081822 130297146593707354 111113104087387537)) (.seq (.w4 122515739571585790 125189386984656275 120825506991245686 297168312737530270) (.w4 39759541017576398 352687716237878 260299656322942002 277888243183848070))) (.seq (.seq (.w4 50315728792258978 99293311000840614 219346692179299058 254808154164368802) (.w4 184442351925404090 193308835278296194 187116196908305522 186553238269660318)) (.seq (.w4 108447385381967106 63833936453503482 81982982241193022 184866694642862574) (.w4 35396949630326126 122269668288300382 122937003123220861 130256275773006078)))) (.seq (.seq (.seq (.w4 310828159927780334 299846993698428082 17806021805016854 303506284358081822) (.w4 262687142873304695 260860359944247730 17809178701668342 70967893754118)) (.seq (.w4 184866694652828910 352686852904302 185847308709601398 99856441400826422) (.w4 49756450993936066 239753735468550898 49051058508860074 260575461883190570))) (.seq (.seq (.w4 123356689890350510 298578560900996170 82826513836871338 184718496863030362) (.w4 113654560785765738 193027106963137090 186553238269793670 108447385381967106)) (.seq (.w4 63833936453503482 195279953552187826 131942986708098122 186553238269660702) (.seq (.w4 89864195763541250 198514076967732698 34277230002242338 277889596236436642) (.w4 50321574162794914 127019442386438566 52146269627026826 82267755741514754)))))) (.seq (.seq (.seq (.seq (.w4 28924485354064154 192460742549380170 192886609920726142 184866694800548066) (.w4 186553238269662574 89864195763541250 48211701579843034 310827893743224598)) (.seq (.w4 85185242396167326 65375206957323810 55663203552790442 52146179416196642) (.w4 131804530038999042 48204065361038874 308570411579416802 303502341685191298))) (.seq (.seq (.w4 203860942865473831 192461352398034602 186693988566111586 52708931902051510) (.w4 254811182138563931 127301089092766382 193875307031109926 189368065339364538)) (.seq (.w4 264376980424428554 310827893743224598 277889596167069991 98735347504716758) (.w4 28506657870387074 122093664777863430 82545047447735870 28927513227757850)))) (.seq (.seq (.seq (.w4 192460742503768354 192886609920726142 184866694732125382 186553238269662574) (.w4 108447385381967106 63833936453503482 48211701656134066 79032347359814210)) (.seq (.w4 17945556804767342 209209005950173698 254809249318373674 187116377193121114) (.w4 193027106963137090 186553238378583434 303502341685187846 299110124517265014))) (.seq (.seq (.w4 254809141947992774 63832519343279734 186553238378583390 114886087999562058) (.w4 209209753292579070 186408648073486402 130293504602215610 267756462728613049)) (.seq (.w4 110412044982354466 290558611587665062 50033695437425390 155025742948271854) (.seq (.w4 186693967161660550 115337303124939966 28085514957266363 259590604386667606) (.w4 209209671688195266 19915567967182266 185845006572258066 277889596084002022))))))) (.seq (.seq (.seq (.seq (.seq (.w4 50315926353545662 184582844711898742 113651408279114882 303506095380960646) (.w4 184866694642861038 89721624255337838 308568414353033898 186693971560303822)) (.seq (.w4 299850330888413826 267791642752618103 254846181899701441 38070596554785821) (.w4 112246090678469582 62279815610572218 115619821778044682 184723826936848670))) (.seq (.seq (.w4 112103308792501610 186553238378583238 298583843922056382 110136501386806618) (.w4 87897981292683551 50596662595750638 62841202005181830 71571397355833070)) (.seq (.w4 192462430311483690 193871600540651830 29453295678067898 89727465304820802) (.w4 82546443460742542 62707418304419642 184866694682577654 186693967277004142)))) (.seq (.seq (.seq (.w4 298583843922056374 122090220006054987 234686648916713446 193308835270429174) (.w4 352966944033906 192884153200477234 17947995216909442 132086039207157250)) (.seq (.w4 86063978729511730 60307613709175250 62559718438536582 193027106963134266) (.w4 298580274698851506 260296851821759546 353057067697174 277889596167095346))) (.seq (.seq (.w4 48206564991239574 298296575034466738 187119976491058158 39799162156684638) (.w4 111113104158428709 259590844889105150 81982106084249146 352687718992986)) (.seq (.w4 112246090678469682 254806758187540186 184723586495221366 113651232185587046) (.seq (.w4 310824633752558878 303509544240092338 308568418573288794 23155153551335710) (.w4 89720743706957546 131945430569648174 113651232113626686 310824633752558878)))))) (.seq (.seq (.seq (.seq (.w4 298583732147393722 308568418573288794 254807123249406238 119844307677323698) (.w4 225675932247199118 193587153363868318 193027106963133810 77619166596730359)) (.seq (.w4 23153440812767962 1620098198735938 115338394063277478 62700632256089590) (.w4 50316287114939126 187119529706331866 193027106963131550 299846912094052994))) (.seq (.seq (.w4 308568418573295910 63405578118958138 206400789007369962 88460987040435699) (.w4 125751954516674002 34273304413145798 352966888590442 88179980169708594)) (.seq (.w4 63408537190599798 110136188058536998 192886365107328350 310822164154226034) (.seq (.w4 35404590377148746 302946056445862466 4968773668505334 5422153778135458) (.w4 37789856017228174 112241155761046926 87330289695397394 96196811569825174))))) (.seq (.seq (.seq (.w4 131945430690498566 111399595508698654 193027351704049022 186975394863977842) (.w4 310824659456038086 299846912094049458 48344798554431922 29455387431215682)) (.seq (.w4 262939112442895290 114355507971819274 302944760264460294 186690123083745014) (.w4 298583843922056374 298302523317880154 29312416571525622 304352517415043358))) (.seq (.seq (.w4 184866694798052382 186553238262715758 122512290730771923 184866694739860426) (.w4 186834708944721262 352760722169062 192884153200477234 86908046066160770)) (.seq (.w4 77764778872474374 115478581743913214 36240352089153418 193308835331769294) (.seq (.w4 35404590200327282 36805801783526750 352687709947346 184723839892128818) (.w4 50322132604493030 198797575843941874 233152798 0))))))))
def a19 : List (Nat × Nat) := [(1866,30907086485472144644753180576910163997),(1878,5172527018070865826533345833656393),(2121,34064753536053021073842798395153203230),(1902,2821362809796758634937867131994931684778918026),(925,191584963567430260675461295974650538772761300351434782),(893,13693917459499429642620626935101281402353081881871236092555312633542361120),(2119,279058460967301782795505930763199410618398),(1810,6110743145682624532223074168381077161667379230),(1412,2810172953475825817616296008284456749298368542),(1466,26919787863907121143352173830103867409),(892,50059252450917305537624336148494959537734618988574),(372,585515823286477813395104449431104901609615942313330927754643108017448936469184542),(1778,6653981151267917414859889576329891372053406270920952177823171831352541214)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 303509810398960585 250345846460195146 108158286744328717 255938842782534386) (.w4 36243315634937870 5419993410112550 352687716238166 112246090678469682)) (.seq (.w4 87752691139025402 192462348631083442 192886365107328382 184863422041232754) (.w4 113651232281791602 303509544355566982 308568023448232230 4961914698932510))) (.seq (.seq (.w4 193592036665920846 88279190699840878 234122754013465050 302236563278988986) (.w4 52428466125342158 115338243855813298 184442120114340694 299846916388758146)) (.seq (.w4 308568023681409458 19495901492519198 96196811391573846 130255064561551346) (.w4 128286101261717166 186697763844461766 48211852137927862 298302523329938414)))) (.seq (.seq (.seq (.w4 304348663900771858 150137413150773418 99298847248025561 121956844134794722) (.w4 225638296435494286 14715835785740842 150097448338392070 185845006572258326)) (.seq (.w4 87758304507010278 96057169107683762 184723582200252918 155028242740876650) (.w4 113651232110351494 299846912094052994 308568023681409458 125652006471278878))) (.seq (.seq (.w4 86026707865510081 209208885690960850 77625020621953535 274658453504198778) (.w4 86344594500553126 277891971157789306 194012269281744222 82579338424551390)) (.seq (.w4 38070596554785821 112246090678469582 30051205431494954 131804529876993506) (.seq (.w4 198800315975797966 184719033695674654 112103308792501610 308570411579416802) (.w4 189367983735120514 298337402996990282 219586749996177 297309857563477398)))))) (.seq (.seq (.seq (.seq (.w4 307583668440203902 63411354658736434 186693988642002270 184866694642865334) (.w4 289008196080997742 78723815804122 114631738923745450 307726046710664354)) (.seq (.w4 84796765629385850 109425340934196310 61433801556167686 68188857431033734) (.w4 94085426976589558 192466995915851158 186694199021606262 189368065339626678))) (.seq (.seq (.w4 262264852966214714 82826848902780038 114209066870671239 262405375797429238) (.w4 34551944598585610 19923428002040998 37788026371506330 112241065636074658)) (.seq (.w4 307584308451936962 184723586399543594 308570411579413866 299846912094052994) (.seq (.w4 110136188099305906 184866694642863166 38921475809580398 129971674178716462) (.w4 122934357374599174 1627300852343042 17805360411119270 193027106963133802))))) (.seq (.seq (.seq (.w4 186553238262719106 110136196693827914 352451716351879 37788065032241594) (.w4 127446564000435682 110410743673328802 204850833961715958 87189878447611610)) (.seq (.w4 49752246221211314 62418993846879630 252275923063998194 192886365114795786) (.w4 184866694800544054 186693967168083310 123325200339899574 115724061719861414))) (.seq (.seq (.w4 87931619485358246 205691144208719121 92958165500364498 193168110614810174) (.w4 109429287916084510 80753827096893242 132364314557091321 132507761978311494)) (.seq (.w4 80714566833742226 186691291281301922 87186927806780598 113654784056299126) (.seq (.w4 184866694805529154 298295174677730670 80757619658400038 110412603544640873) (.w4 207659055378271238 5424670430141030 37506551384179734 260299656249410610))))))) (.seq (.seq (.seq (.seq (.seq (.w4 50322132604488378 87189556318372258 192605126265605750 193168089192404350) (.w4 113651232110351734 193027106963137090 67768783855624834 130296880555434270)) (.seq (.w4 99996109404053037 277889394317530418 50315801779571682 62981939494061478) (.w4 294778691786704634 92958595019246294 130260261504486966 155028216854285670))) (.seq (.seq (.w4 308570411579413638 303509544355566986 30192044974776606 92964298703446006) (.w4 127300917348997890 204846839626664634 107039340588637490 49752254811145906)) (.seq (.w4 62418998141846926 193449551307015922 193027106963133638 252273882843256202) (.w4 252312821107070134 87758304494557949 60589024234899890 96203296856415306)))) (.seq (.seq (.seq (.w4 132508230129747974 155028217026119986 308570411579413638 186553238262715782) (.w4 310821481357058378 72271635971873795 4996182988856395 121956754096200794)) (.seq (.w4 209209616014576818 193587428210712994 193027106963133810 114387131876185274) (.w4 114914854434839605 88456327043418682 19493669031315654 115764360242727666))) (.seq (.seq (.w4 184445147988823206 113651232180079730 193027106963137090 299846993698297018) (.w4 67774204104352178 310821691616856566 185845006572257606 35717774994377846)) (.seq (.w4 193592036665917581 4968752281621870 209208971634084866 88456326841174586) (.seq (.w4 98589640738933158 254105295707767766 352009110363158 112241065566733362) (.w4 87752691139025402 192462005033699762 192886365107328382 112103051058943346)))))) (.seq (.seq (.seq (.seq (.w4 308570411579413698 189227246246761862 89729260882305354 298295174830826114) (.w4 28781097882782319 130401003197104546 81983119700987314 193592114049124658)) (.seq (.w4 184866694913660274 298583843922056558 62389591579238686 302240140767988690) (.w4 47639795782354698 122941817734503514 126877373576192398 262272008514505934))) (.seq (.seq (.w4 186416288941675654 303509544239830202 252309200553582886 93981342853959165) (.w4 98729261771328225 108297662882283783 37790732412452874 19497813687864430)) (.seq (.w4 277893590418131694 9219841019414974 72271636162087342 192461253449419374) (.seq (.w4 184863422040839298 193875307031106758 186553238262719106 252275630874501414) (.w4 35721288380653854 50315801979068121 294776587121526174 252838769862575586))))) (.seq (.seq (.seq (.w4 67772799484363766 299850704550565214 232817059490111922 114634191212577506) (.w4 236940213963787454 236371951089158938 65234091674503978 209209499915979118)) (.seq (.w4 9219823985957354 93663811478424538 277891971360294294 186412724119213406) (.w4 189367992324920506 110271183027767798 193027106963128826 185424945975724626))) (.seq (.seq (.w4 303509509992810802 299843287245857054 187119907590054530 243268199674059559) (.w4 106327183236203898 101969981916251186 82826969209834614 184727069820914258)) (.seq (.w4 113654560785765738 303509544246780482 89723608700494118 298752571522491010) (.seq (.w4 209208112637871853 208609979346001986 108306823983469722 128423312576154194) (.w4 302979515319127106 0 0 0))))))))
def a20 : List (Nat × Nat) := [(372,26919787863907121143352166133186830350),(1066,23386847569628660459633837639845585753314228027436),(213,2821326055479316689870211006424577975209500702),(1663,2854777171283209820818762275299126729880633374),(586,862822384017541327405753918623845651213382166509314915942785112981534),(2119,34064753536047580907654532563867025438),(619,328066599644470722858782783627690196189212),(624,22016176818483234092289461204167810568155138637840),(1810,10060709061557904863800513900421232),(812,15129490809610310358397659190737704203990788308760463364331525892536025118),(1805,5517216548290891321781136050495502),(2147,281787865192904559228526641433670331826206),(667,328066599644495482566373536408602317013036),(65,50059285902040255025152418962391738377644442255390),(481,41874840162334230325061827457611743262),(2122,2687518854883907358150803519944773402922074142),(427,344400153256752530756746285884071155499038),(2152,5633574099245827462633371917316940962446281109010141086672993747728930144604946118301521478210221756188922544688177012093783897878396939)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 98729261771325701 277892022697394690 187116385790661762 189368211481889950) (.w4 262264359031736822 87187323039978630 303502461777413806 192464204183966902)) (.seq (.w4 298583685007215042 239720373321539914 111959977066830338 5419499477210894) (.w4 34270731613570070 112241095700845730 60167937017848226 192467631506393538))) (.seq (.seq (.w4 192886365115848034 262267730671637874 186693967167296646 298583843922056374) (.w4 310821481137512734 92960222860976427 123364128983780287 49753947079904474)) (.seq (.w4 49329986569968386 185845006572257434 50322132604488378 192464156821490866) (.w4 296187947855975554 194016044519462086 299846912094049458 113373150331478450)))) (.seq (.seq (.seq (.w4 67768032247745014 47639795607380266 123364030199569498 115760469205787082) (.w4 262269938211293490 299850704556070022 67774204104352178 52991582556234026)) (.seq (.w4 63124008432372670 19494794325855342 243126959721351918 50316317195968218) (.w4 93944934276727046 298718808807510186 184442351940995754 113651232178114870))) (.seq (.seq (.w4 186697763919176258 298302368945345718 47647432230930310 122941950874419346) (.w4 185423477125876742 252838417633190090 298583684792131882 308570411579413854)) (.seq (.w4 310824633752558878 299846912094049458 63832518269575602 5138372409205023) (.seq (.w4 302237516691348410 262272115888819742 186693967167296646 71144923269665974) (.w4 200767853355146798 65938779875904442 50596679741278162 203578694667536118)))))) (.seq (.seq (.seq (.seq (.w4 128283837781975226 82833115187973662 192462559160765010 194012338029007158) (.w4 125896037982310071 85641366609661014 184862399731402342 110132777790805118)) (.seq (.w4 121563158765961782 258327051008806481 121530143365600950 352069214601542) (.w4 185851706756104198 86062746062097526 50033695428118594 62698604758107086))) (.seq (.seq (.w4 132367372395284206 192460463371392826 187119529706722434 17803981862802622) (.w4 60171166991719710 48767032261414582 303509810459910438 299846907799082166)) (.seq (.w4 67908729776480898 68048987332484598 101967538080646542 41735655535217314) (.w4 195138495705579522 115760061120973830 184723826890180338 187116394380858730)))) (.seq (.seq (.seq (.w4 186553238262715786 48488108626482366 299850481083417966 110277238948045442) (.w4 17812404288293946 62598888665849118 230320664516042817 82264594675732066)) (.seq (.w4 111255512209491690 186412676932634354 48907756943119546 299850481316070762) (.w4 62602414767678082 62848503450109481 63833554347167266 5110950052697274))) (.seq (.seq (.w4 219487734747432266 262267842275646486 81243218225075334 113789761987478362) (.w4 63686765157877754 209209499873909422 106750903295481674 69175110547474322)) (.seq (.w4 93662024730746358 190071830181512598 192886365114801882 193871780929281310) (.seq (.w4 110273601178899850 81985245768518226 186412500774487726 284081092088632518) (.w4 258327131390583174 99434374919425210 7670457479403322 86905418484221698))))))) (.seq (.seq (.seq (.seq (.seq (.w4 106611918082213262 112241258765685922 115478586061294786 195560626494447498) (.w4 60174491200590998 132510034144597174 76795353601222 207661898547135322)) (.seq (.w4 105627223881616154 106753141117753146 40188247433086710 192466995917424022) (.w4 193168089192404350 194012518417636638 189367992324920506 185427608866064978))) (.seq (.seq (.w4 109429733461426830 353770018772794 185847124026001830 23014335399529406) (.w4 81985245768523658 184723861249925510 262270019889075562 186693967167296646)) (.seq (.w4 85190580876547254 65375206957323810 55663203552790442 248192761933923874) (.w4 50597834198062278 194716270168181198 91980953309742542 96337282764048666)))) (.seq (.seq (.seq (.w4 82825912538697394 296187672856699270 48488108623991986 303509505456801134) (.w4 308570411694629194 197674347444209395 70441125372827906 50316278507439646)) (.seq (.w4 62700730804536734 209210195655984890 89862494839578910 184863421964948830) (.w4 186553238269793478 101832052359138662 310124283432732406 207659064078306414))) (.seq (.seq (.w4 52987718066569882 192462434598456538 193449572766651774 186694169023159582) (.w4 5105499670385846 108305488312729602 295343278200655246 262270019888418226)) (.seq (.w4 120684232542983302 209211965298250934 48767032339662578 308576055037332638) (.seq (.w4 123401078630064562 69033733130754733 70159774737958278 70864299912005498) (.w4 52990604346329386 187114410044624562 120688175316931770 18507170872331843)))))) (.seq (.seq (.seq (.seq (.w4 29906744365875510 208080408780538178 185286566334234630 5137079419347438) (.w4 249739122147263954 126034146807187710 92966124220260326 60171660855676482)) (.seq (.w4 48488108508384614 192467627144447342 193168089192404350 308570411579416802) (.w4 310824633752558878 299846912094049458 297170996175282610 50598143327966466))) (.seq (.seq (.w4 256637758584849306 132507731942776250 187116364419108226 186834713355291806) (.w4 35398843544183218 298583998306520538 267720330089144650 214896780840054)) (.seq (.w4 297314431703647082 80017304457773694 192886601261318650 193027106963133638) (.seq (.w4 110273523869360770 298583998306520538 65237908674683210 68612160581994886) (.w4 190073724044249702 212621366179208922 86765767627053413 99290308853040150))))) (.seq (.seq (.seq (.w4 185850783407080498 112240837850373746 184723826882713498 112103308792501610) (.w4 308570411579416802 228806443536812534 228776829883450833 80013035542220162)) (.seq (.w4 189371776189142150 124764863727215026 308568418656388442 57317785173434698) (.w4 229757628482783014 303923286931341766 90988807074549174 86914098606835314))) (.seq (.seq (.w4 86345024030836102 50316510475650174 192466995915855178 187116196812100738) (.w4 186553229679856798 113508149549012230 111255915905093078 193027106963128826)) (.seq (.w4 132506838630598682 48206397533130114 308568023692807634 299850330996803810) (.seq (.w4 109429146269681939 55803520320870098 99856441377097154 353370662700054) (.w4 34270731705060102 233931674 0 0))))))))
def a21 : List (Nat × Nat) := [(751,84743477659572815100589434893438804094),(2119,5172527018072009533673115080597577),(582,345753804823008019492403990285948645924898),(2121,507604383469278384318587355166),(941,16991718492949565899725803154378935806808903893021),(1510,862820738161460180533020151243515973514538872825707887593672013250604),(568,279063113326134258812016105359752279900190),(580,21376747492874373165940927860282869630784558612510),(1784,13340896283127704509480415451912438752882638910179412677880526270272841566997119718716421346985505620571695087645)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 102394466554418337 78745118067854010 303784095668833974 193168089192402014) (.w4 112103051058943350 113651232180084962 124485046774600966 48206397283181186)) (.seq (.w4 80018412835906114 1619166351756983 17807336234097686 310824633752558878) (.w4 80046888294621478 97884493143810469 55383214633720118 190073724044249702))) (.seq (.seq (.w4 194012338036088538 85189111941630454 36241997149967906 86906522257656226) (.w4 99292297342289294 111817469984312050 274234398609578294 253823485567371962)) (.seq (.w4 193168089192400330 187119529631487350 96056074131541150 52397899933222918) (.w4 121675927672396822 124625487742706122 48203669991001562 310828159920313478)))) (.seq (.seq (.seq (.w4 299845018122261766 109430824343019814 11754885425594674 20195831727070482) (.w4 1760110025703982 123506412444519810 244257670074668262 191756363386522358)) (.seq (.w4 192886365114801882 89725927885706438 184866694642862786 77623855784236398) (.w4 64252807435454626 184863421964944838 77763699733138442 208790306812005730))) (.seq (.seq (.w4 121667612397469962 208823047313753606 82124114790653941 55802764367170650) (.w4 86905409877640642 260299656309965874 254245698039389542 96900498953933954)) (.seq (.w4 184866694642863570 60453001736590702 38922396229895574 109423403878386806) (.seq (.w4 297311657413902486 263530996606632574 48625856757308474 296187930675711450) (.w4 310828159854384326 189368065339495602 80013074029420978 17806653366935882)))))) (.seq (.seq (.seq (.seq (.w4 254283347805805854 112241258730424965 95076654014865930 50316514746108102) (.w4 187113499484947854 277853850228954298 60454604643175542 121667720015052806)) (.seq (.w4 1627301108321318 244253280687955834 254245204116445854 192886601261318650) (.w4 193027106963133638 89729411097367730 80013074003725374 310827855085112786))) (.seq (.seq (.w4 267930954358496315 233701456430171665 199075795121146970 110557648735374774) (.w4 68616790615726530 113366518718858610 214557713598712378 184439878057264586)) (.seq (.w4 296185465357406518 189368065339888834 60308120531306502 99856063421548610) (.w4 86767670242249630 99292950228960706 96900498889448522 92292076291034590)))) (.seq (.seq (.seq (.w4 204846826754606085 121669154338838850 252982784528419950 49331305265044462) (.w4 352966875218074 185851019543118898 277894724289498570 50315492554114546)) (.seq (.w4 99293311000840614 254246046079978226 110270263931636418 192886365114930526) (.w4 112102140561528178 262273726371796166 186693967167296646 299845017923166642))) (.seq (.seq (.w4 286438416227311910 66219305659205754 98730000288257618 190067513562564558) (.w4 184863422040448730 82685458490004874 55802764367136695 86905409877640642)) (.seq (.w4 260299656309965874 69457375828843878 48206393071569198 192886364980839382) (.seq (.w4 262273726371799266 186834708950619270 97041236545312006 250443973567778258) (.w4 186978865227434210 246930796587491970 36246146088373602 37788026395099462))))))) (.seq (.seq (.seq (.seq (.seq (.w4 28499648693863374 124203357009286306 277894419434638454 86766819853797978) (.w4 50317068735154374 121669085624993158 99293302456261122 96060223065492210)) (.seq (.w4 192605126428659162 193308835278296194 184866694730682678 186694199096317294) (.w4 71567974292198658 52856077421191602 298580291779369934 206505162133542082))) (.seq (.seq (.w4 70723433573195534 234260201556084118 214275856212101878 52855007973542574) (.w4 113648942967756126 303506168402354754 80016905114683894 299845018013734086)) (.seq (.w4 85752397124673830 271837540650649778 269448057039423322 50602009968188794) (.w4 98730498539194790 94088974608041934 190068097637091962 184863422040448730)))) (.seq (.seq (.seq (.w4 97041236443337926 123464082376820722 77056143664421234 111120886393243807) (.w4 201327594976775554 17240842759506298 213754114146630 37649930277683202)) (.seq (.w4 185846883507831850 69457375986523366 48206393071569198 184721761000162262) (.w4 308570411680994666 189368065339626678 80016905090959862 124491570721395910))) (.seq (.seq (.w4 184866694627795274 298582662772233582 109432263117611650 186414558111534466) (.w4 109426001035498682 100138135386129414 271697172381375030 82686386158246206)) (.seq (.w4 234260966206278810 5419898702990342 185845006572258326 100278705559768182) (.seq (.w4 104640970505390682 49752237640583958 98448886070708646 96060222874389254) (.w4 192605126217108630 193308835278296194 308570411680992370 189368065346311558)))))) (.seq (.seq (.seq (.seq (.w4 250444544609552886 303506099676580066 264805626946063826 238587412488462630) (.w4 36247657919220742 37788026395099290 260299656231191502 277894591145512322)) (.seq (.w4 49752237648710114 98589615014479246 71568786047047626 80016905270926658) (.w4 184723826950081014 112103308792501610 308570411579413698 298583843922059906))) (.seq (.seq (.w4 219092839861715 32301669535654410 50320642183726158 184583089604597066) (.w4 193168089199875202 186834713246504314 262264853107119366 290518639343768710)) (.seq (.w4 186693967047369170 306598690792054031 112240562971150226 67908729806883666) (.seq (.w4 68048987332485642 123464039445105782 111114461356562206 120544031958567290) (.w4 111957778042651038 193167835789465882 110136123501122934 37788026379371542))))) (.seq (.seq (.seq (.w4 124207862303064631 19917749850409254 68048102560959446 101969981826466766) (.w4 112240837849582282 110275804339700902 113651232185586818 48910080571020474)) (.seq (.w4 1762579461508574 48769347447360898 310828005417094610 262273460256052574) (.w4 241823468372825222 79166918176350730 97609928634206158 99011731889424686))) (.seq (.seq (.w4 270329779467782350 26952047234188161 17944899708198138 32165016773922250) (.w4 352687683207278 260299656226210866 69598113310247586 97603627947328990)) (.seq (.w4 121667612409273294 192605126283042062 186978792218367106 193027106963133638) (.seq (.w4 303506095381226114 48487876567305690 298583732261031378 28080909610880058) (.w4 251005317016788710 233799830 0 0))))))))
def a22 : List (Nat × Nat) := [(1803,191584050508061799062862506701945851987973517951762505),(385,335269941476641009771013298654355197966141778366636096),(666,371922848145484097086898731377550496674675541631123498),(1903,15200986406583046135953),(493,57903085249272588914733535092970707766516860055055081490062466590201541558318),(884,507604381809062410485472968734),(1859,5131962198864706192824121066397834),(676,3359421062344447050445629438121576345816968506004544241706),(483,3322641169363665717845029109469968925410118767072137789482),(494,1563334790136303944068885116618907937871855518587458502702),(1920,5132038960517866695080511507128474),(297,4158295105149088155686666240278558),(1783,941219849092978622136195092273433776818429184221420199574988446197371413798682635)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 59461728592141277 91980815675755558 193168089200659486 1621842101867698) (.w4 59502663922031902 4582461712302229 59465301843051306 79168039383535050)) (.seq (.w4 191756363371054774 184723861373132506 113651232185849194 189367992325051786) (.w4 124624534261014962 308568422951617902 124483023664914762 298575859544031278))) (.seq (.seq (.w4 193027106963137154 60731080328906395 121670365714914974 230182499531293090) (.w4 112241069783589486 263538753070237338 193168089200657574 184866694732125562)) (.seq (.w4 186693967277004142 48769347308560818 308570742162787806 274615303257923914) (.w4 68611589490673966 187112691987717462 64782493965814450 70869707095214242)))) (.seq (.seq (.seq (.w4 14714762200287534 65232390886989122 64952431833976266 93670155151149462) (.w4 190071830181512598 112103295899737818 262270019883311330 194012544195040390)) (.seq (.w4 124628824991143098 303502865481663854 41873176186523010 310820231344754138) (.w4 308570742162787806 284263692811572574 85786824313080773 80997059608644570))) (.seq (.seq (.w4 205130853050517895 50596645386390478 108440844050958734 123886784458328570) (.w4 64391079802642050 50315926351842342 186834708944456070 72130434625506782)) (.seq (.w4 205548637291448703 123927744513116230 123958350531466418 82691424126176701) (.seq (.w4 85501419424255430 72129554131652042 97183008927847610 205656446357932882) (.w4 249739121920770226 8659137368235330 71212715933914 38070635209228306)))))) (.seq (.seq (.seq (.seq (.w4 185844139020452914 284222783064972518 123640355545877890 124767586736866470) (.w4 124483796702004578 310827893743231270 193590288772701470 193168093494973570)) (.seq (.w4 310863344226476258 110415682833944509 89727568471591610 184863422041363838) (.w4 144754423262286954 109002006233716066 91412389697621082 97186200199698714))) (.seq (.seq (.w4 145459429176838702 48488499504287774 96620707470181742 352382765040890) (.w4 259028354518417422 215401416828848714 192603670323206046 113651232180084962)) (.seq (.w4 104925417706562114 50316909911673386 49611482997261714 193726675333614010) (.w4 192464406043496762 17631789036278070 72691920176611342 111683647599348802)))) (.seq (.seq (.seq (.w4 193027033848944206 184863422040447170 17241796190048283 112526264378269682) (.w4 263813412126261882 86348069304338198 50315565586908810 194294757861950866)) (.seq (.w4 50034850831209746 182470889034548618 184863422040446318 26640500126715842) (.w4 113227709709353834 275782953419082778 111114182024955550 108156817801154318))) (.seq (.seq (.w4 19774826351756382 17381081959564046 117164665849184746 184723582123578770) (.w4 184160670893937770 60449386257515918 90706842447711142 223004462368490910)) (.seq (.w4 182470888999555130 145597387821618542 184863422037956662 192603584468028510) (.seq (.w4 90003215314489283 91980350895917062 58907866849941546 193726683923810038) (.w4 62739377018312030 237636870500850349 253541057251706614 201188571211433990))))))) (.seq (.seq (.seq (.seq (.seq (.w4 218079634000255310 145877338130552082 48203669991002166 145600235440902202) (.w4 112100809121011906 308570411579416802 53271989133707182 65233357055396598)) (.seq (.w4 49611483010763394 90706833857513914 155168992981222814 155028216970941506) (.w4 65276495794869382 191621531631818597 120261654870954062 70301843723980862))) (.seq (.seq (.w4 50174450141432742 49611483010763290 50737417253357398 193027033848944002) (.w4 66117076738839902 52715443134602257 50316377327476742 212729444735976850)) (.seq (.w4 22025539420492998 111683101927997454 155168786955048938 4051844409529410) (.w4 110410777981292489 193449585608301310 184019877571531062 250164190548496451)))) (.seq (.seq (.seq (.w4 243132629207944258 184019886163562566 50174450141432298 87610600523499946) (.w4 155168992980698510 155028216970941506 146616106910684294 92678163760749681)) (.seq (.w4 210477386047264746 210513765596468578 117313542311841797 39343753913633270) (.w4 95774659235747826 210474384998079058 39900325640472882 493120246317682))) (.seq (.seq (.w4 111678025487156138 66082742826502602 184723582081766790 308570411579413698) (.w4 98730142055208094 49753358617609622 49892966564431234 193027033848944002)) (.seq (.w4 144754148357379422 156152702640824962 193027033848943970 227784442156782726) (.seq (.w4 111115573534459130 103937424732000270 95774659027605490 92680122416568914) (.w4 215401416801979494 48488525173954462 186974170714670442 184305157822944454)))))) (.seq (.seq (.seq (.seq (.w4 91552938244773022 155168992980960662 192464406163035202 138245019147637046) (.w4 243127380603372006 184863422041363838 138984186239718506 273948309771752802)) (.seq (.w4 91698103759084374 139408279949871778 193874825934341474 259028354488271350) (.w4 212731287178644582 184159244922723646 58901651877333434 49752229092198954))) (.seq (.seq (.w4 50174428621112726 310824311602353538 193024864925324638 186978792210895158) (.w4 310863344226473158 283278865135902577 151929514113697973 237221160737246294)) (.seq (.w4 183034706564416034 169523491056063206 168679104800559814 167412510332359450) (.seq (.w4 166286640489370422 165442258507993950 164597885116683138 163894223443923886) (.w4 162909082499617726 162346166905148370 161361021665874930 160657364287951882))))) (.seq (.seq (.seq (.w4 159672219048547362 158405585947399642 157842464189913558 157275627180459354) (.w4 17808272493187330 188242113808637354 247209927443813614 172198920654495150)) (.seq (.w4 119137030760237066 211778434965362 178948723644104718 173748334504381506) (.w4 111683647540762058 192746121545454834 156294884431041898 191900305013805390))) (.seq (.seq (.w4 184582922003353922 113651159165768642 262273795087213122 258047319683569006) (.w4 68188938808133834 94225279656594394 50597895217415590 239329976770561434)) (.seq (.w4 49892966564432990 70968060876162 155028216998862058 171392115490362502) (.seq (.w4 15974720731415117 54543664549006402 109423833168808398 12884637795945014) (.w4 33394490 0 0 0))))))))
def a23 : List (Nat × Nat) := [(1877,12369371985862710852317710540589806610281539331748830786996152587503632426),(609,410085670265642131736012552453079038593485087884427328),(686,5531202837121308952339081899054017318018875427),(1030,42540184505249993614796473288909987875),(1723,11115386933307445319582282020954156),(1040,371192738952788073984729035556838508473180658120335395),(588,348491517778331650762819039090275693772938),(2208,7563894716039223123998),(2012,40213305167599156474950753897215705105),(1217,318538527217259250076006585656626488352802),(254,5224707923373431617365605582944690489064007663535379481357477473428094320850448555739742087279841816031581964528547537356044458738696198)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 267190875438646265 285068354905378910 184439787845786654 55383536815773030) (.w4 50316665089099242 39477464812029330 95637928955674626 155028135389897270)) (.seq (.w4 262264608229624926 260295056487289990 33707296341435010 633552808509450) (.w4 171351317482112058 48207265005639018 296191461004611838 272261306603640162))) (.seq (.seq (.w4 237776929425789050 3026296449205254 48207264870370618 112103308792501602) (.w4 109292076529557730 193726683923811238 260434724383031442 9785986526419138)) (.seq (.w4 35119894064471326 352267064646886 171351317482112050 149781077966263658) (.w4 183736426973562498 36240919024702558 153201438383344786 39481545117076150)))) (.seq (.seq (.seq (.w4 35115156543701950 218080681921675542 308149960053427318 192886365039301986) (.w4 296185465365271922 262273795272805534 71483468617070 155028216998862058)) (.seq (.w4 99437307408651398 211740025927962806 147427155663978770 261565194167454018) (.w4 193449564169115006 153198646794591518 493085971518818 208963355478655914))) (.seq (.seq (.w4 267191347872864497 71989392242053282 110415558458544250 104925688360801634) (.w4 17246254392739222 223006498136065186 112666001012364638 493253475245286)) (.seq (.w4 280384788624376746 59606919923305558 133772569941711434 109423828853788474) (.seq (.w4 9642646209495406 149817601263868634 110135066870874626 193029469240364066) (.w4 70300220168144262 153194287277475730 308568422978094442 196264425709180258)))))) (.seq (.seq (.seq (.seq (.w4 50879477695321370 155028216998856098 13866038017070214 108340586579427338) (.w4 13026105550380565 18507411612041582 151930712274829586 96343119595640314)) (.seq (.w4 296187934970942818 310822078362225822 193726683923811238 184863422040447170) (.w4 352687694875182 32721472491946918 108270622709324994 91691073100906986))) (.seq (.seq (.w4 111261293297341706 187116291304524742 111958220369758838 87612486190699830) (.w4 50316909866190222 260297453079692690 48488744200375398 153194248718456398)) (.seq (.w4 11198047199626602 192465320944140290 193027106963132726 283204795466061154) (.w4 148413464755110554 111959908348141114 191054256623918310 187116622011239526)))) (.seq (.seq (.seq (.w4 106755275709418654 50879477567784342 87612486190695842 11194542393197966) (.w4 192465320944140290 48770214959190326 48488744150831358 296187922193912582)) (.seq (.w4 290274447803063867 14289040754412086 267190514850529682 637890703196378) (.w4 38076802885550090 265079357850190898 218080681921683350 189787928372775762))) (.seq (.seq (.w4 153197426994519610 171349380324328802 184721353112361154 187119529706722662) (.w4 310822078362225822 104922372581563678 50879477567784342 155028216971593122)) (.seq (.w4 36522483187160198 137297376330711042 96056520624900662 193163673826824462) (.seq (.w4 113654560710006134 152034857766163770 258466933554610450 267190772345016526) (.w4 288302409402354754 14144553646753222 36803078724455462 351850183852426))))))) (.seq (.seq (.seq (.seq (.seq (.w4 33003943924662286 112103308792501606 193029469052674274 193726683923809830) (.w4 89725790410446174 258433833404533850 22314049487176134 212866694633168298)) (.seq (.w4 40884465865785750 212212207125574 33848390333169678 44127436775424002) (.w4 151371073622573974 192745627626570242 112103308792501610 111258755013221662))) (.seq (.seq (.w4 111963507604004726 147564311054456982 252556380044466710 98736833614252950) (.w4 192464427395122582 48629486060769590 255096101558493762 224657987425339742)) (.seq (.w4 288307516160672250 109423828968342982 352966875218950 189086487328392242) (.w4 193168089192404322 193029469055292790 189933888555779622 34554311330172014)))) (.seq (.seq (.seq (.w4 113652692432260106 104922982522358466 50174450141438594 184863422040446338) (.w4 89729565587607818 296184619314258486 148551354771214435 89723161851924578)) (.seq (.w4 104922982522358466 192464427395122582 308576428826497334 84381163314682962) (.w4 36239905432965219 119275113919881130 193308835130839138 193029469052669042))) (.seq (.seq (.w4 111962468308946010 106752853193857174 296191448171879434 193726683923811238) (.w4 310824384616666462 147601015983120962 49048146450384253 243265180371715078)) (.seq (.w4 222297794300284010 111961175402947070 104364555024537750 193308835385641462) (.seq (.w4 113654560710006138 49611483205673538 50174450148903846 184863422040446338) (.w4 308182490196546954 261561693734634513 137293953435238450 109425349325948906)))))) (.seq (.seq (.seq (.seq (.w4 108439791903901202 193027106963136738 137295731483383783 70525747142410) (.w4 119275113919881130 57921613461395430 111259820088825982 252559618535397566)) (.seq (.w4 153619566445272950 112661847680157026 191197717117084214 84378045119010070) (.w4 106752161702021958 50315170409548710 192464427395122562 112102140561394782))) (.seq (.seq (.w4 308570411579416802 184866694915755042 44265896904988014 128570617027036426) (.w4 46233568465322426 492591946727994 184578223178449822 130957420575659138)) (.seq (.w4 15558412772412502 42715225745720586 44127436744491566 22308303042314518) (.w4 227229473293671494 13440861896377798 189231038700915750 60448441419236310)))) (.seq (.seq (.seq (.w4 50316665225416170 96901229097983706 48628794443763342 38917276425724482) (.w4 194012479607606922 187119529706458750 84377903327155330 38954990622154014)) (.seq (.w4 259027645859305133 36241017795576734 193308835278296194 193027106963131506) (.w4 44262814310761703 284786265508348774 110268503108945186 186694164728059230))) (.seq (.seq (.w4 18088128187536574 247246473388039454 89727134765488145 231409027290696170) (.w4 22314436128604210 493193285147718 111957743822242730 310819294972282086)) (.seq (.w4 189227443813555486 184723874257372118 68189729203623274 50316665225416170) (.seq (.w4 113651395388972762 130816966574672578 89729565664281958 84378002053336706) (.w4 218865890 0 0 0))))))))
def a24 : List (Nat × Nat) := [(599,507613450523750083015190585378),(313,296746995454952122755193807286548876754975),(1669,2810212433375658530004073080654048146886074402)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 234965100221896725 192466995785698038 96900498880140486 308570939731021454) (.w4 192601827768733314 99997220879442146 31036574114974566 110415416724098138)) (.seq (.w4 106758179109801450 131100958331702006 76633861559125446 111253931705436954) (.w4 66750448079410358 109707756316067242 20900146350197826 67063721919977714))) (.seq (.seq (.w4 3307874558084502 110307007382228030 108440423112841305 129690151925614583) (.w4 50315969484625078 216949868491114918 3310696201127946 120965458298608710)) (.seq (.w4 109423828853788062 36803521094681606 234821570950397962 112241065636074658) (.w4 192886365036550678 113648942968411506 193027106963137154 48628794431048182)))) (.seq (.seq (.seq (.w4 130957704063027906 84376107972895298 37056315607029090 35115165167058962) (.w4 277889596236436642 96197064827536790 207665420518362638 263108826835524810)) (.seq (.w4 48206590613985814 193590288722494422 193308835278296194 308570411579411570) (.w4 193027106963137154 84376107972889078 258436384789960034 9788413015687366))) (.seq (.seq (.w4 32721893399010498 22172749338443794 125333590316483178 31456063572352934) (.w4 113651403837474142 191755379889998882 189368177006810506 130542500909353718)) (.seq (.w4 3313204619973986 40503102994062622 129692986424630509 52005308978895170) (.seq (.w4 49187754571533726 96905184688932210 254664586148384398 60449764214511634) (.w4 277891971157789286 113651232186111326 184866694915760706 189367988029822318)))))) (.seq (.seq (.seq (.seq (.w4 192603236479997322 130681928475282582 286577946618962146 14288598244729298) (.w4 186693967089435026 254665419606630867 99156503562882134 129691139607561914)) (.seq (.w4 229622075135822302 34275224263263686 27656039629524074 9782327070228490) (.w4 112240838002807970 192886365107324030 113648942968411506 193027106963137090))) (.seq (.seq (.w4 89725927878890674 304630281511701654 84378002053339670 40503085917872770) (.w4 54537445380130605 98729330420159926 72446831992571430 38070596554785821)) (.seq (.w4 260299656250196942 72410973468429430 126602658690960798 184442352141141118) (.w4 193308835278296194 308570411579411570 130536758780693538 130681928475284834)))) (.seq (.seq (.seq (.w4 207344243913466082 32581869109321582 5137096566177814 184723826835659366) (.w4 193027106963133802 310679090265227311 126602658756625874 263108826835517486)) (.seq (.w4 184440466585618934 262273795272805490 84376108030956678 12846285039146338) (.w4 3308020347116926 9643853174084738 22629441972935966 34692905648980997))) (.seq (.seq (.w4 184582844775989250 109286080829396338 54678539368043643 108476728609802218) (.w4 178671655439242169 179656800679039914 179798203888113058 105345061809591287)) (.seq (.w4 187535862395117110 176136276115657718 173323532094477182 171071650674053934) (.seq (.w4 169101265705308910 167412364304258390 165441979335512710 163893815422423634) (.w4 162345655804301862 160656754402988538 158264156969701834 52853534831087998))))))) (.seq (.seq (.seq (.seq (.seq (.w4 111394411612670678 155590050198656378 155027087393493310 177968187049055034) (.w4 184866694798316742 178389901274453358 172195755303703946 91973535810521594)) (.seq (.w4 129096790354629474 125326941752729822 6403811531882670 73347353215546) (.w4 33003935541428238 174585926140370186 9645498086658498 120970784094750986))) (.seq (.seq (.w4 286618837971049178 109143509295636542 113651227815382110 188945380428027058) (.w4 196686165620233574 131098463025959966 48769536465896802 38776539143283266)) (.seq (.w4 184723805376155266 193027106963133802 88596394312140326 277887706271910378) (.w4 101544986298619230 86907419928757638 194012338033855098 189371329520143998)))) (.seq (.seq (.seq (.w4 47640912280258910 193162303912746074 184866694627923322 271138658163594606) (.w4 13162350339490694 13863624009908590 32863202111193094 71483321949466)) (.seq (.w4 193168084897438994 109291698570990966 184866694627918074 102248183199536494) (.w4 111113116908194114 25368803254670522 296045247411454154 125333444369646274))) (.seq (.seq (.w4 19219379718390470 42995884876569078 16537266925273818 492591946858946) (.w4 285346264840864674 254667463788004138 122652989538769262 18086912663554682)) (.seq (.w4 277892022697395278 187116377200596098 189368181301910814 48488065545999754) (.seq (.w4 130676246266061266 84378002053341762 110132958281671298 83812225988594747) (.w4 6125347072446038 22592058452810822 198654922685483486 122654308362559666)))))) (.seq (.seq (.seq (.seq (.w4 8656461592069070 351863082516670 185844925002744890 95774826595687654) (.w4 184721314382809546 112103308792501610 130821192874003614 304627773283435886)) (.seq (.w4 308570931141611146 310821318045011582 284893550740447458 36243298457158986) (.w4 80575332481304762 193167835738086794 186697317166421366 32729464593290430))) (.seq (.seq (.w4 13723019658855430 30619098890567682 193168084897308042 266102741254346102) (.w4 183029436471902513 128567090803709658 102251839119754486 186691746610219250)) (.seq (.w4 122656721985672382 128534213900436598 110416722316826686 30618527895066866) (.seq (.w4 27656284582906962 11189135003419718 32862205678911498 35121908475298730) (.w4 40181113666470898 104928806499975262 191756363399366858 192886365107461850))))) (.seq (.seq (.seq (.w4 189365625798462578 89862378937849226 8797684397318610 186410666921758110) (.w4 130535508761579146 130676237676254562 296184619255931458 193027106963137154)) (.seq (.w4 36239922613355979 185844924999468090 122654312491588838 304631982347198574) (.w4 193168089192404318 310822211323237750 48769536361565822 308570931141349006))) (.seq (.seq (.w4 259423673217255774 122654321266328562 14425642066452590 131106267104739414) (.w4 130676246189248138 192605126260625022 308570411680992370 193027106963137154)) (.seq (.w4 264523013772052831 246647145014298786 190068780672685514 187116196811839054) (.seq (.w4 50174450141431478 49611483010763538 223000098682112630 50034850831211154) (.w4 121603466 0 0 0))))))))
def a25 : List (Nat × Nat) := [(509,348489191548211863416587445812158077698160),(514,3359421809537136818786508183851055825417497114785688191008),(11,2920949262573942160721277343637518),(160,18943791084975056286424109933371064351),(1310,168798997459351904414144677247480848662542),(1627,2312474501606628035292129646600221),(1860,116744569373577353160797109608522976375812198007808014),(202,73445019408021227928659858060942352413),(599,61964532534619867978473506),(927,87529604438455752065325452967586434719441964974379758514755065614609659691032)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 155028216912745857 64248250526274694 57070608641330815 153900534545320762) (.seq (.w4 94647732696716642 277331077494836038 130677504637475590 189791158309427882) (.w4 49611483090456190 50174450099095078 223000090091915794 50034850831211154))) (.seq (.w4 155028216971593098 130571165522662534 48629503352967461 265045360109487454) (.seq (.w4 111961295595707490 34559688456741354 113651421164410210 50174450101068354) (.w4 239330904418485686 226518510120405434 90990185862466674 192464427394598278)))) (.seq (.seq (.w4 257445621630439734 72979816098371518 6827338139240958 130537342620074158) (.seq (.w4 192602583609837346 310822078180691038 50316665056200230 192465320882013586) (.w4 308568427302424886 305472189629892075 55421263830650698 29239267647488305))) (.seq (.w4 36243328519838949 49049761356258466 193165602413678874 113654560710006134) (.seq (.w4 55380633357321590 6403811304736234 192465320944140290 308569518224118070) (.w4 28788776062657154 238206000991243354 196123679584754706 260297410136708378))))) (.seq (.seq (.seq (.w4 48203695820047334 14144386060977110 193168080480044582 113651232110351734) (.seq (.w4 193029469240369730 50316909911673182 50737417270527378 50034850831211154) (.w4 8374076158576010 223006498136065038 53309965298505054 149959189281571361))) (.seq (.w4 278170259248057410 289435142535973238 134057102770242050 277190899495669890) (.seq (.w4 267618121818512318 187116196811836518 104922432711105822 223000064321325842) (.w4 113369688454141278 280984871635717150 50174450105780002 273390814495475142)))) (.seq (.seq (.w4 73537573266169435 6832054133002450 205550423913463982 189651932622167750) (.seq (.w4 59329194491451446 64249470270906162 296187922008180166 109292076529554626) (.w4 104921642335937154 56085420312299146 50878914926544262 111401025677886882))) (.seq (.seq (.w4 193726675333614010 70967899914422 155028216998862058 113400856993010822) (.w4 57353616826375921 195696953107877702 253683529772112150 305472945505246614)) (.seq (.w4 14289049227168254 193449555509051794 308570411579413698 50174450141438594) (.w4 101544986267944506 111401025671333254 193726675333614010 56124715065611614)))))) (.seq (.seq (.seq (.seq (.w4 38069883590214029 185852007397916950 112239222979894502 72980258368198590) (.seq (.w4 192603446933660138 113651408271641694 262273795087213122 50174450141435246) (.w4 155028216998860162 53272598990886022 34270683422886238 112103308792497126))) (.seq (.w4 267191081783563635 259591118713228322 225254995223317594 64389774143195510) (.seq (.w4 192745627619104098 151474609235367274 110833102106984642 192884818958289722) (.w4 48348023826092198 112103308792894818 50316287155314914 49753801037251986)))) (.seq (.seq (.w4 87612486190695810 192464427394860430 184866694634475830 267190513738421614) (.seq (.w4 271697116545880230 252843490007520566 50316909921506658 87612486190695826) (.w4 192464427394860430 231692349183562038 183312758343797850 31460727924657206))) (.seq (.w4 196123679584750554 190066401103910354 32865628767721038 8801988106067174) (.seq (.w4 53272598990884674 113651232180082018 262273795087213122 98729493496010094) (.w4 50879477567784342 36521633959183778 192465320944140290 266595001482547510))))) (.seq (.seq (.seq (.w4 91837196435134750 187116196819571994 201436662420540446 240170265581782442) (.seq (.w4 200908556593731862 60452461532612770 94647732639696278 49611483010763538) (.w4 90706859628104310 239330904370906526 49892966564432990 184863422040446338))) (.seq (.w4 64248250603999518 196546557786883483 151646973970680102 14285042000396482) (.seq (.w4 113648852641057814 50878915169821250 111401025832813986 193726675333614010) (.w4 154183560077186398 72136545271125346 150240659919898627 72132504953626546)))) (.seq (.seq (.w4 266634075952061626 184581311289297058 193029469125153986 99714041702451606) (.seq (.w4 223000064321325894 87612486190699870 184863421907666318 226201860568059722) (.w4 226520073536342158 190071963107527702 14150012664745078 154182632290455370))) (.seq (.seq (.w4 186978792143132002 84381609810138310 49753801045379610 50737417270527362) (.w4 50034850831211154 8374076158576010 260434724383031614 184863422040447170)) (.seq (.w4 48485557284965506 278133942339570422 261569244395276450 205551648109562634) (.w4 189647173793291198 280984206040964698 52004462685522178 187010643695569950)))))))
def a26 : List (Nat × Nat) := [(927,191584963556279888076195979451518022786200550834249752),(345,2810174321750583667306072209598050353806057545),(207,47190758225688995795033384373853569036),(1942,37453834296395768132263675765449441453938794709130),(1372,106389051204305367440023581),(223,389309947586014514969834494218154467868676),(701,34231779186567036190658337333377048610),(1427,13915605830100463564444822467552536730035022270380138458995925914173407370),(512,9087153402998815994098885988589632),(344,41874860551207585230379914870643040290),(1328,2339653067747706599623643738355685453883621117439926227331516380037595398100529506806954232347457150985437218)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 33).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 34 then (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa10a01ae835c86a20d3f194a2a3c5438a7d14ea29905318a31141e27704ea09ce127a24b846a88ab108c209c3cb06300c1a17c82f505c20a8c150029f853e0a7a14f029d853a0a7214e029b85200a3a145c09c0135 else 0x288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407) else (if page < 3 then 0x290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447 else 0x298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487)) else (if page < 6 then (if page < 5 then 0x2a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7 else 0x2a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a841507) else (if page < 7 then 0x2b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa41547 else 0x2b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac41587))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x2c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c7 else 0x2c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b041607) else (if page < 11 then 0x2d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b241647 else 0x2d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b441687)) else (if page < 14 then (if page < 13 then 0x2e105c1cb8317052e085c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c8 else 0x2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970d2e185c2cb851709) else (if page < 15 then 0x2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a else (if page < 16 then 0x2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a else 0x30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a else 0x31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a) else (if page < 20 then 0x31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b else 0x32166428c849908320e6418c82990432066408c80990031fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc)) else (if page < 23 then (if page < 22 then 0x32966528ca49948328e6518ca2994432866508ca09940327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910321e6438c86990c else 0x33166628cc49988330e6618cc2998433066608cc0998032fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c) else (if page < 24 then 0x33966728ce499c8338e6718ce299c433866708ce099c0337e66f8cde99bc337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c33366668ccc9998332e6658cca999433266648cc89990331e6638cc6998c else 0x34166828d049a08340e6818d029a0434066808d009a0033fe67f8cfe99fc33f667e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b8cf699ec33d667a8cf499e833ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0339e6738ce699cc))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x34966928d249a48348e6918d229a4434866908d209a40347e68f8d1e9a3c347668e8d1c9a38346e68d8d1a9a34346668c8d189a30345e68b8d169a2c345668a8d149a28344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18342e6858d0a9a1434266848d089a10341e6838d069a0c else 0x35166a28d449a88350e6a18d429a8435066a08d409a8034fe69f8d3e9a7c34f669e8d3c9a7834ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50349e6938d269a4c) else (if page < 28 then 0x35966b28d649ac8358e6b18d629ac435866b08d609ac0357e6af8d5e9abc35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98352e6a58d4a9a9435266a48d489a90351e6a38d469a8c else 0x36186c2cd851b08360e6c18d829b0436066c08d809b0035fe6bf8d7e9afc35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb8d769aec35d66ba8d749ae835ce6b98d729ae435c66b88d709ae035be6b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad435a66b48d689ad0359e6b38d669acc)) else (if page < 31 then (if page < 30 then 0x36986d2cda51b4936906d1cda31b4536886d0cda11b4136806cfcd9f1b3d36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d else 0x37186e2cdc51b8937106e1cdc31b8537086e0cdc11b8137006dfcdbf1b7d36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4d) else (if page < 32 then 0x379a6f30de59bca37926f20de39bc6378a6f10de19bc237826f00ddf9bbe377a6eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e3cdc71b8d else (if page < 33 then 0x381e7038e069c0c38167028e049c08380e7018e029c0438067008e009c0037fe6ff8dfe9bfc37f66fe8dfc1bf737ec6fd4dfa1bf337e46fc4df81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b26f60deb9bd637aa6f50de99bd237a26f40de79bce else 0x38a27140e271c4d3898712ce251c493890711ce231c453888710ce211c41388070fce1f1c3d387870ece1d1c39387070dce1b1c35386870cce191c31386070bce171c2d385870ace151c293850709ce131c253848708ce111c213840707ce0f1c1d3838706ce0d1c18382e7058e0a9c1438267048e089c10)))))) else (if page < 51 then (if page < 42 then (if page < 38 then (if page < 36 then (if page < 35 then 0x39247244e481c8f391c7230e459c8a39127220e439c86390a7210e419c8239027200e3f9c7e38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d271a0e339c6638ca7190e319c6238c27180e2f9c5e38ba7170e2d9c5a38b27160e2b9c5638aa7150e299c52 else 0x39a47344e681ccf399c7334e661ccb39947324e641cc7398c7314e621cc339847304e601cbf397c72f4e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7274e4e1c9b39347264e4c1c97392c7254e4a1c93) else (if page < 37 then 0x3a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709cdf39bc7374e6e1cdb39b47364e6c1cd739ac7354e6a1cd3 else 0x3aa8754cea91d513aa0753cea71d4d3a98752cea51d493a90751cea31d453a88750cea11d413a8074fce9f1d3d3a7874ece9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d14)) else (if page < 40 then (if page < 39 then 0x3b2a7650ec99d923b227640ec79d8e3b1a7630ec59d8a3b127620ec39d863b0a7610ec19d823b027600ebf9d7e3afa75f0ebd9d7a3af275e0ebb9d763aea75d0eb99d723ae275c0eb71d6d3ad875aceb51d693ad0759ceb31d653ac8758ceb11d613ac0757ceaf1d5d3ab8756cead1d593ab0755ceab1d55 else 0x3baa7750ee99dd23ba27740ee79dce3b9a7730ee59dca3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e3b3a7670ecd9d9a3b327660ecb9d96) else (if page < 41 then 0x3c2a7850f099e123c227840f079e0e3c1a7830f059e0a3c127820f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd6 else 0x3caa7950f299e523ca27940f279e4e3c9a7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f119e223c427880f0f9e1e3c3a7870f0d9e1a3c327860f0b9e16))) else (if page < 46 then (if page < 44 then (if page < 43 then 0x3d2c7a54f4a1e923d227a40f479e8e3d1a7a30f459e8a3d127a20f439e863d0a7a10f419e823d027a00f3f9e7e3cfa79f0f3d9e7a3cf279e0f3b9e763cea79d0f399e723ce279c0f379e6e3cda79b0f359e6a3cd279a0f339e663cca7990f319e623cc27980f2f9e5e3cba7970f2d9e5a3cb27960f2b9e56 else 0x3dae7b58f6a9ed43da67b48f689ed03d9e7b38f669ecc3d967b28f649ec83d8e7b18f629ec43d867b08f609ec03d7e7af8f5e9ebc3d767ae8f5c9eb83d6e7ad8f5a1eb33d647ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea73d4c7a94f521ea33d447a84f501e9f3d3c7a74f4e1e9b3d347a64f4c1e97) else (if page < 45 then 0x3e307c5cf8b1f153e287c4cf891f113e207c3cf871f0d3e187c2cf851f093e107c1cf831f043e067c08f809f003dfe7bf8f7e9efc3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f709ee03dbe7b78f6e9edc3db67b68f6c9ed8 else 0x3eb07d5cfab1f553ea87d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f493e907d1cfa31f453e887d0cfa11f413e807cfcf9f1f3d3e787cecf9d1f393e707cdcf9b1f353e687cccf991f313e607cbcf971f2d3e587cacf951f293e507c9cf931f253e487c8cf911f213e407c7cf8f1f1d3e387c6cf8d1f19)) else (if page < 48 then (if page < 47 then 0x3f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f893f107e1cfc31f853f087e0cfc11f813f007dfcfbf1f7d3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f653ec87d8cfb11f613ec07d7cfaf1f5d3eb87d6cfad1f59 else 0x3fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa93f507e9cfd31fa53f487e8cfd11fa13f407e7cfcf1f9d3f387e6cfcd1f99) else (if page < 49 then 0x4030805d00b20154028804d00920114020803d007200d4018802d00520094010801d00320054008800d001200140007ffcfff1ffd3ff87fecffd1ff93ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff31fe53fc87f8cff11fe13fc07f7cfef1fdd3fb87f6cfed1fd9 else (if page < 50 then 0x40b0815d02b205540a8814d029205140a0813d027204d4098812d02520494090811d02320454088810d0212041408080fd01f203d407880ed01d2039407080dd01b2035406880cd0192031406080bd017202d405880ad01520294050809d01320254048808d01120214040807d00f201d4038806d00d2019 else 0x4130825d04b20954128824d04920914120823d047208d4118822d04520894110821d04320854108820d0412081410081fd03f207d40f881ed03d207940f081dd03b207540e881cd039207140e081bd037206d40d881ad035206940d0819d033206540c8818d031206140c0817d02f205d40b8816d02d2059))))) else (if page < 60 then (if page < 55 then (if page < 53 then (if page < 52 then 0x41b2836106ba0d641aa8351069a0d241a28341067a0ce419a8331065a0ca41928321063a0c6418a8311061a0c24182830105fa0be417a82f105da0ba417282e105ba0b6416a82d1059a0b2416282c1057a0ae415a82b1055a0aa415282a1053a0a6414a8291051a0a24142828104fa09e413a827104da09a else 0x4232846108ba116422a8451089a11242228441087a10e421a8431085a10a42128421083a106420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee41da83b1075a0ea41d283a1073a0e641ca8391071a0e241c2838106fa0de41ba837106da0da) else (if page < 54 then 0x42b485650ac215742ac85550aa215342a485450a8214f429c85350a6214b429485210a3a146428a85110a1a1424282850109fa13e427a84f109da13a427284e109ba136426a84d1099a132426284c1097a12e425a84b1095a12a425284a1093a126424a8491091a1224242848108fa11e423a847108da11a else 0x433686690cca198432e86590caa194432686490c8a190431e86390c6a18c431686290c4a188430e86190c2a184430686090c0a18042fe85f90bea17c42f685e90bca17842ee85d90baa17442e685c90b8a17042de85b90b6a16c42d685a90b4a16842cc85950b2216342c485850b0215f42bc85750ae215b)) else (if page < 57 then (if page < 56 then 0x43b687690eca1d843ae87590eaa1d443a687490e8a1d0439e87390e6a1cc439687290e4a1c8438e87190e2a1c4438687090e0a1c0437e86f90dea1bc437686e90dca1b8436e86d90daa1b4436686c90d8a1b0435e86b90d6a1ac435686a90d4a1a8434e86990d2a1a4434686890d0a1a0433e86790cea19c else 0x4436886910ca218442e885910aa21444268849108a210441e8839106a20c44168829104a208440e8819102a20444068809100a20043fe87f90fea1fc43f687e90fca1f843ee87d90faa1f443e687c90f8a1f043de87b90f6a1ec43d687a90f4a1e843ce87990f2a1e443c687890f0a1e043be87790eea1dc) else (if page < 58 then 0x44ba897112da25a44b2896112ba25644aa8951129a25244a28941127a24e449a8931125a2494490891d12322454488890d1212241448088fd11f223d447888ed11d2239447088dd11b2235446888cd1192231446088bd117222d445888ad115222944508899112a22444468889110a220443e887910ea21c else (if page < 59 then 0x453c8a7114da29a45328a6114ba296452a8a51149a29245228a41147a28e451a8a31145a28a45128a21143a286450a8a11141a28245028a0113fa27e44fa89f113da27a44f289e113ba27644ea89d1139a27244e289c1137a26e44da89b1135a26a44d289a1133a26644ca8991131a26244c2898112fa25e else 0x45bc8b7516e22db45b48b6516c22d745ac8b5516a22d345a48b4516822cf459c8b3516622cb45948b2516422c7458c8b1516222c345848b0516022bf457c8af515e22bb45748ae515c22b7456c8ad515a22b345648ac515822af455c8ab515622ab45548aa515422a7454c8a9515222a345448a85150229f)))) else (if page < 64 then (if page < 62 then (if page < 61 then 0x464a8c91191232146408c7d18ea31c46368c6918ca318462e8c5918aa31446268c49187a30e461a8c31185a30a46128c21183a306460a8c11181a30246028c0117fa2fe45fa8bf117da2f945f08bdd17b22f545e88bcd17922f145e08bbd17722ec45d68ba9174a2e845ce8b99172a2e445c68b89170a2e0 else 0x46ce8d991b2a36446c68d891b0a36046be8d791aea35c46b68d691aca35846ae8d591aaa35446a68d491a8a350469e8d391a6a34c46968d291a4a348468e8d151a1a34246828d0119fa33e467a8cf119da33a46728ce119ba336466a8cd1199a33246628cc1197a32e465a8cb1195a32a46528ca1193a326) else (if page < 63 then 0x47588ead1d523a947508e9d1d323a547488e891d0a39f473c8e751ce239b47348e611cba396472a8e511c9a39247228e411c7a38e47188e291c4a388470e8e191c2a38447068e091c0a38046fe8df91bea37c46f68de91bca37846ee8dd91baa37446e68dc91b8a37046de8db91b6a36c46d68da91b4a368 else 0x47e28fc11f7a3ee47da8fb11f5a3ea47d28fa11f3a3e647ca8f911f1a3e247c28f811efa3de47ba8f711eda3da47b28f611eba3d647aa8f491e8a3d0479e8f391e6a3cb47948f251e423c7478c8f151e223c347848f051e023bf477c8ef51de23bb47748ee51dba3b6476a8ed11d9a3b247628ebd1d723ad)) else (if page < 66 then (if page < 65 then 0x48849105220243f487a90f121d2438486c90d5218a430485a90b1215a4294850909d21324254848908d210a41f4838906d20d24194830905d20a241248229041207a40e481a9031205a40a48129021203a406480a9011201a402480290011ffa3fe47fa8ff11fda3fa47f28fe11fba3f647ea8fd11f9a3f2 else 0x49289249246248b491492252442487490c9211241a4824902920123fa47e48f891ed23d247948f091dd23aa47448e691c9238246f48dc91b5236246b48d291a1233a46648ca9191231a46248c2918122fa45e48b6916922ba45648aa9151229a45148a0913d227244d4898912d22524494890911d2232444) else (if page < 67 then 0x572c9aa5561ad6f4a7ab3cd581a56c4a6caf9d68a2a59565a953d2992a365b8a9c252a925355a7cb6e536e287d5784b0f55f4aae44c6899456e4a70d59dcb13d2acad515036b74925f24b7496c92cd25924b0495e92b9256a4ac495692a9254a4a8494e9299252a4a449469289250a49e4936926924c2495 else (if page < 68 then 0x4f90b19d388ac934f7c9a95617ab0a4ed4b5ad409a6cf4aca9efd6c3ac31586c9db95d1a5f94d30ab796492c7a58dcb4d12f8a7655710ad355fc25f5565e98a13af29525566a1dd5d82c7f5676a5e5694ad6354e2b0c13e6a6d74be899e13052db44cc0991132e2cca57b895c92bea5e64c3694d1411aaf8 else 0x2a544cf89c9155ba7e14c06aa0165d25f34cfaa30d3bda5ee58d0adfd52125c44a5e9c99390a65d5a00b7113b8293457bea4a93e9278558f2b2913892707)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9508 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-9508)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 33, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4385) : wantedMask i=outRhs i := by
  by_cases he0_34 : i<2176
  · by_cases he0_17 : i<1088
    · by_cases he0_8 : i<512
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
            · have h := outPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
      · by_cases he8_12 : i<768
        · by_cases he8_10 : i<640
          · by_cases he8_9 : i<576
            · have h := outPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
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
        · by_cases he12_14 : i<896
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
    · by_cases he17_25 : i<1600
      · by_cases he17_21 : i<1344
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
        · by_cases he21_23 : i<1472
          · by_cases he21_22 : i<1408
            · have h := outPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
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
      · by_cases he25_29 : i<1856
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
            · have h := outPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
        · by_cases he29_31 : i<1984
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
  · by_cases he34_51 : i<3264
    · by_cases he34_42 : i<2688
      · by_cases he34_38 : i<2432
        · by_cases he34_36 : i<2304
          · by_cases he34_35 : i<2240
            · have h := outPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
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
      · by_cases he42_46 : i<2944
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
    · by_cases he51_60 : i<3840
      · by_cases he51_55 : i<3520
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
      · by_cases he60_64 : i<4096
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
        · by_cases he64_66 : i<4224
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1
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
