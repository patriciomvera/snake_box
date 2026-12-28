import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x4b01250490121048011d043410c042c10a0424108041010103fc0fe03740db03680d8035c0d403400ce03200c503100b202b80ac029c0a2028409a02540930248091024008a021806f01b0064018005d016c05a015c04f013404c0114043010803f00f003b006c01a00640180058014 else (if page < 2 then 0x870219086020e081c20007f41fa07dc1f407c41ed07b01eb07a81e707941e4078c1e007281c907201c707181c307081c107001bf06f819a06641970658194064818e063418c062c1880610183060818105b816d05b016b0598164058415f05781570514144050413104c012f04b812d else 0xbe82f90bcc2f10bbc2ed0bac2e90b342cc0b2c2ca0b242c80b1c2c60b142c40ac82b10ac02af0ab82ad0a982a50a902a30a842a00a7c29e0a7429a0a602970a542940a4c27009bc26e09a826909a0264098c262097825b096025509482490920243090824008f823808d423308a4226)) else (if page < 5 then (if page < 4 then 0x121448311f045b116045611504531114444110c442110043e10f043610bc42b103040b102840910203fc0fec3fa0fe43f80fdc3f60fd03f10fc03de0f603d00f2c3c80f1c3c20f043c00ee03b20ec43aa0ea438b0e283890e203870e183370c183050c103030c083010c002fe0bf02fb else 0x15cc56d15b056b15a854e153454c1528546150053f14f853d14f053b14e853914e0537148851f146450e143050b1428509141c506141450214044fa13a84e913a04e613904e113804d813504c212fc4bd12f04bb12e84b912e04b512d04b212c04ac12ac4981250493124048f1238488) else (if page < 6 then 0x19b866b198465b19606571958654194c652193064a192063d18d063318c863118c062f18b8629189c6261880618185060d183060b181860017f45fa17e45f217b05eb17645d317445cd17285c817145c216ec5b616cc5b216c45ab16a85a916a0598164c5901638585160458015fc577 else 0x1c987231c8071d1c687161c507131c487111c2c70a1c247081c1c7001bd46f31bc86f11bc06ef1bb86ed1ba06e71b986e51b906d71b486cc1b2c6c81b146c11af86bb1ae46b71ad86b21ac46ab1aa86a81a986a41a8869f1a7869a1a646961a546901a386891a0c68219f067719d4674))) else (if page < 10 then (if page < 8 then 0x1fd47f41f987e51f887e01f747db1f687d21f447d01f3c7ce1f347c81f1c7c61f147c41f0c7c21ef87bd1ef07ba1ee47b61eb47ac1eac7a81e5c7931e4878d1e307871e147831e087811e0077f1de47781ddc7761dd07641d847601d7c75e1d687591d607571d587381cd07331cc8729 else (if page < 9 then 0x23e88f823d48f123c08ef23b88e523908e323888de236c8d623548d123408cf23388cd23308cb22f88bb22e48ac22ac8aa22a488f22308882210883220888121d487421cc87221c487021bc8602148850213c848211c846211483420ac80720047ff1ff47fc1fec7fa1fe47f81fdc7f6 else 0x27b49ec27ac9e9278c9e227849e0277c9dd27709db27609d727509d0273c9c826f09b926d89b226c09ad26ac9aa26949a0267899d267099b26689982658995264c992261496f25b896d25b096b25a895c256c95a2558955254c950253c94d24f493824bc92e24b492c24ac92a24748fb)) else (if page < 12 then (if page < 11 then 0x29f8a7d29d8a7529d0a7329c8a7129c0a6f29b8a6c29aca6a29a4a68299ca662994a64298ca622984a60297ca5e2970a5b2968a522944a4f2930a3f28e4a3628d0a3328c8a3128c0a2f28b8a2c28aca2928a0a272870a15284ca122844a10283ca0e2834a0c2828a0728189fa27bc9ee else 0x2c2cb072c14aff2be8af82bd4af32bc0aef2bb8aed2bb0aeb2ba4ae42b8cadc2b6cada2b60ad62b54ad42b4cad22b40ace2b24ac72b14ac12b00abf2af4ab92adcab52accaab2a8caa12a7ca9d2a6ca992a5ca952a4ca912a3ca8e2a34a8c2a2ca8a2a24a882a1ca862a14a842a00a7f) else (if page < 13 then 0x3068c113024c073014c032fecbf32fc4bef2fb4beb2fa4be12f64bd72f54bd32f44bcf2f1cbbf2ef0bba2ee0bb12e8cba12e7cb972e3cb8d2e2cb892e1cb852e04b7f2df4b752db4b6b2da4b672d94b632d80b5e2d70b492d1cb452d0cb412cf0b3a2ce0b312cc0b2f2c98b122c40b0d else 0x3630d8b3628d883618d84360cd8235f4d7b35d0d7035a4d563550d51352cd443504d3f34f0d3734d4d3034acd2a348cd21347cd1d3470d1b3464d173454d123438d0133e8cd83358ccc3308cc132d4cb3329cc9f3274c9b3204c7f31f4c7b31bcc45310cc4130e4c3130bcc263078c1c)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x3968e593948e503938e493910e4338e4e3838dce3638d4e2d38b0e253890e233884e1f3878e1d3870e1b3860e133848e0b3828e09381ce053810e033804e0037f0df737d8def37b8dea37a0de73790de2376cdd83744dbf36f4dba36d4dad36a8da83694da33680d9e3670d993650d93 else (if page < 16 then 0x3f98fde3f6cfd43f08fc03eecfb33ebcfa83e50f923dfcf7e3df4f743d74f4e3d30f443d0cf423d00f393c9cf253c88f203c74f163c44f083c1cf043bf4eeb3ba4edc3b64ed73b50ed33b48ed03b34ecb3b24eb63ad4eb43acceb23ac4e7a39e4e7839dce7639cce6e39b4e663990e5f else 0x4bfd2f64b952d44b112b94ac92a74a892964a3528349c9261494124248e5221484520047c51e8477d1d147151b846bd1a5465d18945f117545ad15c453514044cd126446510d44190fe43c90e643710cf42cd0ad42a50a642950a24281097421d086421506d403900c4015004400cffa)) else (if page < 19 then (if page < 18 then 0x51b546c51ad4675199465519146351894615181455513d44e51354475119444510d44250f543c50ed43a50c942f50b942c50ad42a50a542450214075019405501140350094014ffd3fd4fed3fa4fe13f74fc93974e4d38a4e0937d4dc53654d713544d193394cc132a4c8931e4c51307 else 0x547151b544950d5431507541550354054f553894e153814df535d4d653554d453254c452e54b552d14b352c94b152c14ad52b14ab52a14a4528d4a252854a0527d49e527549b5261494524148e523148b522948952214875219485521148251f547c51ed47a51e147751d947551d146e) else (if page < 20 then 0x59c166d59a5664598d661594d64b591d645590d63e58e962e58b162a58a16235871617585560458095fa57b95ed57615d757595d256e55b556c55af56b55a3568958155cd57055a155d557155855515525541545550d53754d153354b1528549d52654955245489521548151f547951d else 0x5dc576f5dad76a5da17675d8d7625d8575e5d7175b5d697565d557545d4d74f5d197455cfd73a5ce572f5cb97295c897215c056fe5bf56fa5bb96e85b956c35b096c05aed6b95ad56b25ac56ad5ab16ab5aa96a75a8569b5a4568d5a3168a5a1d6855a0568059fd67759d567359c9671))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x6251891620187c617184a6119845610183160b5827609181b606980f60298086015804600d7fe5ff57fc5fed7f45fcd7ed5fb17eb5f9d7e35f897df5f697d95f497c85f197c35f097c15f017bf5ef57bc5eed7b75ed97b35ec17af5eb97a15e6d7925e4578f5e1d77f5df177a5de1775 else 0x67919d367319bf66f59ba66d99b466cd9b266c59b066b59ac66ad9a66665993663998d661598465f597c65ed97a65e196f65b996a6599960657595b656994b651d945651193b64d192a64a5928648991b646191463818cc63058ba62d58ac629d8a4628d8a0627989d6271898625d896) else (if page < 24 then 0x6c61b176c1db046bf9afc6bddaf26b89ae16b7dadc6b6dad66b55ad46b0dabf6af5abc6addaa06a71a9a6a59a956a4da8e6a31a8a6a09a8069e9a7969dda6e69b1a636975a5a6959a47688da226855a116839a0d681da066815a036809a0067f59fc67e99f667cd9f267b19ea679d9e6 else 0x70f1c3770d5c2c708dc1f7061c17704dbf66fc5bf06fbdbeb6fa9be46f8dbe26f6dbda6f61bd16f35bca6f19bc56f01bb76ed9bb36eb9bad6e95ba36e89b976e49b8c6e2db876dfdb736db9b666d85b5c6d6db4f6d31b4a6d25b416d01b3e6cf5b3a6ce5b386cbdb276c99b216c7db19)) else (if page < 27 then (if page < 26 then 0x78a1e277889e1f7865e137845e10783de0e7831e0b7829e09781de0177eddf677c5df077b9dec77a9de97781dad769dd90763dd8e760dd54754dd507535d4374cdd29749dd1c746dcfe73f1cf073a1cd97341cbc7295c9e7271c937229c867215c7c71e9c64718dc627185c5b710dc40 else 0x87521d386ca1a385fe17785ba16d858615f84b211a839e0d3834a0ad81d6062816203080a20247ff9fee7ec1fa37e49f8c7de1f757dadf657d55f307c81f187c55eb97aade987a31e847a09e8079f9e7879c9e6979a1e67797de58795de537949e4b7925e427905e3e78f1e3278bde2c) else (if page < 28 then 0x8c3e30e8c2e30a8c263078c1a3058c0a3018bfa2fc8bee2f98be22f78bd62f38bc62f08bbe2ee8bb62eb8ba22e68b962e48b8e2e18b822de8b6a2d88b5e2d58b522d38b4a2d18b422ce8b2e2ca8b262c38afe28689fe256894625088ee23788d6228889e224888e222887a21b88561f9 else 0x8dd636d)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<1794 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 2, refAt (1792+i.val)<9078 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<1794) : refAt i<9078 := by
  by_cases he0_14 : i<896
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
    · by_cases he21_25 : i<1600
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
          · have h := inPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4024, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<1794) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4024, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 249429717927009285 157419676288877518 157560473895375266 20765425068511942) (.w4 71994279910641654 197813487082215662 124483667857180022 32440951083307426)) (.seq (.w4 4996788588184534 28077131074568210 139408185265423122 97462632742719398) (.w4 169241990307716098 160091940375958222 51444489097777614 42292910227785182))) (.seq (.seq (.w4 165583790569883962 42574393819073266 251716688297263834 169801087558289122) (.w4 145738808350674218 251435157370769790 250025463242365914 187110883889159171)) (.seq (.w4 10769460999165754 139407163247624666 169100947940513582 42996743709987322) (.w4 42292910234469570 145738808230744794 20197189007774078 15944906255962078)))) (.seq (.seq (.seq (.w4 10766896919413910 140952848764961442 209209250763704066 142921116434498110) (.w4 44544916364663110 201891726056819346 252274887791149338 170792636643738330)) (.seq (.w4 95357338653889930 52849188249738226 43278347537548690 42574406675006654) (.w4 118575253255161026 168397342115699690 98450320635007674 157560473895373594))) (.seq (.seq (.w4 250166200803988166 211463609479175106 218076988092777050 48206272740920026) (.w4 49616740004858526 169523469580175366 157560473895374894 45674518434484934)) (.seq (.w4 157137320686194626 222051581034306146 17247933883944821 181346311972913638) (.seq (.w4 250301625190777898 166569592913724102 169242007503968622 159110974141172502) (.w4 250166200612623046 52849544717736898 42715303077020870 247349750157608122)))))) (.seq (.seq (.seq (.seq (.w4 10067538769023666 237640044551145826 222051581034306522 20763136836048897) (.w4 183876511587961566 62421326180586530 61011571711609554 169242007397664366)) (.seq (.w4 169100947940512466 42855877374448370 43559942775834134 141935150801945810) (.w4 164738261831195234 73819821421040362 118435778368439478 157560065809256818))) (.seq (.seq (.w4 139262293996373703 17100131200339874 37512074896938226 24988542782472294) (.w4 84519637125107714 99858412844289986 41874563337099866 98591758332531542)) (.seq (.w4 85787129394957886 118435778368963782 168399953368521690 222048879489519662) (.w4 87753618801104477 63688139614133174 99997015622096234 157137320773616806)))) (.seq (.seq (.seq (.w4 237640456894618566 192918976714052282 13307254112459733 210191548380414590) (.w4 250759327125279434 166567905036933205 186413793536840314 98591758332529434)) (.seq (.w4 42855877401839030 42292910265403554 169801104738683314 157560065809255718) (.w4 143590088741818330 139261701104142098 170368697664737866 87332660336068202))) (.seq (.seq (.w4 142782479284768770 97885918908062702 188659425815235326 32722623562323406) (.w4 211129855312734 210191552679182450 10069505752236510 98451037960735474)) (.seq (.w4 237358668375724418 174163919749976490 42855877372615618 42292910252164910) (.seq (.w4 157141061638230746 157560065809259382 72270467706556875 99579343026290975) (.w4 188666224793029242 250301625222366318 186407110551077574 141939484423948022))))))) (.seq (.seq (.seq (.seq (.seq (.w4 174163919685618454 42855877396596450 168399953332474586 128283605909573678) (.w4 108581315403652038 250871825191997898 246470859122348730 34552043406823842)) (.seq (.w4 633320858780510 41448463816785926 144999611001672066 219377555736172634) (.w4 95635506370517037 53416755269928958 14708122095521230 27654918609502774))) (.seq (.seq (.w4 139266438459360014 188519792098480730 157701632162337854 160375253599193838) (.w4 85781829257462950 169801087558288862 76773685171523630 141934540987108366)) (.seq (.w4 80296425946026838 168681132059460994 168396019125258994 157141061647407990) (.w4 188628503168621510 41168595119572010 99720127785275418 189228264149945806)))) (.seq (.seq (.seq (.w4 41872454452971262 42855877396596394 168399953332474586 108581315317534766) (.w4 250871825191997898 141934540929700538 166535251527537494 141941374261985750)) (.seq (.w4 157137020194067634 168681535794383642 12709176679140082 217791621878318070) (.w4 139260365360398806 219908156107067298 124345253963434654 9781558445802966))) (.seq (.seq (.w4 80292251315145394 169523482480679278 60027590507172294 42855877365925182) (.w4 168399953332474586 128283605909573678 160232944131316678 168681535794385266)) (.seq (.w4 174166973338159858 27796479807036354 100703829754186470 173183236912907310) (.seq (.w4 157560065798773710 91414202132663022 42855877396597382 168681131924326534) (.w4 73819821421040362 144999684016506038 249636115732567654 95070314594635737)))))) (.seq (.seq (.seq (.seq (.w4 53411377969436882 14708122095521230 249598762405134342 16541540465839990) (.w4 98448903335117166 169100947940510486 164597524270876086 42434605603558122)) (.seq (.w4 214700130325562546 141934541071780610 42997632874513574 247349750157608130) (.w4 45392648346210994 76779930140216894 83954707284167694 98591758344854114))) (.seq (.seq (.w4 250445243674235342 160090815178282342 251149073974497926 99997032847444742) (.w4 76352980178371750 45389147852179846 108581315403779646 174166973338161610)) (.seq (.w4 168681131924331458 165442116773024326 42434605541298638 250868187366491314) (.w4 145738808350675314 40181000829243774 142784283106935570 145034231632298454)))) (.seq (.seq (.seq (.w4 140810758441338826 51024162292962614 124345253942205082 164736170034135322) (.w4 165442116773155398 169100947940512206 42996872547075238 42292910252164290)) (.seq (.w4 168399953332474586 128283605909573678 160232944131316678 168681535794385266) (.w4 174166973338159858 41307291574049730 16542609879138942 164628460926861974))) (.seq (.seq (.w4 195133792509952641 239749354489058098 85783796326011966 25689481546238086) (.w4 144185962927297366 186411963878021722 98591758332529434 160374699546055778)) (.seq (.w4 169801087558289026 247350931349114150 182365408888033970 9788065157287373) (.seq (.w4 80296301390138034 41872454451665262 118435778368963782 45392287590062966) (.w4 250164800563514382 97322981979396706 213353178 0))))))))
def a0 : List (Nat × Nat) := [(1793,20691289068293036402970875148334589674147715243047879547658272),(1782,8892253944680043585601),(1781,172883715090389042233034033641806383685643),(1138,8891848610816364912657),(71,8722025460060209900680953778520110),(1008,8891848610816364912686),(1139,8892172879886750916673),(1169,30907147364900090452970757614633041952),(1627,1557195828506512990030853687281510095971058101020774449156)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 13307322872304469 157141061677289474 169100900622998106 22453583504445378) (.w4 100703829753924326 250448118019982378 62985800700072594 164595518567159766)) (.seq (.w4 99856252410207202 94789488027568922 42855877396596858 76779934321673482) (.w4 174163425820478478 160374768187284418 141938917557738074 170367877393746258))) (.seq (.seq (.w4 73819821480284766 118435778368439478 168399953368521690 143590475289268270) (.w4 97883543819453778 41307136851414374 195170716488111214 23298520437428129)) (.seq (.w4 16678885052975846 124345254074322806 99996925390684442 165442116773155394) (.w4 160374768187283822 45390183031440090 49049267551407118 42996597669168566)))) (.seq (.seq (.seq (.w4 128287402553836722 250168541441104482 237361322749137750 98591758268043690) (.w4 157560065809912178 232427985668444587 1483277855555702 168678688145607522)) (.seq (.w4 169241990296965846 107706912535155406 65657188735582802 226804902888675346) (.w4 97888070826265234 103269046374406447 162342241216698769 250058263796716058))) (.seq (.seq (.w4 162623716193409425 103238577896231462 63689857633159806 48068614760500014) (.w4 95632594453206622 226800058113791274 98450672876849886 200063281207642902)) (.seq (.w4 42574393842143786 172479047032705754 98591418944525706 226835160924885682) (.seq (.w4 157134142358231193 181347496193790326 26817412988996498 31455792959915794) (.w4 4011999844041570 29063173961613322 86767356751452618 54256322615642298)))))) (.seq (.seq (.seq (.seq (.w4 47781856960906722 245803377129622266 169241990308500154 159106735007797966) (.w4 145738808306635258 774950658085246 181345577361676750 48490500845535274)) (.seq (.w4 157279320977251190 99295467185443526 65620334674645418 89018542384416622) (.w4 99011849050982570 31597458148755158 94932695243752318 31878353286662330))) (.seq (.seq (.w4 98874006228245270 54957991390151886 234403468962763642 104219239111396322) (.w4 16962099408210930 200059819404100070 169239838528967346 99295106386301646)) (.seq (.w4 161923335906331374 60594056860894374 95632590271874890 68333868178408938) (.seq (.w4 98028468991101682 69455842595377902 45671894149563870 52004501369947835) (.w4 167693830590367094 21184639554917026 123926013757427118 162624016826828150))))) (.seq (.seq (.seq (.w4 76636503861041110 84514474588702434 211002529565050130 492673554776146) (.w4 31878026808852482 169664189760082782 99295467185443526 26810502294968547)) (.seq (.w4 99156653741245238 159106735007797622 220046354118706342 218073595117898726) (.w4 103937935833371546 60588453165859738 98448903361729226 45671434595402918))) (.seq (.seq (.w4 774950669358610 176984231346117070 41874567630361302 47921761273811879) (.w4 167834568113456966 107172437073660930 108163943336968194 98447722252798918)) (.seq (.w4 45671206943396266 99156111501661714 83389725870723594 24282604894096266) (.seq (.w4 48345176324899502 42716406886238046 167694784056198358 42292940287840918) (.w4 157560065810568370 91411118324516006 161925951488460922 53272224387928754))))))) (.seq (.seq (.seq (.seq (.seq (.w4 211324565067729726 218072830643082434 101967430607241230 31602405900878742) (.w4 169664189779348226 169523473874752194 145876298761571078 160798161902703302)) (.seq (.w4 89544320531498462 225257305992399658 164176067637740818 198796613747020342) (.w4 41872368551924214 90003412721799918 48489006326285510 774950798070450))) (.seq (.seq (.w4 181345577361676750 169241629531242538 186376943732724430 174451257335418378) (.w4 169101231372442214 161923335960072238 61965747008636070 246085943179282890)) (.seq (.w4 104078587500496146 198798769833053098 161782598482465150 198828366361592998) (.seq (.w4 98305919471388001 63689895057656626 32159364373611390 98875174440075274) (.w4 169382732164174714 145738808306633478 108826159484178814 108725862383032282))))) (.seq (.seq (.seq (.w4 157279290964247102 216809396312838522 27235691369272930 234122079816848166) (.w4 37507758309705562 194014073049252866 71668012092154 234403468962763642)) (.seq (.w4 105767506097015778 97461232540385690 98448881886233410 168398510263964074) (.w4 66253450542780462 210898358279279453 201642914351354554 48484960254494553))) (.seq (.seq (.w4 89619451358546606 31561862477710689 234399229601186698 17102832600157026) (.w4 168676613585699650 200061369954276042 41874211137327794 31563116732290658)) (.seq (.w4 352717776689614 157274519058448386 48522279367676618 57920161586024037) (.seq (.w4 156715254300870998 169523482464162146 30611376556770115 29350919808155650) (.w4 247353538200667874 161780773121626826 165583575755068982 168395413588480046)))))) (.seq (.seq (.seq (.seq (.w4 31878004286260578 234405431533962086 169241977364089698 168398510205637326) (.w4 29310432153899054 17102604893749970 201609185908295354 2850830861796518)) (.seq (.w4 3166716091107986 31565783916286650 157275030177913294 123253885684355786) (.w4 203157444434923309 98168579286698190 26957411856748958 41166572406244486))) (.seq (.seq (.w4 633591432676142 31596538976075778 176978463290753902 168960506707773782) (.w4 99295467185443526 91412076123851502 161785291495376070 98591663802619446)) (.seq (.w4 122513068119888562 123215686091216094 60588010737965562 41875555409791754) (.seq (.w4 168678688145478058 32447084233789855 28077131074962222 134897507531424526) (.w4 53270735034583038 2607494160778614 187957821358018974 123215686091216750))))) (.seq (.seq (.seq (.w4 50174527430918978 171916092663596238 169805528740332746 17104928677501434) (.w4 165580689625122490 168675157734394354 169382732080286450 161782598416665350)) (.seq (.w4 157560065809258038 4016552648283747 31565783916417750 32306342450368902) (.w4 99295467185439546 62558180914399731 175431489147967114 156575238369251014))) (.seq (.seq (.w4 233980526340016786 98591758280103790 169523469579653846 157560065809258038) (.w4 223668963567272050 93666062012320514 71689627304842 234400496845394810)) (.seq (.w4 105767506097019802 168675789005458458 99295467185441522 145738808306635258) (.seq (.w4 172089497633624446 80434333056440533 248614987275638154 137293270557725562) (.w4 80471110916440138 0 0 0))))))))
def a1 : List (Nat × Nat) := [(1386,1140296420220303085832344991635716482964339820017626578960),(1130,1085430738625044545),(1757,280417097828259775686483949679869344194592),(733,14905924073644568518802),(1611,5815408591752730656819378001131968926833389209719669146260045026874445838769039384095240036632892320374571804682289304328205154453291038),(452,105179977806234551176372269),(1592,1605846955948231518282819143853819184244047889),(21,15129440245722666745868175235257071976469601697075994696547734443161550878),(1239,21270224080857965830237943984753352715),(1412,104501643076611652017096700492388753020607189277117389797457133598),(470,1477500819802001827821890234155584299993953263795839541280),(344,89767465044888917216141344),(430,2297255813909317251696728874269215207876460560),(1432,328066433491033142211720979738698468139040),(1257,1302356445351167008678791594001),(636,19480338265268262871072),(444,48049553885588383593281559164309147541075564691473),(1222,180358986792236555401322546293494815598710317851721760),(571,6681702728360080959046299946495035791915017134932434098296869285525504004)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 181346694124214777 169101269933822650 168398510263964362 27059237930602542) (.w4 222859756380422870 93666057848554366 194007467392041866 175429281422707450)) (.seq (.w4 105767351601011530 172054034186832922 168676613541003378 99295467185441522) (.w4 200063281205152494 201611260420625074 116888838589547331 91130133064128646))) (.seq (.seq (.w4 42715122658771302 93382164644691978 88737818942308462 172476001909016898) (.w4 118997169320039202 182751092628721714 169101269999096190 95214435388854986)) (.seq (.w4 62141504738101926 93662102063351730 3591638484060766 181342828646173146) (.w4 133212226983890746 161501200747534186 98871845976872942 62557828633401802)))) (.seq (.seq (.seq (.w4 168960158849503930 200061331299439302 62597806297649842 194009486159186509) (.w4 84374334193075406 107596938960247706 168675789005458458 168398510263962354)) (.seq (.w4 31703029585481774 169382732081467794 1483268177103622 175432743261903194) (.w4 169101248513774266 157560065809258038 123251729669360378 210902335623730201))) (.seq (.seq (.w4 232292062925884086 70392393171874 157558072790941814 168960158848586418) (.w4 2750704403321542 104219110254117126 92819210396568454 93661681343207614)) (.seq (.w4 232292483878554154 83389979245741262 248620016805419850 109004412494613526) (.seq (.w4 42012049501785026 168674775388587182 161923335970818802 157560065809258038) (.w4 242142908560545378 200063487321116478 157560065806636426 62598137029004018)))))) (.seq (.seq (.seq (.seq (.w4 109004468329192161 33143689248707618 168675789127881134 169101248513774294) (.w4 194009662278537930 98591418944524898 223670814843146862 171913842100734562)) (.seq (.w4 15558895040142234 156856713345963278 181345113672978482 4011518812816370) (.w4 168960158849503930 161780790301364934 157560065809258038 70477419088590))) (.seq (.seq (.w4 157562861894439970 210935475528209110 137297007028406865 171912154225645418) (.w4 168679628833495022 165583575848784374 166002876286439470 37788132809085618)) (.seq (.w4 145879266604680110 89582493124988058 169664189957603342 169241990307844474) (.w4 145738722401651466 168397470822895998 89582493063748367 171912154139003490)))) (.seq (.seq (.seq (.w4 188384530740478898 102534847404642734 123223107892480958 165582721056576906) (.w4 157417889507115842 200063276910187202 201611260420625074 99152642214757187)) (.seq (.w4 74104960059116110 31878353264773730 169799781888099514 248619926526298122) (.w4 109004412499331938 29344270996671426 168679018908554850 145738838342699762))) (.seq (.seq (.w4 201646491994100094 137714052647425169 98871081486585250 28084217954245522) (.w4 70388156662574 42855538044503238 25826272016663426 187960316837826610)) (.seq (.w4 169241990307320670 99295106386301646 89579426374291958 27062519287055526) (.seq (.w4 30616470417900242 31878001067098990 169382731959436122 41872480221465350) (.w4 176558175070098923 100844477269344978 161925951488460726 235386621292909234))))))) (.seq (.seq (.seq (.seq (.seq (.w4 28083281642589126 232428926269194258 159109754277397294 169382731972809078) (.w4 90567907889482502 98165139101913614 202596998317676502 25825529048667150)) (.seq (.w4 634175708007086 232428831779128218 71242797619658 169382732080289258) (.w4 100840749175081734 42997632787745318 163893944268954414 169101733854646934))) (.seq (.seq (.w4 159250539089039742 33290568711736262 159105008421896206 8766297906942658) (.w4 26951428774101538 233695456476336574 633591454696594 31596538976075778)) (.seq (.w4 71849672624374638 159249856202082310 157561689248830598 169101248513773942) (.w4 98448903361729226 89579426401553202 201612188146009254 20478930294969243)))) (.seq (.seq (.seq (.w4 25410342955715390 198798958823281742 3169670923752122 42996915536199694) (.w4 145879313830320942 186409902292275910 187960054777713562 32440010419410530)) (.seq (.w4 71242986488706 41874202559845866 101158100012569290 100282618034062349) (.w4 6545540921622778 28080214950478558 38774142292262930 36663372210837966))) (.seq (.seq (.w4 70641479254830 169241981707032042 100841414828692174 159249276447428658) (.w4 161923868562885446 33290568711738034 159105008421896206 8766933562102466)) (.seq (.w4 26951428774101538 233695456476336574 633591454696594 31596538976075778) (.seq (.w4 71853744247866222 159250491857242118 186411255154805586 157279282312188826) (.w4 169241990307844474 161921484774904526 89579426401553202 201612188146009254)))))) (.seq (.seq (.seq (.seq (.w4 101549663530947483 176560240853324206 201611608323855582 41872136532853682) (.w4 30618080062050730 30189164242862978 99295467185439502 233667093408713454)) (.seq (.w4 197424315857834926 98874109433287949 251568262609312202 493597059515098) (.w4 198759604976552434 100841410465301202 170506553240916590 198831742285190754))) (.seq (.seq (.w4 31455792896083729 27515100273645182 41872433042887370 106327827530941287) (.w4 183171806122411334 18507720698563542 202594777822071526 64669732943627006)) (.seq (.w4 175711744241106962 232294317761042482 198792636457354030 161219725896651614) (.seq (.w4 41872488884146642 169241990296965810 99295106386301646 170508404355566318) (.w4 54959991895725666 97883573964574318 28083311557280462 31596307047841810))))) (.seq (.seq (.seq (.w4 94226774386609990 66360558498810482 198933769161082890 167553097496858446) (.w4 145879588731946194 169664576442538490 145738838342701766 4014022840226174)) (.seq (.w4 93524916556070926 137892693372503238 186829017965861321 94083975287473034) (.w4 92821233418175458 106051339123624286 167553097525824550 168960158848586110))) (.seq (.seq (.w4 99295467185443526 35537244485389078 37336686584725518 215400725330725666) (.w4 19774048853365930 102809553466362590 99154377550006034 36100310401221506)) (.seq (.w4 157274982931301258 99295471480541898 14988866870381294 102954388471745258) (.seq (.w4 33287514963247478 168960210314526734 157560778752856442 102105359356958615) (.w4 68616017481763658 183207570317314674 0 0))))))))
def a2 : List (Nat × Nat) := [(571,24848215392960299766798062444938154604037702680593),(1126,12986944727088057548827),(444,581894085707846195230452072483),(875,319899656684930619088563172233381136416800),(1498,40213305167599156474842653761323925521),(1731,22016489030284288157030006833477027009547060117521),(1432,40047172057010881617506599976011407392),(1335,180356520497014651191327009513368641242060822105292817),(1787,1277592507516282356981926567968),(1402,85410079019131575183524333906408366114),(718,291316933547193079149064498652660793450528),(217,10466037821573385068404188983435296),(1254,328066266972343828249086610330737275412512),(979,99153401710842154048555253774498387968070334961875705721786728465),(1412,3126472759570601290791980013687125768632870588668847587344),(1509,1739126383858716705132547803305212760128559485087342029453716663566352),(1301,33906074450771273650097444379362779290263299457153943745730421127568318498204039536168835790401503238)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 232292926270147433 66504946501092142 84236246604776418 145877548543445278) (.w4 186411877980377570 168678688101307922 169101248513774294 170647196168557266)) (.seq (.w4 33284804701259906 89579426403648446 93522678859370922 137857509000414406) (.w4 183209967014187930 198935779194770961 31600383000874023 30189164250989438))) (.seq (.seq (.w4 99295467185439502 102105359356954407 68616017481763658 102811280094333554) (.w4 71242986362046 159246677867300646 102952571645790554 186411714771750962)) (.seq (.w4 93524268103175206 244814173171288454 169664189887484286 169523465284555130) (.w4 76634554004998934 12737092900427362 493665719878578 176946415377123826)))) (.seq (.seq (.seq (.w4 133774184810351278 155591080981109638 165862164499337646 168960158838230862) (.w4 76636765913027270 493597133444706 13831666373298674 103653209566679482)) (.seq (.w4 63688938391804750 8514869512051106 31455792959918470 157279282193564554) (.w4 161780773121626814 14988579175860938 166145537923813842 33287360344424822))) (.seq (.seq (.w4 104077582546047682 181345401361996642 169241638120659382 89579426374292182) (.w4 88736517759860979 205553378936947910 28647167815914686 25265593950732290)) (.seq (.w4 166000896251073014 168956370620191150 246645624538468730 231589071311145898) (.seq (.w4 169664207057261254 8552536164728946 8658261281675049 28647167752470714) (.w4 8516582993101054 84238913743424398 231589071253605290 137857435907461746)))))) (.seq (.seq (.seq (.seq (.w4 89579426374288370 168960532510740862 159106778022613702 201608790837629434) (.w4 177405124307030938 42998156871930418 63789527667120942 117167375768422806)) (.seq (.w4 114490915486112338 119276617142700802 168821628927544562 99856278245282506) (.w4 160653455797717122 189648681298629086 164175483670041142 223422358449848555))) (.seq (.seq (.w4 160797491828164062 198934649719396647 161924169044922930 194575189033653335) (.w4 119419317360986118 97184177162230146 110514768867166338 237074844095416282)) (.seq (.w4 31739759030635262 169241981652895986 177508304417919694 214701951387371530) (.seq (.w4 2322823618825074 28504179673467538 28641077471943114 774066924355898) (.w4 3588932658200578 169242007499243562 91411337386986262 42997241950177402))))) (.seq (.seq (.seq (.w4 189648891614534446 157420084228985398 157560778752856770 81417932006426134) (.w4 168397994869985910 32405462908998138 14285823597282206 101260934348996654)) (.seq (.w4 98166556444002838 68614814917790134 240312364560091726 72415375628765658) (.w4 101967443587828058 167970593951517550 164034552893347086 93525651061936610))) (.seq (.seq (.w4 42997422344046982 157420019800546094 169382732091298498 161923417510710022) (.w4 170649408074222306 72557198612465794 190355018710063994 76636499631217018)) (.seq (.w4 230213908617826922 248193651164388269 181341299666258770 70486888088382) (.seq (.w4 33426156359581714 145880194297037742 83112511442850358 21467528685750610) (.w4 157419676214432126 169241990307844798 161782598417976046 201611655512394466))))))) (.seq (.seq (.seq (.seq (.seq (.w4 42011426710819738 41307325804416846 98873619851313254 169242007499508702) (.w4 169103159777104494 83391039017423230 63264110402671542 175713659796527138)) (.seq (.w4 232292062903211850 70392393171874 236233408273121398 168960158849503922) (.w4 161780790279475914 170649408074224122 166145503568267394 84236195154041270))) (.seq (.seq (.w4 75370111257188171 103654463697782018 79031433597225566 168395422101080294) (.w4 161641933941576050 72414246132193718 50179336690567642 164313373484451766)) (.seq (.w4 246644993193477378 209772432685991946 160516175847295322 137855451522204258) (.w4 161782598416667322 201608790837496546 71241824703386 98869397915900362)))) (.seq (.seq (.seq (.w4 229478283746544602 145738808278455474 228070041390354814 145879940841505379) (.w4 169101269988737634 89579426374292170 95211357070333771 177124569572250914)) (.seq (.w4 42997632863113718 145738808278451394 29766877723201918 232290559601213626) (.w4 71242797618726 25548731220821798 159244861160756194 163894442506523590))) (.seq (.seq (.w4 169101248513773950 16398887453788934 45144283137115058 245662910272569781) (.w4 190350487541059942 229896063939058042 42998092344920674 168679018880369858)) (.seq (.w4 99858056339722946 97322311958204918 35536716177149774 209771797014970382) (.seq (.w4 229936024289350554 145879940943513381 169664207057261254 159106464332841074) (.w4 32019004851263383 33848274510873702 68331188161547050 160936309559199654)))))) (.seq (.seq (.seq (.seq (.w4 6544556317315554 72557431820714858 28647167765842666 66504946501091582) (.w4 58620017974384898 166282654680811446 181345113593944878 164034552893347086)) (.seq (.w4 33290817723242886 157558351960932466 168960158849503922 161782598482596550) (.w4 170649408074224122 137855339978364514 83952448147462535 63545593846369046))) (.seq (.seq (.w4 84233931714107287 163894326535195682 85781438528165042 168397586735105222) (.w4 161921527778840622 177156283508525770 32728555033793561 4151758054687534)) (.seq (.w4 181340298845290598 168960158849503922 63548393061978826 101225909965228422) (.seq (.w4 249459412240505750 34697256257395302 33143689260237222 244815895587918254) (.w4 84233931563140294 12878856817412970 164034552893347086 42015545640292834))))) (.seq (.seq (.seq (.w4 168397213247146806 168960158837838522 159106777956684486 97182227304878582) (.w4 176561331753784046 31004448841468622 31175318647669462 28640089617793938)) (.seq (.w4 98870531769828150 169382732091036346 157838056501906182 99295467185439614) (.w4 29767153497575815 248510293135131586 106611192284905909 32017785080585110))) (.seq (.seq (.w4 164313373484454278 33289275916491170 157419680434814990 161780747351429822) (.w4 97322311966198474 106892693098533330 169103159717463298 246191475851071870)) (.seq (.w4 93662102063356730 177512672465979998 246362276947626370 80152411471812814) (.seq (.w4 77199526829295686 83389669841765574 210475995513555926 231584913725262170) (.w4 229345974 0 0 0))))))))
def a3 : List (Nat × Nat) := [(777,3126472759570601286708591610635864207072375299487629049872),(457,10466040297453463639164738781683744),(60,5192876277042688372399429267832958),(58,37460306873389992146175914525397719970764399572949211265274990662691283137316558874790308746463789073),(1609,6110751312459146678530727931190054917359239198),(1301,42540042461533703036015660119830282286),(732,208996757170404823167518934127511561747320631166137284250441089054),(1635,23386713756990692469777610021463860817230039687214),(1290,345761282724361994304378057120882897567776),(979,328066266972343819181257483467337404620832),(152,23204026014212371330612965799434561919500071542816),(1490,23204026014212371330608009203500300911045949915168),(1509,745941488475204838087641957130933256716336),(320,18943466514420359980607892783513083915),(109,745941488475212274492700542083086425391152),(1633,328066266972388399228435617382807636385824),(1258,23295124558335574376440721292419434657736850513952),(1121,12987084341976249212960),(1765,940873120095284633976862941229),(1495,180356520497016012320815047484602275105125688290943008),(1749,16543094655706273353864532337469891897208834386471832025318780913750554492944399628104615000170086404)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 229899585793366869 157561006378650318 159106777956684486 76636765852865014) (.w4 247912286726755938 168398093715049226 224268517496033786 218077701142027214)) (.seq (.w4 237778192084572118 37507504959193966 28640089617793938 99295467185439542) (.w4 76351979456628866 169801087558289798 107176405734199986 137858440859025890))) (.seq (.seq (.w4 176555683948593638 70723350850410082 248475370811099342 218289602628490) (.w4 157838066030411778 106050557445347786 91413205763166878 168397586735105222)) (.seq (.w4 157560065809781114 176555700995692130 159106464332841906 72270094036015495) (.w4 246258446082972262 102247977922135869 194572711012145382 37654367209982826)))) (.seq (.seq (.seq (.w4 211116996625522 31878018247491586 66501124209443714 85781111981409470) (.w4 166282654680811790 101687695184829230 161079065596988230 100845426385555930)) (.seq (.w4 169241986002129586 161921527724577486 201608790837629678 176555696701243862) (.w4 159106464332841906 42998156800203143 169803986661085802 109463389919974066))) (.seq (.seq (.w4 163473277904688789 212727541978433962 170506514507961354 84377134419743474) (.w4 35824194527004682 99432059909771602 37333276328788342 100558127493614370)) (.seq (.w4 92678511658207658 223845996830985022 32159660727272322 28922427883192322) (.seq (.w4 102814437028993574 93521364720093614 81558944370198918 99438506773513414) (.w4 84374334178001890 101967409228221258 229898026718400562 14989558301000690)))))) (.seq (.seq (.seq (.seq (.w4 157558351960932654 168960158848586418 169523473874752198 161923335906331398) (.w4 16539629334369010 176555619391701478 168399429406726535 244819374517557647)) (.seq (.w4 42715139904309550 180498373663590790 101685968611117406 42017164788042606) (.w4 229897768906458286 161923335906333362 17100109681592450 28752649063825890))) (.seq (.seq (.w4 6545270529916934 104076315603572786 181483896822106858 169382732080285394) (.w4 231588465713941254 109461787908182726 30891889461368881 246086587329741622)) (.seq (.w4 42716179363465978 169382732035720926 160516308972800774 213115082250719858) (.w4 71143833304763094 49472480788810626 204283322856575550 171490744899012750)))) (.seq (.seq (.seq (.w4 62142234725647566 106892332335564510 33289275763788838 89579426380448170) (.w4 161923417575068026 170649408074222306 166145503568267394 157560778832677558)) (.seq (.w4 62243090279500130 180501367256320046 42154139889109002 104499520080643238) (.w4 16959307795073962 176558153422012902 99856252505491586 232574138197316010))) (.seq (.seq (.w4 34133022168253270 62422644739211318 133070196568295010 3308119250898582) (.w4 168679280911651874 157419680497734358 201609499505922750 34832650776548918)) (.seq (.w4 60029394327502862 168397586735105222 170047113055375406 226237060916513434) (.seq (.w4 223846748423525894 49612346287525834 162906668604526122 31600383130015354) (.w4 31882115779729770 159247021432179466 133071566714247686 169241986002129594))))))) (.seq (.seq (.seq (.seq (.seq (.w4 161780790236222158 493597155332602 78462719624546802 47640947665865094) (.w4 43560754503812278 145738808278451410 97883083355296126 53272053589940878)) (.seq (.w4 230318976520619426 31599330766818050 32158690246727118 351846052726146) (.w4 28922427971541762 232289090816118626 202453894267995746 172197576365381238))) (.seq (.seq (.w4 168678954461106986 169241990308498162 161921527724577486 89579426374293046) (.w4 61996433470719166 42997920517916854 43418844526347458 157560065809257178)) (.seq (.w4 34131815207082450 220152291726268002 20198730854763238 95213027782886098) (.w4 126173363785635922 32159364374659950 98448903361729226 134055023955345522)))) (.seq (.seq (.seq (.w4 83111639536833982 493597061616046 157420036981852658 98171116753228474) (.w4 25403733064483590 219060806296081914 131381011714344654 162768752012268218)) (.seq (.w4 100558101716733750 28083848494777478 32439993213977746 232294317815956362) (.w4 134059756955697974 35118012817413566 83107254331183534 17247439869119242))) (.seq (.seq (.w4 61997391240563410 169801087558289066 157419680508482226 99858056339722946) (.w4 35537231573227106 100843265950547982 230605128569881547 243125331901090306)) (.seq (.w4 164034458418088674 112941905491560963 99433786541148166 159250526178969326) (.seq (.w4 113508329989934282 157279320977245130 169241990307844474 201611393521357518) (.w4 157560065809258038 89579426401550450 188061511512035754 43001223362708762)))))) (.seq (.seq (.seq (.seq (.w4 57493168851063674 60590763807673098 168674921423637346 200064492385929970) (.w4 34168833649873586 142216741872537017 162343718709954730 31600383168811542)) (.seq (.w4 99432008496519530 159252055133850322 142360241034696554 168960158848585414) (.w4 200061369954276042 78463883505238962 168397586735105222 172021350607556654))) (.seq (.seq (.w4 222865235748162990 58337443474378674 166286610429711586 200063281214067578) (.w4 42998156741117666 43418844526347458 42574393819076678 145736677973365466)) (.seq (.w4 62562672430911870 62598154200877834 172054553954423301 89579426401552114) (.seq (.w4 7107249611379207 226946031146435470 241016575999806562 43278901745354662) (.w4 198511981886774014 116183248478211382 162345604262988954 169241990308500154))))) (.seq (.seq (.seq (.w4 168398510204457466 97460833239371822 493597027275546 102532999568132594) (.w4 97462619950222322 493597000799002 201611307686627826 162909623642522571)) (.seq (.w4 210897679883895274 133071566717259722 91415104075797178 169801087558289798) (.w4 242038103950693042 97462615626422121 145738808306635450 82265495575433598))) (.seq (.seq (.w4 242139375052328834 188101573914069334 85786884500560658 168679061711815878) (.w4 168398510206159602 243096213178486830 73819421904278350 69174599427491022)) (.seq (.w4 57493168878590362 115197265724377418 98591758263717094 98028602150030102) (.seq (.w4 157560065809258038 77341870767118747 57493168898251466 42996623473575946) (.w4 109004468333644822 169807164936881354 225417626 0))))))))
def a4 : List (Nat × Nat) := [(979,2698718235621849932746588983459398678487613456),(1749,2537967530191017914059138664476741590394935262450710814736),(658,14081254488170274692557533308248577804391017750096778877475134807143858222),(618,19084608553632010038103820305774051158555867691138595602841611),(1635,2854823452011564294737339011367943808850927662),(777,11952876895380757699839476217919806399513655785636853134393360),(1432,4888568326418754744250438861037600),(1652,99151995499048870890987564452333906631286992628226409961967910944),(640,23204037201339288646408746536327035404992451338318),(1336,21376758701782518982620899529280696488343273586732),(444,7180554893778399176272560159006766),(242,2687520223158543545569398758832693281793884192),(1638,2854823451845410795264224564067390178179006508),(1719,474339134024723713334503205176677852324712554867450828196528545863199907457105952)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 41870689167547101 159108878135790390 168398510300926454 187780036588146734) (.w4 32159364528144578 62839655891108035 28082860652174142 175430269278683154)) (.seq (.w4 28928642792624518 42997134502461450 169799837760685250 95072951681093270) (.w4 210191540008325170 157138583488889310 201611625514734278 157560065809258038))) (.seq (.seq (.w4 12736865104757706 242038151143030798 51442848448321837 54115177105918598) (.w4 77758916202661062 42292910265403802 48344652288034654 102532442184549566)) (.seq (.w4 104220918478738098 54537513189479098 226799083207067386 26954216187038710) (.w4 42434094440060542 168677008835675314 145739589964731178 18547303111004542)))) (.seq (.seq (.seq (.w4 50737490286154465 103796047503889926 78041653961234650 16683570868980706) (.w4 104217624120330962 47642661410112366 60026108667169158 98874006211330946)) (.seq (.w4 30189164102354102 42855856005251854 169802814173020162 102529109350226438) (.w4 100839194463505342 169382732025631418 201611389226912518 157560065809258038))) (.seq (.seq (.w4 89579426374288330 243689414812733866 27199975420395998 108016651559961694) (.w4 108863447344679954 92963916644682358 93523086977078054 42996262647174538)) (.seq (.w4 27515151818494842 169799781940790466 102534847544889774 242000565902314430) (.seq (.w4 89579426374288306 168960158783312570 99295471480541898 168398510261340910) (.w4 242034337275383854 51728313423170093 178810382916192462 83668847023161370)))))) (.seq (.seq (.seq (.seq (.w4 118997173716980142 175432743261899978 32728554978218394 774088424883110) (.w4 80431584120602626 157420028259408654 201611307687023298 157560065809258038)) (.seq (.w4 42011418120881098 83815050936425182 206960732397704058 42855877401839922) (.w4 108865629198813142 109004313714822162 41870689167541194 168398510338542390))) (.seq (.seq (.w4 201611260420625082 213292622328142559 180640584445921610 211038799616871058) (.w4 169242007495185442 170506514568515630 80997214133487746 198935019070752890)) (.seq (.w4 95632594408477195 45670910600484918 123501035170498566 31602397373596526) (.w4 157560065810174666 179195479307258630 28647167940297550 38070961656102914)))) (.seq (.seq (.seq (.w4 169103172665151862 33288434086252926 157420036917100558 61293248677971291) (.w4 127439953994122514 99011848891206158 169382732116722562 61996141464980230)) (.seq (.w4 167408893862808102 48101359715291806 123499566311737869 48062825083509282) (.w4 198511698483415362 157559636284873154 4016183273788118 167408855244015330))) (.seq (.seq (.w4 97466781701051038 89579426521874922 201609529452073386 182432441473108718) (.w4 57497773202018850 162484404615973194 99856252410205718 495658624685666)) (.seq (.w4 60029394283071986 247913068397693478 99433597540571506 162487119204128034) (.seq (.w4 42996606292264286 168397586735105210 161782598471716910 162524000062345722) (.w4 110973659241059989 41875396621044478 232428870571296091 31877043286645194))))))) (.seq (.seq (.seq (.seq (.seq (.w4 164034342339544410 157560778752857610 159249645814743154 41872136532853682) (.w4 195943240409354946 115863605186595450 72565654886630 237075324965684686)) (.seq (.w4 169241981743465346 160934595779564238 38778646791950810 28647167940303442) (.w4 116325527782227970 95208981950956886 213854000348987490 113929550226590958))) (.seq (.seq (.w4 201611604028755130 181340780064213122 169241638120656946 85781069121126514) (.w4 99438506658694622 161782748825457070 33289374688678638 159105008421896206)) (.seq (.w4 242003052733469378 45670909522842290 99150503396182022 179200001898779102) (.w4 168960158726947662 65197804369680842 224268694601926170 115481047170092238)))) (.seq (.seq (.seq (.w4 70379516658746 196400129249706898 99295467185441954 100843618213235478) (.w4 164175286100890074 159249276447428658 41872136532853682 194609566101606826)) (.seq (.w4 68468893400242949 85222117689985678 83670191520028646 87188345141138842) (.w4 42434601194293090 61996983266772446 81419143202932394 99438506773513414))) (.seq (.seq (.w4 181345113592103402 164174732076717578 162486341751345718 169662050993770878) (.w4 169241990307844474 161780790235433734 170509619774427642 100845795674231538)) (.seq (.w4 89579426401550450 187783953599759526 199496246717907638 31878031102509074) (.seq (.w4 232290241891996962 42995313515103030 169799837722673346 3314471495338638) (.w4 97320757044909910 157138583488631306 157560065810043590 242004263918308102)))))) (.seq (.seq (.seq (.seq (.w4 89579426374287422 177932329414886566 91410529908364390 83670191520024502) (.w4 167694788411720902 169803986661085846 99858056339722930 224235611547044578)) (.seq (.w4 32161636383261742 193446810952468474 52853436133612374 244814173171288454) (.w4 83670191379516170 101545205335921070 160938225084468050 168960158848324710))) (.seq (.seq (.w4 98448903361729226 201609443664530198 33287493565483138 159105008421896206) (.w4 104645324633772554 74668230953110510 161783431725910354 4855603549278714)) (.seq (.w4 95493540603297950 68611073958545406 70440480914736550 98028829790636938) (.seq (.w4 109249029196550814 237777539392936154 31455792959783790 197384329571140490) (.w4 82827291318094790 42996872567786022 169241968833791170 99295106386301646))))) (.seq (.seq (.seq (.w4 50914520159683506 53306473387464341 102247449608915785 52287092989826354) (.w4 26954134587640542 160936322425099902 95214727428149722 224268308210059262)) (.seq (.w4 16680495528741734 101267454112893818 30893852452914666 54114859297475330) (.w4 31597136026207710 37507852835029886 244817935523578762 83671471234154498))) (.seq (.seq (.w4 101828982484702698 160938328149527366 183735761041687974 11470605695652362) (.w4 157556896049987598 169101248513774258 98448903361729226 170650357322289578)) (.seq (.w4 130503795916343426 186413806363417478 185814277305471666 74652982379214) (.seq (.w4 61154671410349594 171491603841876866 2328226778123010 72413327067781282) (.w4 183738862150028958 169382732091298518 50914640476048134 0))))))))
def a5 : List (Nat × Nat) := [(571,24848215354848508152963640272211375848344688787473),(1719,40047172057010882281801069006718246944),(341,1228112992716751903969116528809),(1395,68791747703699823862232195615997812780),(270,5731588263350355222283486901712362703784460299),(763,34397932710803787200785974464734396432),(1628,81420123681699849330326465708014321802),(378,124527476911039976756715667),(1154,40047151730027880765325015883547418656),(1305,2698718235621849932749611888313252809384771628),(361,8317555179690305664944778794771053380966755285843510510874385806053434188058952081412)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 169801087558288805 84236195132281522 159106464332841074 184442493755491751) (.w4 198937875138807394 21465037559503218 98028516314385206 69458909268481634)) (.seq (.w4 42855877403806002 157560065809257178 49612896137943439 1905765103638550) (.w4 2606544907603430 211035964938455698 492647784978262 157138583415226978))) (.seq (.seq (.w4 159106735007797962 162488815690256886 42855877367104990 169801096148486294) (.w4 16822938210079410 83392378918246798 163894326502164826 100980430140544178)) (.seq (.w4 161921527723787466 162488815573866082 42855877375887750 157560065809257178) (.w4 43178248987675342 211043004174372361 145738834048128854 185815110393991550)))) (.seq (.seq (.seq (.w4 128848170716299338 158546426374723070 89586500275733674 492853966341026) (.w4 4151878313115670 84236822258319462 229196061558248470 82826866117248202)) (.seq (.w4 169801087558289958 159108538937316018 37056169453624030 70161140510557178) (.w4 2328209517905314 31174498386903922 92675646819469942 232290606844150574))) (.seq (.seq (.w4 157843924428196610 168819764829815682 160654873214915278 17243814911349214) (.w4 87189728099632566 170649279210652862 42997920660524242 33289275844139822)) (.seq (.w4 170508404360287502 161923284431082038 115618894188581554 4016552574259722) (.seq (.w4 169241685291237390 169663850585722930 52250110220900750 99150499101213970) (.w4 232288132951905254 43137012991066926 85781112098196690 97463745308460230)))))) (.seq (.seq (.seq (.seq (.w4 33289950246277550 168395138564292722 169241986002129622 160938259442371350) (.w4 157560778752856538 170508404360287502 114632894178859742 230181120932646102)) (.seq (.w4 112241168689824971 87470808050502166 85364105034533586 91411616556455450) (.w4 99856278245151446 157560778752854146 115477817250089306 73678206613032150))) (.seq (.seq (.w4 57919367186024758 42997796149073842 115477654046312886 100980434276781262) (.w4 168395903135450314 242001102822511018 201609980534657502 15376888298410506)) (.seq (.w4 115482580368819398 159247549752216330 70383807171058 16824544395460722) (.w4 115618417262004942 168960158849503922 161923335905022666 145879365291415138)))) (.seq (.seq (.seq (.w4 164176067781661382 164036928033198582 53272524890675598 169237789880945406) (.w4 109953833265992398 198374860801251142 178809270423848350 95214135884450446)) (.seq (.w4 227222889175647694 38497172798374762 28641228000396110 31878022512574474) (.w4 250445914722077110 116604485956867610 162487582939877746 198515134475211222))) (.seq (.seq (.w4 181343228223750634 169100544150143090 43138593696977278 85781803450435714) (.w4 99438506658694622 89579426401554862 170508404360287502 168960210445472310)) (.seq (.w4 168399790164218234 197950178677527631 240170403015231026 3415417103124490) (.seq (.w4 68471689561967250 82971258474140738 84514616330885094 69456568325444686) (.w4 166282654680155874 97463745293523758 4012034346783150 98591749604704270))))))) (.seq (.seq (.seq (.seq (.seq (.w4 169241986002129622 159106777956682502 170650357262782970 145879322420250754) (.w4 164176067781661382 164036928033198582 182924866975242638 97464140434445345)) (.seq (.w4 238763745370114814 69456740164503454 99856278245151446 145879322420251362) (.w4 70582558533817030 244819374492256567 84233918703929618 161923619389770990))) (.seq (.seq (.w4 161078966789147362 89301579644766538 244819374491768962 42715139904309550) (.w4 84518640715630982 182891447795910966 161923335906333362 230181120970262658)) (.seq (.w4 182999501657934154 110271410591301938 113225523601414122 114352231015189362) (.w4 84237367588226538 99293942425390186 83673339603782422 32721575564346158)))) (.seq (.seq (.seq (.w4 352228124327958 42011426710814830 159103852992727538 72557285668457331) (.w4 88742273032325886 93523207274826862 69456740164503170 244818317790086582)) (.seq (.w4 28502375798871098 232292084433619766 28641081785649650 4011020566331406) (.w4 210191514023952502 83674018227880414 164174732076713162 230181073650258486))) (.seq (.seq (.w4 157420058465341822 99295462890345154 98028602150031786 230216305342354158) (.w4 221840574597499885 62419286069941002 41306724529178970 99150524774548362)) (.seq (.w4 169242458508561062 182926542027035342 107877421621380749 109148474403000850) (.seq (.w4 62845780626967102 76632041308359654 108162830815791434 27801702438635522) (.w4 28927607613754362 157843924552321930 6549761872464622 232288132951901034)))))) (.seq (.seq (.seq (.seq (.w4 103935607960568622 92256754564010514 97463307227043814 161921527723920386) (.w4 42434906168562418 85781829228233906 159244878258707106 106048431222883250)) (.seq (.w4 2749962479538882 198933219484308614 178106476289656010 163893763898018138) (.w4 93522588813824618 169801087558289334 101828381176697522 159109883351734670))) (.seq (.seq (.w4 185037484173067467 185002763524310217 229196061558248470 42855877401839922) (.w4 157560065809257178 242005135740834314 180321224584664674 102246414519042766)) (.seq (.w4 102670955061644118 45671451768720234 61578726619944934 62419286069938086) (.seq (.w4 99856256707659362 76636770148618746 161078966812608842 10766895898003802) (.w4 101689408879395530 180393245867448502 223845996788255549 99295467185439614))))) (.seq (.seq (.seq (.w4 65516288013800583 168960506679067658 161078962580689614 37648250945209362) (.w4 65551618410086410 65514067500270333 98448748670815078 32440010419407726)) (.seq (.w4 29484703747836471 237742802677598450 2782470942950862 102954646105691141) (.w4 70018564816013879 102674592862112598 97461194103134182 160654396466465518))) (.seq (.seq (.w4 86485160284721634 2747186725096298 160935656635308366 169100544142545370) (.w4 69457092350382462 93521849915214214 42437491895502022 82122572932647178)) (.seq (.w4 170649146143609462 6545191933020878 2746595300017002 28499824611624774) (.seq (.w4 29626098361107278 32439993213977390 98589748238680970 164032650164897922) (.w4 13441999963752794 166283827169925802 69456568444850746 172197602))))))))
def a6 : List (Nat × Nat) := [(1499,5517417098810229915996844156256273),(621,37637592371488306642556449899086774117562572980256),(1635,40047151730027880765189894700049629201),(723,4198966395361790420759749467668496),(1314,153542988070079809621287085),(306,40047151730027880839188553372050923552),(1706,122138163671947917706811418380476849510300670246577932048389541154330448855056),(1313,4572883027030410709723261653343980175228784766823423759518844482205330529005525630649078498066443)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 99438506658698373 102950007612183034 145880559446331914 33289275898270406) (.w4 43139139083239438 157420036981856654 20759108267840647 173320418175421274)) (.seq (.w4 222578431721278282 70585925724084126 42439682272987762 61996983272016262) (.w4 244817935537998090 17522833208314634 168395138564292970 99858421433569658))) (.seq (.seq (.w4 76636770148618746 159109883221182794 101547108077736414 230177478708496730) (.w4 69281128760939018 189364380163443234 240206699788174946 15693069656195525)) (.seq (.w4 23862419547292426 97467967128535630 72130924257151818 85078902031321102) (.w4 68611615236233118 69456740164507582 99856252464465334 240171635660622562)))) (.seq (.seq (.seq (.w4 160938233590122970 193554873445321034 42997796149073842 42013273548461190) (.w4 84234485693613230 43140951626025838 162488454820071754 161923335970167518)) (.seq (.w4 7501657712691938 30048430875541510 137151583766911194 196260242365287142) (.w4 83673365452359326 238590186904948378 98588347960067298 235631083276668974))) (.seq (.seq (.w4 98307341199540290 99295467174302394 89579426374293002 169241638120659382) (.w4 1340748351902422 95216334907709190 231586528690246510 133211264837948102)) (.seq (.w4 238625888826528442 170789935181662558 61715499689121478 162483253559362838) (.seq (.w4 181346311921273554 89579426374293334 145738834048125682 165723291103203754) (.w4 131523991241431478 168681265088763490 205127734749336075 133209937624896970)))))) (.seq (.seq (.seq (.seq (.w4 91557021676442086 122654557274047694 182187579927627410 159249306381255038) (.w4 28641081785653706 3588932654661654 175007580093349958 42014334437361622)) (.seq (.w4 83673395461031078 157420028366228418 201611307687154370 231586481439183334) (.w4 162521423051692766 94648557459933821 235635081837480318 181486942002937922))) (.seq (.seq (.w4 130677788195098998 4016552574260746 231588701870293006 195032152218211014) (.w4 125327521509087785 81559726159108946 157280093971875006 161780790236222158)) (.seq (.w4 165723458543620602 84515200525865586 198515186052697730 492703784698346) (.w4 231588701935045106 169663850585725662 121669068526753191 1339495144691374)))) (.seq (.seq (.seq (.w4 2324056380343486 246644658220110886 181343228192296626 168676613541003378) (.w4 161782598482596566 165723458543620602 157560778832679538 130677337137156846)) (.seq (.w4 195031933253523042 203718285532401289 158543797960119458 28641077676546642) (.w4 70392395661566 168814726807755230 132083410697521926 169103159629776042))) (.seq (.seq (.w4 73677974632501630 97466786086324626 72413262456362018 42014179813825378) (.w4 130677337247384742 99858412844290746 242005178783437226 162483769062658758)) (.seq (.w4 7107249611380135 223843892227408782 190490438977749883 74523216724559542) (.seq (.w4 133632399293220510 3448139448517498 160516244511195174 198515297684492774) (.w4 231588701955754706 60487113350517446 1340702178217385 61434913790432762))))))) (.seq (.seq (.seq (.seq (.seq (.w4 99295467174302758 97466768887845354 89579426374292514 157560778832679626) (.w4 196263767407039190 61714692205905574 98448903381386974 4016552574259686)) (.seq (.w4 169241685291237390 169663850585725366 59885615022573922 197949165098435774) (.w4 217089785637442598 97462555581027622 89579426374292514 201611307687154390))) (.seq (.seq (.w4 161219691471508078 169103159782347246 194999325714354558 242003069925525634) (.w4 200340169128969911 186548350438541050 237077137507287242 10485941474105802)) (.seq (.w4 774066950045910 4151874018148358 168397938885853290 169241981707162326) (.w4 166145503561847506 231587258679102134 59854431381820102 85077630709205538)))) (.seq (.seq (.seq (.w4 84233540884171474 201609499473022678 246926476827890150 162486633730479526) (.w4 42011418120887006 72413660962850486 59885702001005606 85641392371468334)) (.seq (.w4 42015953570436358 83670281609741478 242003031205025190 15381522505074818) (.w4 132367638703442242 70583601046718594 60449304836638354 95068214241854662))) (.seq (.seq (.w4 164316577529530514 98868955313017730 158543862310306986 32724200005636526) (.w4 774071245013926 3588932658331650 97320486642057286 157420058465342886)) (.seq (.w4 98450320700805826 160517258160574890 96480618626879974 157560778842380726) (.seq (.w4 195031933099512558 42716729022023321 181484244729529210 109426659291371274) (.w4 161501187920956182 5983248151808330 231586743488285582 246927086709576390)))))) (.seq (.seq (.seq (.seq (.w4 170505805939936162 109464532470927882 106893375911040777 105063874433320106) (.w4 104784018691656470 109465966952388006 68471191194765245 89018615357052246)) (.seq (.w4 230883103181572166 157843924428194670 71341583565698 157279552772315634) (.w4 169382732091036026 160514097064643334 96480618627011054 89579426401555182))) (.seq (.seq (.w4 104498218709455911 97462628454171386 95069996653020818 6268180723074230) (.w4 28084217862489158 211125586559190 31878018247753730 168819756419056310)) (.seq (.w4 161219691412918318 157560778832679406 33289275848068002 159106674869207054) (.seq (.w4 174551477186794178 90989283817100994 69455245476299974 161923417482135482) (.w4 62845647423440827 10766445873793678 160516570829754818 97323170872234610))))) (.seq (.seq (.seq (.w4 91270087827358078 97466785972816258 104078587641927458 95915598416381954) (.w4 88737110333134590 59183367378765782 33289275920550878 89579426371666386)) (.seq (.w4 99858404242952882 166002859110502826 165723325458747878 169103159717466738) (.w4 246927086640763262 170505805939936162 109429348098839050 15980063850929003))) (.seq (.seq (.w4 96480352345325598 236371581820148150 10772002391429502 91270087648182850) (.w4 62845780449233282 1056791747008291 208365040538812870 72552376514841522)) (.seq (.w4 68475108218571498 84233540789405626 41870684933000150 83671776394283830) (.seq (.w4 170505805933775778 161642062854820362 242003177291059694 201644628034000482) (.w4 14145331081315065 33848205649183854 159251707241496950 242036841315637766))))))))
def a7 : List (Nat × Nat) := [(1706,2854835707826621237312712969654955414442582170),(312,70457035055622549918934637375832793128),(1243,735052120649857231318804487247897369641088),(222,25922542375749455901426612737405042700),(429,410085670109474295912721005671822870804752654196408364),(494,4939963552992534481344979686009219149586727036),(113,89463204168881536093249577),(1480,348489191548211863415886460535657028943916),(1432,596749063283539397491508650016),(1719,108982447730845108170714671289365808633190420362575040704405558350428644649509821361144172210562266472216509684957188)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 157279290879318749 169101248524390778 145738808306633454 235637126171529598) (.w4 172620248321950430 61715873440535158 99717851331101874 156012262663198762)) (.seq (.w4 99431437134004618 157279290900287918 169382732091167098 168398510204848902) (.w4 33284873556791342 159106464332841918 166251117791609522 175009568790088022))) (.seq (.seq (.w4 42996597665761670 169801087557633234 99295458589216818 200060687047527150) (.w4 62703359413916338 10626137815849694 201611307612962830 30611642844746251)) (.seq (.w4 99295467185439626 232432967838631043 40602767564675590 13867403719415850) (.w4 157278891471733110 33284873567408506 24279950488437694 156575242549499303)))) (.seq (.seq (.seq (.w4 99574309371189754 145738808306635274 89579426384515454 78008712557040042) (.w4 124624070334417706 156013684244548354 31455793076044770 78607146446817670)) (.seq (.w4 13159988140901258 71689538704778 237358633925149890 169806933197656954) (.w4 62561445096656846 157417889507119626 169382732091298498 201611393521879814))) (.seq (.seq (.w4 157560065809258038 35537244485386666 24282072285249550 42997920664031755) (.w4 169805133417354634 168398510206159602 235070130483040302 211980293833842)) (.seq (.w4 31596538975682562 61719107497952110 172619788818252982 109428403088856138) (.seq (.w4 99295467185443514 157279295271274634 33289164230691594 157420036917100558) (.w4 49330119792827243 223843918089621034 47781951603278722 43282698321200010)))))) (.seq (.seq (.seq (.seq (.w4 245803377128701954 116183033780705798 169382732025631418 200063281207642886) (.w4 99435843874656946 89579426401554862 241825963715662530 78040485692114818)) (.seq (.w4 97602958049872758 100135820441882138 100421916782822254 61995828049156058) (.w4 172619788743279934 47781951475354250 42996275536266350 43279795064478486))) (.seq (.seq (.w4 245803377129226242 98591758269356550 99295467185443190 200060687047528950) (.w4 99435843874656946 89579426401554862 52953939355439810 187393561383340430)) (.seq (.w4 30895325472556294 94967527417776898 28641240706259481 31878018217607174) (.w4 172619788743672706 123639341814322250 246928912075919886 159251707334034370)))) (.seq (.seq (.seq (.w4 157419680508481862 169382732091167422 89579426401553158 109425963602189163) (.w4 168397586734580918 28606353870098478 223850064102360214 13727258793282298)) (.seq (.w4 47783416138238266 145879184977497798 169100887747009018 200060686985530118) (.w4 2186239421125298 235139892416807338 56789627488244453 49475263776491082))) (.seq (.seq (.w4 58623995250019798 42996275560254078 54818993403267714 215962979448194478) (.w4 42854567512445726 243969731148845598 169806933149422438 139687435590765606)) (.seq (.w4 246925832543211470 97461228448584006 98591758133826058 161780790235433734) (.seq (.w4 200064492309385722 33289224347652786 162521470222270478 172338773268827717) (.w4 194008519660344106 75722460955530 234400200356332738 118857149128839898))))))) (.seq (.seq (.seq (.seq (.seq (.w4 168678838469070646 169241986002127602 200064492330226382 33289224347652786) (.w4 162521470222270478 211320218560958405 63121538947157866 109424700747354666)) (.seq (.w4 99432334750716794 116183656550963718 169662050994032326 169523465284555130) (.w4 200060687044905750 33289224347652786 24136540686223682 156852358134434446))) (.seq (.seq (.w4 159245514044412230 168960158837838206 34833544141668414 111535818948641167) (.w4 6549677148408574 112948923272725290 187392839798555422 62276340745312902)) (.seq (.w4 31878031172241502 86202675877578798 172339666681661826 109428403150852906) (.w4 168679018952197878 99295467185443186 498733821528814 99433580439341554)))) (.seq (.seq (.seq (.w4 169100900622867034 142357882981225319 14006414648479030 76915947319530170) (.w4 159106464332846690 174765734782634798 116183656485424165 168960158848585414)) (.seq (.w4 71883864962275323 194852197275206197 136728662643644646 85784290334546054) (.w4 42438922039920354 99433601819935942 109424705053200994 98591758268043994))) (.seq (.seq (.w4 157560065809781114 57951205799563770 205835734300558349 38773377783235722) (.w4 28080575854478046 4997054896604306 70388246053118 73677047994320618)) (.seq (.w4 216668260358751106 182752896567284518 113509236240485130 157420028390475374) (.seq (.w4 169241990307844798 215964680303350478 89579426401552706 57953516478597258) (.w4 57915385682005029 83392294143197594 201608799425729034 159106464332841906)))))) (.seq (.seq (.seq (.seq (.w4 251850678275707403 85781288187134850 43000656398976738 234399594765942786) (.w4 115197643728949678 168678838465269642 169241986002127602 200064492330226382)) (.seq (.w4 33289224347652786 162521470222270478 142075334180668153 234399027825410050) (.w4 133071635433723198 62700477507503294 169803119201158330 99856252409549498))) (.seq (.seq (.w4 145738808306632842 99152022799094142 93100917475711190 42433377146833146) (.w4 86204320955566126 172480404114178442 13159696074609450 159246381560563722)) (.seq (.w4 116183248481621066 174730589140356250 168960158848586110 100840319612555974) (.seq (.w4 98308161506677607 71350204171138 172474674621906954 194009486214894370) (.w4 245803377129622266 169382732025633690 168398510263962374 57951738321113134))))) (.seq (.seq (.seq (.w4 93944264263141217 99150164199542026 27797618927141626 100556946167366546) (.w4 232288248907105070 34973689084580178 13159696203846438 182752488463468554)) (.seq (.w4 113508329989934386 99573540540191202 157420028390478694 169382732091298498) (.w4 201609499439991558 62558898084577706 493597120334642 138807681314261490))) (.seq (.seq (.w4 72410947662845302 31598592150538410 28928354938061714 232292483878552858) (.w4 42996597698398822 162623488589108618 42855855994114590 248616112745681786)) (.seq (.w4 169239838528967386 95354589813084878 145738808306632842 33287493398368638) (.seq (.w4 75052503807885326 42716114856123014 157138544866036098 20619151307803414) (.w4 36417016999904294 0 0 0))))))))
def a8 : List (Nat × Nat) := [(1719,9773883945189945056476235720877735997444272280107097998087117247290384416),(288,85737802191026662465087865230023041056),(1385,99564777709156673406115807183265104293713471846383827698065866763),(777,40047780601105862594607061671966031945),(878,6074231088143323050618148863569551184898348848089020196675312476630564896),(339,1557204060323498267667915578525537402965796648829345333321),(1670,57450689542645543339948902827667700092898264864086087444954078228144105717770),(1754,26415595168350938086924315094684311393748023695993803265908768),(99,5865417242348844462584130196954810350915919888),(1534,3947559971558077207676438753360365870312398894),(510,8722032888607140009198773184307246),(1154,23204026012851242370053830359081721501648991666208),(411,1563320570090491637918692860835567530268527042065319960608),(1241,1544935861621969165576113398029483939671088045587668770848),(986,104913019044302453133343638880215420759514166408100731171430006816),(674,2687561061861918112551307713297538622711496777),(258,18883814818970375024172066036930248595839254504934163215990849)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 157418503564233129 169523473874490046 157560778752855194 85463951283653938) (.w4 92540265241971290 31598591974115958 32159660732253054 28780827106148358)) (.seq (.w4 232294412185174830 72414701273814206 182751114143664478 113508329989934386) (.w4 97461228243062634 157420028390478694 169382732091298498 76916084757170950))) (.seq (.seq (.w4 33707085885019746 162484507708556274 159106464332841906 85500869678371687) (.w4 72416050021599822 168677425459562846 88737857671334706 109426371515027307)) (.seq (.w4 76918369665748842 162484507708560994 159106464332841906 223705263574651751) (.w4 73227205542794 175436432543257994 131380655371918154 62563145906195658)))) (.seq (.seq (.seq (.w4 493597120334642 169239838528965106 161923335905809102 157560065809258038) (.w4 42434970726863371 42855855943779526 145457376151669058 168679018833055694)) (.seq (.w4 174763123511595054 42715741330673609 175430578614901526 200060687053820634) (.w4 140003424893080242 168678151268142385 42998156784865131 195421405158249238))) (.seq (.seq (.w4 145739589990683126 195454325973651838 163751613255326497 165580212786238898) (.w4 41870684996177770 145738816861571894 162522767290601854 240592447975921729)) (.seq (.w4 180642714747999438 46655905653523678 98591951536984590 161780790290485294) (.seq (.w4 47222630767725206 76352559274723042 45530490969590150 240628607289984230) (.w4 44969409457098201 218078199300818226 61996304670852810 85781412793746702)))))) (.seq (.seq (.seq (.seq (.w4 177649677654231394 58337894562206734 170505814430911254 45530490969592370) (.w4 194855250000975382 123926541975883522 70379500143662 99150524796175250)) (.seq (.w4 96762484338791354 250446168073771062 45535919807206702 42433656340416246) (.w4 167412355725727254 186408094003958322 169382732025631450 99295106386301650))) (.seq (.seq (.w4 76915947319528174 61996304740980322 244814173186492670 27201328343749114) (.w4 214836615674139818 156014693469716870 157280785578007026 14988866871562954)) (.seq (.w4 33848106843571134 89579426401554862 227192133964862146 223843918077826138) (.w4 99295467185439618 232254994172940790 211980295674774 96757996084199426)))) (.seq (.seq (.seq (.w4 116461304735271634 244814173150579898 169100544149361146 164035330294878590) (.w4 33289426234184182 157420036917100558 115482335582128831 240597825280218018)) (.seq (.w4 182046936953980018 218074832003203078 183311551422731458 212866415447181318) (.w4 200904102601888782 163471555602875698 62699940647209742 168680633720047970))) (.seq (.seq (.w4 145738838342699762 95352639897144070 492678033770634 61996304730229234) (.w4 90003953898424246 160938457090688198 157560778752856546 170508404360156430)) (.seq (.w4 87189358714225894 164175354746307774 162486638104874458 634175568644527) (.seq (.w4 157842919343852254 28640390481775834 113932608198480966 169662016535987046) (.w4 98451046550147778 89579426382414150 109954116748120490 52568988856156742))))))) (.seq (.seq (.seq (.seq (.seq (.w4 27239638263728126 31596006462260078 169237669443076966 161780747286549198) (.w4 98310042766217722 44545573474960231 176417463190752338 115899518641045690)) (.seq (.w4 40891883369858054 232431005151990210 29626497794382282 96757957399741230) (.w4 114637558540733162 201608799359930742 52849544724678070 168399875952805506))) (.seq (.seq (.w4 169100544142545374 164035330294878590 493597127807478 157420036981852658) (.w4 81417932006426134 161922287994212982 87189418955576050 193308401481452223)) (.seq (.w4 200905696093996338 31600383033940122 157134327048897406 99295467185443190) (.w4 62701130261793430 224268594705564942 96199779375451226 44970594846315534)))) (.seq (.seq (.seq (.w4 218078199300818226 145877316677732042 164035330293306054 45533587721097718) (.w4 76914950872832974 180641533620817119 99855028319360166 84518065181887126)) (.seq (.w4 114878756250126070 218076275219568870 32158526861674106 71242986361222) (.w4 45534399544361830 83389914719258358 169521313429785390 76916084757170950))) (.seq (.seq (.w4 89579426373506658 80996316525564330 244814173186492538 81417932098966194) (.w4 164175354746307774 162486638104874458 352825150310831 232293355623222018)) (.seq (.w4 119421099835331086 76916067643364042 157560778752852926 161782748825457070) (.seq (.w4 493597121909486 84517665835649522 7529671539263222 211843040215218) (.w4 44968528809757806 232288644060746118 72234934146014 83392783707211386)))))) (.seq (.seq (.seq (.seq (.w4 45529644872436526 115619405143017206 81558669474335150 164174732054956298) (.w4 76352705331532342 42996743711820030 168679018868972334 169101248524389106)) (.seq (.w4 99856252410204882 201608799357440506 493665839813362 227187963553188338) (.w4 32164269227311982 28922865969858682 247916174621350198 189648217384489690))) (.seq (.seq (.w4 83952190432416070 168394876725299978 169101248513774266 157560065810174666) (.w4 76917978896730886 33289374694577762 81034464464535566 248472248406577581)) (.seq (.w4 33289572250878798 6938252388401166 95497315895155282 95773954667776742) (.seq (.w4 44967274738029458 218074157736858510 85223118518289974 145738821097034418) (.w4 99856252410204542 47222635079863010 54116182119876322 45530491047187102))))) (.seq (.seq (.seq (.w4 49087054740784498 156575203883549061 157556359327060398 176173307303629170) (.w4 120964500458504345 176137409940361214 212867098460490410 163468016549954782)) (.seq (.w4 145738846820698894 95354589812298110 33284873412085898 61996304665477134) (.w4 201607841549321730 169379940277355750 98591814038262262 179196381239777738))) (.seq (.seq (.w4 159245376465732678 131664243359685058 7529634084489378 211116996625522) (.w4 31878018247491586 61294202073580418 72410913286719178 42433656320099598)) (.seq (.w4 198937875159124594 183171131771785778 168960158849635506 145738838342701766) (.seq (.w4 33290568629162366 100843265950547982 93521953020643674 162486371894101190) (.w4 72454834 0 0 0))))))))
def a9 : List (Nat × Nat) := [(1241,348491351604477965405124096149691170365486),(994,2854842513473919086310409354339570178136285230),(1388,348491517940598360672397463584381621747785),(1154,328066433491033150675492989126262359703584),(1709,1846978502571672854662654394999945537679881934125280034971031005896750),(1546,12656071643083172511139136935924282664382279993484608027230219),(217,1000560361419968277052188246912293624139089411768266351379251591857441887136104480),(687,122137224400812779395507468707805654191709844161995566145242767614576301547552),(575,2832522706480361552138506751945819408401023008),(1251,1280743108909665445847725754121276368562573863034896754772580346593296),(552,22016477878547568356897163451654212860077121323040)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 20900348104736921 53693492951190746 31033975728970142 223845996830985298) (.w4 31173527646176130 351845898322710 186836104662156078 168819795022381746)) (.seq (.w4 98448903361729226 160654576704750526 157560778752856542 182607202633944119) (.w4 222579312204911422 94085719127824282 114634040890820930 76918210831782614))) (.seq (.seq (.w4 12737092894922338 100839494964282338 189648625407300282 164175483670041142) (.w4 159106464332841906 215226161804677826 162767868161233886 8411412217663994)) (.seq (.w4 68610897906698213 216103832899885058 178949423745272378 85223118530223054) (.w4 76915947317826042 86485160210273010 62704626360976654 25263209214348054)))) (.seq (.seq (.seq (.w4 110271393501217362 218073912971824274 53979323013728202 46798283673110430) (.w4 99576761647170862 28084217796953654 32439993213977390 207801927390528394)) (.seq (.w4 61294137566500530 45530787429025482 42433699313813238 189648840210974986) (.w4 161079061359956018 71708123436093918 91411328786433538 47218997211498422))) (.seq (.seq (.w4 98591749749277894 169382732091298170 98448903350718510 95352639956259318) (.w4 170649408171477130 84232454111429554 89579426403652106 168957826618167722)) (.seq (.w4 203262491693355706 78043011132754546 31458546033826010 75506643979540714) (.seq (.w4 354633375222066 232288532374947014 98870531711638406 159249216337023026) (.w4 99433571770763754 80996995158839914 168395138564293554 169241990307844474)))))) (.seq (.seq (.seq (.seq (.w4 99295106386301646 170509619833803178 83392812745200138 76916084776701170) (.w4 27656142688651427 10203517323379094 70724120612504142 173321191265995494)) (.seq (.w4 199075262549003430 13165494326594010 114634234164353282 76916028923906798) (.w4 91411118403162590 244814173161195910 212831111878611450 46655905634518238))) (.seq (.seq (.w4 191760903267618106 77758306335786254 167972677030184166 47220045302403702) (.w4 43000308629835826 98591749749281878 145738829752504698 161923417510711678)) (.seq (.w4 170649408055347862 229480040472806163 85641547027487623 119419317322324098) (.w4 83952946352823174 29034673701456186 97467799542629366 190353060241672954)))) (.seq (.seq (.seq (.w4 157560065809257178 170506377133493014 63826699445113959 70303664766126642) (.w4 182609839645592794 169662016535989414 160657016403202754 29912550000398818)) (.seq (.w4 42716127865408594 116463074265598338 201609499455065322 91871203897315378) (.w4 191762427910883717 158543583156831502 32158750176379198 33002951756808198))) (.seq (.seq (.w4 159251612783018918 89303543594030350 83952448051682182 42010984389610250) (.w4 80997506226521262 157420019805131502 161782598417978050 27202479425915018)) (.seq (.w4 98164864353894942 53416673827031698 223844227327001842 168819417066183254) (.seq (.w4 11473075362533422 99010092246696402 127297842141266814 352825150341998) (.w4 99295467185439542 33289275764052910 157420036917100558 78046120581722))))))) (.seq (.seq (.seq (.seq (.seq (.w4 159106748016558894 123396753465479866 26955457435209641 228490286668515962) (.w4 123360718620792958 25685534488724866 99856252474825710 51585248209733770)) (.seq (.w4 172337996079891662 42997920566941066 43418844526347458 27796527976092378) (.w4 28921564624388994 200063693465917898 159108869660807214 127335272846660298))) (.seq (.seq (.w4 31033120864798501 168819764919078834 31174227696620042 352825150343938) (.w4 175432296665776950 168397213168768566 99295467185443242 138556678039178787)) (.seq (.w4 97462637032833790 27801806582518458 248619600097381098 99152569351607078) (.w4 28921564624388994 159109084354517450 93663828757648074 168398510342079694)))) (.seq (.seq (.seq (.w4 100843351913205806 49470873332190754 189083197208200414 239469065020446326) (.w4 99153445575792830 32159476043811582 45953407757516810 232292483878552894)) (.seq (.w4 42996958475651686 42855885998724490 98591792699872122 98448903361729226) (.w4 95354589868788502 162484400463874186 157560065809258038 25684593956128263))) (.seq (.seq (.w4 89579426401557486 111536600671624175 33847797825995042 88737088905218790) (.w4 58478541895964930 72129953560855742 98028799582735626 160933775360199374)) (.seq (.w4 145874799819821530 115194139024233158 182752892272579258 28218731886448163) (.seq (.w4 35818332909011998 169523473874226478 201473090148600558 77900895084156718) (.w4 73677395937133890 85641392411706558 97602605755865154 13868086577924750)))))) (.seq (.seq (.seq (.seq (.w4 24278249694108594 99858052000844590 200060687047528950 12880944211366578) (.w4 16541463255126066 168677365218610378 92960136938293975 42434566870075990)) (.seq (.w4 85217852801358178 83389833118816426 114210398184082738 172481469344321058) (.w4 182752488545260322 161079061312769226 168394060676928046 145738825446789818))) (.seq (.seq (.w4 76916084757959038 10630639001212514 89579426401550762 98307954239050154) (.w4 28083045433020222 75083469520442002 223843892278657946 93522962264427178)) (.seq (.w4 100698413870155990 171912136998722314 215546865807720846 113508793887167874) (.w4 159249246370074986 165580689521841546 168679018908550662 168960158837836530)))) (.seq (.seq (.seq (.w4 98448903350718510 76915947377199894 14988609233163874 159106464332841906) (.w4 223842998881912327 193868791461774114 156575204027728278 157556123106738866)) (.seq (.w4 14988609173524850 222681954384412686 123501035170497802 223845996830983022) (.w4 71341583565698 169659104611997162 157560065810174666 33290568625490694))) (.seq (.seq (.w4 25689447168802830 137714177136826555 99853752881058214 28257906331287566) (.w4 141512375637053325 185283783286785998 31878001129884182 197386872186536718)) (.seq (.w4 222717936585871290 99295467185439450 33290568625490670 167412097942618126) (.seq (.w4 72332825432734 232294051407661802 169237794114439938 28257906340336334) (.w4 202596474266783241 40040672499407766 70375187219246 140140326869730202))))))))
def a10 : List (Nat × Nat) := [(59,49331211389219043978571026146484137771825680752782),(552,675162756419335817815202976181809287495726),(1761,191585146634288431624398380543205985303228123097669678),(1154,40047151730030903743821717926530367520),(876,1388596468680726992011134509504345453671129311533473070302743316783136),(1787,21270224080857965830314506278802833440),(904,48049709990804772942523044288369531693368198160425),(385,328066433491033150675493128751045484748832),(14,1918038332749527127231009062107446656603783184),(1582,3114320549019157093159361791569462610832339744242081849376),(200,381659463419551985923771301645840978425685790521925664),(995,145644881347931373768696386380281484770423598952529813157051736096)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 16537395894092577 493597126365562 167693830682118642 197249081106403215) (.w4 226095103738578946 97462636993515366 197283896206625486 28641069017274825)) (.seq (.w4 27515035819507730 26958786029585183 157556397973248470 97322977684558198) (.w4 98305394604736654 42998092361438758 186411804984548142 12884581069853178))) (.seq (.seq (.w4 247631813506701762 140105030828359682 99295458584625622 493081583618766) (.w4 93524916498794994 167693830761940166 161924169189626902 1759245578506930)) (.seq (.w4 194712404682672806 173039737695310274 157138544823834238 28253461045512930) (.w4 5700012178866329 72127965041856406 223703111808128814 223846001249947062)))) (.seq (.seq (.seq (.w4 169242007359787398 76917892939190990 167550833936766562 38497171840668318) (.w4 232288132944691386 223703210550952750 141653143186116454 239324509301315098)) (.seq (.w4 127444876107645654 84236822192262814 180919731412206942 167836251690042558) (.w4 43418814537863838 168960158849635506 99858056339722950 16395983966508642))) (.seq (.seq (.w4 170506200889623474 91411118401323806 225253204198360466 161925951488460418) (.w4 162484400432940550 114912784393869499 53552811298196530 45394838692496878)) (.seq (.w4 31598591969004662 251574284126847882 99295467185439450 89579426401556066) (.seq (.w4 189648672708825514 164175483670041142 27094966755302375 98448946176268434) (.w4 79311782120229602 202595031225402610 119421662393604006 98449401435590542)))))) (.seq (.seq (.seq (.seq (.w4 160936288113986274 140144364261937634 31033498833322869 31600383033940426) (.w4 169382732091036346 248479123490048774 70375213302898 25544801206469518)) (.seq (.w4 28080133279122178 45389434530267606 25549757674490098 160797491832359658) (.w4 69033839534772706 27058889982805914 98446377792247270 161076162195555102))) (.seq (.seq (.w4 45389434565399006 98305915257293042 52249654916354526 112240361094055178) (.w4 109817253363257822 70164009636004434 30751404379309298 236125256706628150)) (.seq (.w4 73892794538201 110830954835809818 113793086412098750 202592445654434266) (.seq (.w4 69034733842137890 189648891836305294 161079061359956018 90008498105815518) (.w4 69456568335140482 244814173150578102 157419680508219774 99856252475216578))))) (.seq (.seq (.seq (.w4 201608799419437558 170649408135039694 222757115181073926 187573610678259173) (.w4 184296688065380785 99156224276763858 76351069008364418 42855447860019210)) (.seq (.w4 145877424052967882 155590080263820558 99433597540569518 54259505321284202) (.w4 493081603933170 157420028400568818 169382732091298498 99856278234271790))) (.seq (.seq (.w4 201608799419306410 143870554406193870 12739575241967618 139545658553473946) (.w4 97462637056557882 191339704423093030 194014073063410278 42574411082304250)) (.seq (.w4 168679061900825466 76917978839059186 157560065809258038 92960136938298267) (.seq (.w4 42434566870075990 85358590289713506 172476336830224554 118997173664682786) (.w4 163752983444264010 168679018953773534 76916084812222510 53417274069846734))))))) (.seq (.seq (.seq (.seq (.seq (.w4 124630057561295054 23721879784194442 356209587061198 33148967773471698) (.w4 16537047954030594 237360927527606214 137293734320607270 168960158837838522)) (.seq (.w4 91410568589939398 200063276987909318 157560065806636426 195386221815991026) (.w4 99860650447407438 14116336734900834 34273063802568994 14848863928913146))) (.seq (.seq (.w4 91127534527386430 74240328660878534 16537047954426190 118858021037085102) (.w4 145877922221591862 83112889402461338 168681467007798026 168960158837836530)) (.seq (.w4 99858056339722950 40181000907360394 1619449800622990 99011818916613662) (.w4 185145455383219578 128706978055525922 99295467185442382 167691335243073674)))) (.seq (.seq (.seq (.w4 93522631734528770 352338828951918 15974033505059262 145597327802175366) (.w4 6551380992953038 31877043286645302 15698313865003910 232006142656322194)) (.seq (.w4 169241990296965502 85782288805466830 248615343902100226 201607729861035178) (.w4 54257383492489642 121426226633706082 99008838120440709 137714177309475214))) (.seq (.seq (.w4 169237334518993318 91411908620128974 248615343902100226 162482708098253994) (.w4 100982178142557794 12705263894201862 207236439090725878 239327867872808806)) (.seq (.w4 83393071626917834 141515433764919746 99153265078243258 72552376496363006) (.seq (.w4 8519619703409386 99858408538051762 42998156778211466 42017727484599086) (.w4 54257383439008942 99295153682977290 23721341785838258 27802085689197102)))))) (.seq (.seq (.seq (.seq (.w4 352382757831698 10766793680551938 168960506598720066 84900219504495342) (.w4 19952586312452386 36702215688752401 97883556836609281 236087336648344343)) (.seq (.w4 63789866965205806 10206463754570134 12315369908011786 242984121919799298) (.w4 114491065683089794 193446677797606506 119419398869682498 98451046550670550))) (.seq (.seq (.w4 85781618790566626 244814173161199874 160938220730127026 157560778752856546) (.w4 170508404360156430 81417932006426134 161922184914997878 42152160041702130)) (.seq (.w4 162483086110164134 36700330336261730 72552634158225701 72129969816570542) (.seq (.w4 15974540408982238 19632881784521486 214280241492593842 98450320654142610) (.w4 161078962513449386 231905004810866738 161077493554023537 7248537014668419))))) (.seq (.seq (.seq (.w4 110690083989160342 1618663658917815 21181625608772026 27515014476398898) (.w4 4433456378610078 112667774707761154 70727380407879682 16543730918036858)) (.seq (.w4 98026665126990198 167970602601351306 170508404360156430 169100544149885306) (.w4 55523423834280318 166283848673855330 197246160626848314 161076162195555806))) (.seq (.seq (.w4 97321762261373406 121387202756413366 168397346405024966 162484511984524186) (.w4 41870684925923754 15945434567607814 72127965036609886 193444276998310610)) (.seq (.w4 115482524656145946 197250502888197326 161078507190421850 58624038108205534) (.seq (.w4 42997422338803166 169101231334038318 76916028981709590 42152160041700046) (.w4 162483086110164134 225288564732401250 12737170056613457 120160270))))))))
def a11 : List (Nat × Nat) := [(199,11843386218752508502048),(1653,25813404156212425708430060211095843520910223983359191956062239),(220,871548477932228351926114451486),(221,174245509740037588846006575502488307605536),(490,133595711753673661905977498),(1677,10425440815925466122511476016234510),(385,40047151730030903743961342709655412768),(1766,12856981847408835823063326084813305005278618121466509080928303),(76,1115789960674250471926892204948472747903580018624247906336),(141,1228113899411116614940997525649),(197,8843759537202694562800541167460393),(139,10425440815925060294141854406000651),(1600,40047739964479784897588885797237956640),(916,217629829928288565096753970114524205865708490332582193730150334472)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 63127852491014969 156575238333467346 169806782822159162 145738842638062258) (.w4 95354585518641534 53417342719070958 111963683562260686 16537048103588834)) (.seq (.w4 160938220747164994 244712116251201586 80573597260125761 160936773339645966) (.w4 80573597376747075 73677656942151694 79307732980012694 200483925900465970))) (.seq (.seq (.w4 16537048103588834 30751404459133066 200483977422379770 34277045298336726) (.w4 16255633056403866 33143689253684114 189648625532344262 74666522682527794)) (.seq (.w4 165862164499335482 42017727492593922 54257383439008942 157138553413767690) (.w4 99295458595246458 201611389282093846 57496939984622091 85782013934634254)))) (.seq (.seq (.seq (.w4 42996597664978454 42292914691576562 168397586797102274 95352695786770478) (.w4 44686074628606090 79447615773378055 216671211013212546 116184721633121838)) (.seq (.w4 157560065744245434 164034539914203638 161920136215599462 199814396370028286) (.w4 31880041147210225 221312743504550222 157277216449173422 98026708011258234))) (.seq (.seq (.w4 189648681298757962 51444549338993206 42998049378731958 81417932103031598) (.w4 164175221685293686 21041071832795954 116323066839630502 192464449022394862)) (.seq (.w4 206399169730382530 76915947319528174 44686074628606666 98312266514925862) (.seq (.w4 96195046149652482 99015319376041206 116465582381930430 171353112648811826) (.w4 192461558470084962 28077143975598226 98589687975971314 145738473259340146)))))) (.seq (.seq (.seq (.seq (.w4 95354503912952190 189648672708822262 228773784666706486 47219774620763902) (.w4 52849544730314166 44126341755765958 170649279210521782 164175221618841134)) (.seq (.w4 221351037502817798 45530332150306537 76915947319527778 170645568341608778) (.w4 80573597259040355 179199881579530254 192461944863392618 28647167751554118))) (.seq (.seq (.w4 100981817246810114 84237462190623982 221314826535767282 52848221849848102) (.w4 81419125995014534 170651675881309382 164174732076717614 160938315278520886)) (.seq (.w4 157420019800540678 99856278245020354 76917978896732586 201611410667407690) (.w4 41870861143672327 159106735007796018 82831006421289098 54683397001384554)))) (.seq (.seq (.seq (.w4 97180599439394454 42292910234470142 42997134670369274 145738808278451394) (.w4 162483086069928318 188944413029406306 89582493016462786 232570608651141134)) (.seq (.w4 59327845746940170 82826629730735302 42292927402804906 168679018880369858) (.w4 159106778011734062 83671402573795834 165865282609022718 232608842469541482))) (.seq (.seq (.w4 249182988110334341 41870685048216454 33284431111850806 163753073662431662) (.w4 54259363472546258 99856278244888954 97181583059653034 201611410650367742)) (.seq (.w4 73256845604587015 68615016741275182 70440742908790414 43842749330426066) (.seq (.w4 171067840921146194 157136414536307470 98028597851131950 83671402573793942) (.w4 170504813656344318 71341730072479 68615618170129150 99293375417746138))))))) (.seq (.seq (.seq (.seq (.seq (.w4 42434008539663086 69455391520785586 79870828976736298 43560277762966726) (.w4 42574393795085522 167552981454359590 169806765621318302 62984834390626994)) (.seq (.w4 48384664234430986 170930977496565037 184443249669772042 98028468991103666) (.w4 69455391506500246 59009821708453986 27236601771001358 127863935937615362))) (.seq (.seq (.w4 59008095135009518 46801114068223954 42292910273923734 42855877360682666) (.w4 184161053099462219 169099994255006202 28080133403250734 20618185930477107)) (.seq (.w4 144048510976069674 70379487039026 31878022717183790 174024926036691154) (.w4 72131890618372866 250445442339113706 185005284710356714 48348848508965830)))) (.seq (.seq (.seq (.w4 169662381762613810 98448903361728882 97184177219899818 91410439704216822) (.w4 82404653512198242 85785690387317942 168397586735105222 76916084812222510)) (.seq (.w4 162483983852046078 83812256042621291 230459357493135726 218637356914776330) (.w4 182467964140459262 165860893324285126 88033560455485802 45953407781636506))) (.seq (.seq (.w4 60025979833354546 42574402379515070 168397586735105202 99295106386299634) (.w4 161923417510709998 62982579487574154 97326125889684726 76391450379782)) (.seq (.w4 188799355690746802 228945986958723570 145875186443158061 174275611437503174) (.seq (.w4 88737410982675950 161078966785349986 79729352761086518 31456110805817699) (.w4 43841374772336574 239472251741077506 228913156417719434 47359571484022014)))))) (.seq (.seq (.seq (.seq (.w4 86203015208830386 94933627183237506 98591758268044686 157560065810174666) (.w4 159106777956682502 83670784115675642 201611410650367742 164035330197097166)) (.seq (.w4 94791708639171062 56367518067365263 46797815673066350 99011114582479614) (.w4 99295093404670314 95354503914261230 189645421310315210 228773784666706486))) (.seq (.seq (.w4 76917996003854078 85781803446507106 82406938588415174 170649279210521782) (.w4 94791708637468046 229753952113825415 79452074045932426 175012287464671998)) (.seq (.w4 159106735007797618 62982579468702198 4298284127457846 7533031408075430) (.seq (.w4 70375367705390 31878018415791170 225673509661639902 168817625996395786) (.w4 44687118316539950 111961480360038450 171072316425672975 31457850226840322))))) (.seq (.seq (.seq (.w4 229761365001175946 157134812549683470 98448903361729226 76915947374709526) (.w4 170645568341608778 212837279449941222 195978376360035550 42153474181239566)) (.seq (.w4 98592802002242358 95352695786770478 62987007558878454 201608799419959626) (.w4 85781803450434878 168399875952806110 166283827169920230 164175221707182834))) (.seq (.seq (.w4 209631921846848134 174305018042846250 174342014796892114 79452211473614933) (.w4 37654367006298970 32158518237004590 157134352894460810 44687062543829766)) (.seq (.w4 171213052810465846 31457850206521430 174310794589176714 191901864175274806) (.seq (.w4 100840981129925982 79869819651036806 51441856323716574 244817935537998090) (.w4 168399386467308274 99295467185443186 213093102 0))))))))
def a12 : List (Nat × Nat) := [(1230,12856987990114832886910378973929376335845247774903276472442945),(1738,68307523087767245132188821893003794384398290629906426133537130621552422297647),(1269,5192928283521508480912041922683025),(1154,4888568326419788054665737051578400),(1367,1025091429187089607293945430161),(385,4888568326419418827037092404903968),(487,2477245066339047300150096936806214596316349727502595403732755370178709807755875856797310189769476406902333502),(673,4888568326419419047726668822618144),(1626,2576148299312564865906808038113312),(1726,10425522525106473355875448716001311),(327,122137611592887710667758369991529792805517581049793914624615984423750731161632),(1603,6496540266411231753851621503112048125324105503358397197158667967592579425324277178400),(1632,8196553422760640477890510199214841711131459827617458664149872952371665135162947395616),(1625,246511320443695853276371958799876890556441914723502304597329436867180125214690832206004486160)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 161923335906335077 62982579468700310 54260454452954358 94791708636418526) (.w4 42715655394330119 98591758289407282 83671484253278254 43002906028380718)) (.seq (.w4 191901473179897154 42015708777351242 495315049972902 99432798755423154) (.w4 164034552934106630 94791609854923234 97181789126067446 99295454289531402))) (.seq (.seq (.w4 98028597852572438 31846816541640842 30892478044897282 61435768491805330) (.w4 42434236279752406 99295467185443694 169103159778021866 133209946264244606)) (.seq (.w4 215681623700771514 53411377963407234 126312812816567710 235527186821355818) (.w4 94789741565646890 161780747351691066 160516171454810774 157560778832679538)))) (.seq (.seq (.seq (.w4 251572325680087998 33289275939294874 137431435215175694 159108689215296186) (.w4 135005329585672898 224969611912479442 56510278544592214 85224192139265246)) (.seq (.w4 201049405591586098 46938561759615046 42434369295419314 210052584753530046) (.w4 72270081276974754 99858056339720946 161501192156547810 62702745252205042))) (.seq (.seq (.w4 75053985645268682 42716114856120834 176416316498839262 159951061206633210) (.w4 29632373110282698 217932973528384302 187395820507038430 169241629519581874)) (.seq (.w4 76917978838536910 231588465713943150 62699408055014086 159250620849000138) (.seq (.w4 41872136532853682 162484374663401282 187431954195485098 99008825235150069) (.w4 238905629617101386 170790845704111478 74241140448626782 203864662161425598)))))) (.seq (.seq (.seq (.seq (.w4 96196278798718146 145738464614748850 161501333890468578 231586481443115506) (.w4 168677945127146182 61892044251398234 217939132549890953 61857980894085854)) (.seq (.w4 157419680525912850 76916067643364042 96476826254644834 159108689282535234) (.w4 120124319175578831 215823865462980634 69314830229247354 42715148418353214))) (.seq (.seq (.w4 210052597818918086 45253573048604322 98591749610866694 95352639941185914) (.w4 96480605742109166 169103159639871178 53027996370407806 32025013473444657)) (.seq (.w4 30892061433074506 122653457737911814 94792417244808434 99295467185443518) (.w4 1201077024397750 251572325680087130 33289275939294874 137431435215175694)))) (.seq (.seq (.seq (.w4 159108689215296186 31281800667796162 204565682477793326 170786366053221870) (.w4 74241140462519606 61714700796101814 45253573064333138 98028108169938950)) (.seq (.w4 169103159781952150 133212226802880894 248479123528454842 70375213302898) (.w4 30898529480541070 83391147363470854 62703410906075686 251568275591594930))) (.seq (.seq (.w4 157419074799995378 99295467185443522 96481700879864234 94826841476239002) (.w4 171913498556963089 250447572674744114 43279386931038822 62142788776166598)) (.seq (.w4 61578352782018274 62701125962630114 137149423313161930 145738833981936314) (.seq (.w4 161501192222346006 157560778832679526 33707085885016882 493597117318130) (.w4 168960210320951794 73677974670643578 72412034123893138 99857313233045854))))))) (.seq (.seq (.seq (.seq (.seq (.w4 191162916042904042 193447420897729106 93380627110893214 175295119649085326) (.w4 28640308877396730 31878018217607174 168676815471575922 160514097049703102)) (.seq (.w4 231588607448125934 210088963233223366 25544453322901285 16543065238084158) (.w4 159105936139032226 169103159815374986 162486577947021694 1624031354915462))) (.seq (.seq (.w4 202736447341398758 135043888786118302 98586986416112070 12877984993577698) (.w4 169103159784705690 7922753381142910 181903420609201054 98168493380672082)) (.seq (.w4 202737641342306982 69315994196055418 171917316776199358 232290241908250606) (.w4 72556443752006446 160514097049703102 100843480766026222 231588684729483630)))) (.seq (.seq (.seq (.w4 203755406890046150 205406851800567549 25544453284495710 231589754171497022) (.w4 131519687673451206 41307051096249018 126312731390182158 23718388006585034)) (.seq (.w4 134196182358889238 173319954382919750 91129273978128982 85499327767053494) (.w4 82261669761321362 88741203494110978 203862428866118102 72271781948753066))) (.seq (.seq (.w4 159106735051049714 161219717278795914 157560778832679526 100843369103429274) (.w4 87050312397064838 225816124100774518 93666010646909718 235525498915457086)) (.seq (.w4 61578352782280422 62701125962630114 35541075594251978 10626137815843774) (.seq (.w4 42010881239351310 100840615949963066 98591758233700998 145738834047471994) (.w4 166006020203940630 96480605741978090 157560778768325046 156153120432491143)))))) (.seq (.seq (.seq (.seq (.w4 28640678245898698 71311513555374 493554136974258 89585173160859530) (.w4 157279290794383722 231586481446130042 61543938372080326 161359595664508938)) (.seq (.w4 239466259211981294 70445402947257750 99011732989610194 88737406803412947) (.w4 72412407794304982 163610351920025410 80011575128950870 73960288363545914))) (.seq (.seq (.w4 45811575083042734 42433656302011606 59744891371456178 83670358866728134) (.w4 98591758268041862 99295106386301298 76916028981580202 161501187922269794)) (.seq (.w4 94826841473487346 45389470000027365 21184821074398542 26813491590397998) (.seq (.w4 24278249706166186 96478458199214830 242391434791682422 242457928327960302) (.w4 47924041897547449 119837999281276402 21185864761410442 26810914609627138))))) (.seq (.seq (.seq (.w4 24136528843446858 99295467185443506 1197125588290286 33289275763786154) (.w4 130679562016197302 96199779301661110 89579426373505722 53588708689118374)) (.seq (.w4 53522829143513833 242424045479594730 70299232371151218 11475678030532278) (.w4 169523482390495246 96476826065507014 8767410278568642 4996780203250006))) (.seq (.seq (.w4 64388223408865534 213010017617904350 159244779651272406 11470562745979974) (.w4 89580268184600878 133915665136551266 97462624152784514 168960506730451670)) (.seq (.w4 76917892938404562 162488497764767330 213044265805091526 42716101971220713) (.seq (.w4 53411377965766642 45390775755412570 30054590040277135 233873551498349962) (.w4 166002446872155417 229216722 0 0))))))))
def a13 : List (Nat × Nat) := [(1154,596749063283620462284801318944),(500,114448293106312309295544106176120775030092641605153549220521282682734853062794),(673,596749366179270742586323116064),(1465,39790412584026772593271372775913583322086766297258269818811321847192794097415017214509067),(1722,42041622530409446965592851664254148684),(1513,2832522711631485156320657763214144410329923616),(35,40213934033729307561837903201726251153),(1661,188584682903011482834976229426292705256626964673175584),(1748,2698718235788044041612309078503786739064225838)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 130647084544629585 45387992695118326 202209656752900234 28641301029919177) (.w4 31878018217607174 133634074185504818 159247498331230922 96478282014720946)) (.seq (.w4 61685371645006530 84520234231728730 169242999686463739 33289275839813218) (.w4 159106674869207054 162485418329969346 98448903212175070 161501192255506570))) (.seq (.seq (.w4 8837777915580938 100980425827618525 202209515019766550 27236752022245045) (.w4 68471788186568654 78743954092135802 74522014143026518 31459645545453986)) (.seq (.w4 24143705535480714 186977263143947906 168676815446285034 169241981707030898) (.w4 161780747286549198 201608799357438690 166145537923813842 169101051014351542)))) (.seq (.seq (.seq (.w4 28080021746159998 159106464332841050 224267182830032251 66359153960355398) (.w4 43559612236368246 121950466111116590 29909634745305242 205833939139365666)) (.seq (.w4 156151260582843286 99717387584080530 233695198597028298 8937704563999890) (.w4 31878022512574474 125468413638154290 169241629465055922 99294745631199950))) (.seq (.seq (.w4 95354589871278870 165723325457830378 157560778832679538 493597117321966) (.w4 76915930234948082 159108689215297122 32128209872818882 232293875314263090)) (.seq (.w4 190072607397972738 169239408917551826 166002214865539790 165723321162863082) (.seq (.w4 159811503817462386 202169670638049310 76917892939192230 213044265809679970) (.w4 39196595390841785 177259693487756086 98452858892786670 33707128850944622)))))) (.seq (.seq (.seq (.seq (.w4 493597117317502 157420036923525618 173076734678342070 159248507519831901) (.w4 96478282014720946 125292746377073346 121668522907992942 97460712861533066)) (.seq (.w4 251573541281271466 33285612357616346 169382732017238030 96480618625960710) (.w4 41870684962325603 20199825009116258 70300572334624390 69737515045292774))) (.seq (.seq (.w4 49615829496431830 230883674384697826 31878005479637870 251571282128470018) (.w4 168819417121358554 98448903361729226 161501166389236214 170506411497296370)) (.seq (.w4 89579426401551134 237077064407353827 211980472221910 32018515189235714) (.seq (.w4 242421270846964618 96480700227193518 49649957390719414 25544453322901285) (.w4 16538168975891006 169103159710518962 175678287516864894 42996597689882406))))) (.seq (.seq (.seq (.w4 86344409819055918 134617604553115498 14566817692978954 98028108234948958) (.w4 16541587801838034 169103159750885742 86344408751903102 135463940743694186)) (.seq (.w4 12737200125056050 7812225536821038 156151260722828162 28647086335793746) (.w4 168819756277628930 161641925410623534 24136872257850038 231587576620056622))) (.seq (.seq (.w4 192144054073365190 78326676643186886 85641370896630966 242422520689263158) (.w4 157560065798771378 39482068986040822 41870689257065270 162484323165080034)) (.seq (.w4 72027265314130058 224408719138949221 70723661017061010 20759090934617431) (.seq (.w4 17807400628716194 227502156462098838 42432616964358402 230885212061238122) (.w4 168394825097090390 161782190460309878 166145537922894562 31877610354444982))))))) (.seq (.seq (.seq (.seq (.seq (.w4 169103159645896706 231689660480033150 27378992737092186 123075670155133098) (.w4 98450672745382418 132364000803095650 14566705861296254 236369210840777486)) (.seq (.w4 25548662509869494 98165232442641942 175712491715234526 73677370171524702) (.w4 85641392411313342 130395209272592674 19632881798677010 71991097426903766))) (.seq (.seq (.w4 42154917307810262 100700389579097254 145738808318690402 76917974599273198) (.w4 161219691471509090 157560778768325046 206222106407670510 133634190143461486)) (.seq (.w4 97462624152784514 230288010741353198 80293127451117442 215687461586535606) (.w4 53411377965761846 161780678516872282 162627156553830866 130681894244784115)))) (.seq (.seq (.seq (.w4 99295462924949534 157560778832680546 10626537294465670 493597117317546) (.w4 159108689215293938 217199424399282882 99296592433972982 94791657134821802)) (.seq (.w4 42014363492784038 235668748063442086 121672328390055922 13447669333296058) (.w4 173041601811385042 228910308875768750 493777388635070 83394098022127334))) (.seq (.seq (.w4 157419680549767950 169382732091167422 166006020203940614 169101051014351542) (.w4 121920350882828670 80152729161636686 230886032253847622 186829756705085274)) (.seq (.w4 130678836129759606 157277117560325890 160516171533849278 231588607448125934) (.seq (.w4 206291177056441030 75648781590661305 99012544808813950 352825150216410) (.w4 28923828116851182 133635946978810274 157280437713964674 99295467185443518)))))) (.seq (.seq (.seq (.seq (.w4 160516171570942454 157560778832679538 33707085901271790 162484374537310638) (.w4 493665721061754 84234464272910834 168679035990382502 20340614073518870)) (.seq (.w4 202735352077681406 10207511682942906 97462637099291718 169523465284555478) (.w4 166145662482057966 88737857687456438 80157518166658743 93103210905798854))) (.seq (.seq (.w4 85641370896630966 193166190768231962 78604960383175130 28077143969956202) (.w4 157560065809254898 76917974599273238 161501166448219746 100841303225864714)) (.seq (.w4 42716676426143654 72552634310662350 132542607161494242 206959838980016665) (.seq (.w4 168394825097090390 170508404354125870 5418537379858395 10210539658609242) (.w4 4433404999434446 70718795874522 28922427883323402 157279320966890298))))) (.seq (.seq (.seq (.w4 169523473874621122 28359601498981038 30751358131044582 169241981776894546) (.w4 129232446809117390 96478522591218338 231587258683424814 223388502337721030)) (.seq (.w4 42715122877925974 95777936136800638 99009735953549542 28921564601587002) (.w4 24136528650633446 132508174315752842 133352758218263002 100980434276783474))) (.seq (.seq (.w4 99858399947851962 201608799419306410 166145533627929066 157560778768325046) (.w4 213009266058138350 129273754749929659 42432870301762870 78181639754288826)) (.seq (.w4 245941142551857154 32165347348252030 80152729070403586 232294270451254062) (.seq (.w4 130678836183368370 159245535565518878 14989558301000690 168676613566693390) (.w4 5863 0 0 0))))))))
def a14 : List (Nat × Nat) := [(1748,328066765838641486487167513334996840595502),(1436,345766932572210211555522223302236871073838),(1543,22016366377546825483301309535674043921354841243680),(1365,5192923327529409994474836735533201),(1532,4807443645206058168165774654677137),(1661,9372080986169405087809),(1513,5152328788390807953180882901671968),(941,631425893485920085954864111775),(502,23386869886714391678229269261425936860375283630153),(57,460087682335461485711025846976803202351116),(558,40047780529298992200636986521284886560),(1465,1592283843880275775397105289861418243624481233229980686136579275761127843759654129382842735045573854316832463713466991353190276654202212608253362187)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 168819421349615333 99856252410204866 201608799419306410 161641934000558702) (.w4 162488497764766322 100843613906211526 163469485583567194 78604432166031902)) (.seq (.w4 45534927769081575 206252071356925686 166006020128966978 84236345475142098) (.w4 52391929941530534 80573597260121462 25544452256533166 157560778832681534))) (.seq (.seq (.w4 24137129965426407 49194325742128978 93526355404720370 42997503863358942) (.w4 157839449106088842 130259591519732166 168819416937206698 170508537500863214)) (.seq (.w4 12737599620582194 89579426401554862 157420036981852854 52677356258659026) (.w4 98030040859215038 99015124897862382 95913558289357038 130815523373256010)))) (.seq (.seq (.seq (.w4 199922483439141466 25549319674462974 1760827186420286 157138544766551282) (.w4 98448903361729226 1197125585801718 159244878258700350 157420036923524018)) (.seq (.w4 72132771155483062 492969918664330 231730065268771314 20758785979121878) (.w4 30048271984951898 2185144091482330 63127113759526486 161780747340548818))) (.seq (.seq (.w4 162488497862674570 213009081433002694 2221470928275642 1619393802469577) (.w4 126740497142317742 70375378714838 31878018261260262 230885212060583094)) (.seq (.w4 168392909504844714 145738821151689458 201608799419437558 231588607451926994) (.seq (.w4 100843613906211526 78604780105304410 89579426401554862 168960210382424758) (.w4 78150880248926586 224408306811996762 230882123915396478 31600383033805570)))))) (.seq (.seq (.seq (.seq (.w4 206250791361905534 168819416912825834 161780773121626826 75264575405625810) (.w4 131807257273765509 46802857851815494 47079303402690534 42715122741742222)) (.seq (.w4 95495748337736390 38491894233503542 232291049375599354 28646373192171734) (.w4 31878018217607174 121668304068477782 2187819956373594 145738821097034418))) (.seq (.seq (.w4 98028602150030102 160517258081536662 231588594563224038 84236590280282822) (.w4 159246866901571494 96478282014720946 157420036981854730 126734110603509823)) (.seq (.w4 122939013085070218 177124479436659106 168819416923571062 166145503601431030) (.w4 170508275515857334 78608387773368966 493597117317546 159108689215293938)))) (.seq (.seq (.seq (.w4 2184469905478338 99157040446871323 98165370967363974 25550148599742466) (.w4 168819416957259242 160514135726428874 28082332434502126 7536527467387703)) (.seq (.w4 21181625505349762 223843892229637006 72135442580964022 63124704174739082) (.w4 231586541564791506 12737599688872646 245134375886848014 70158469040115333))) (.seq (.seq (.w4 43560380866562790 78041138537107082 230882579144710990 31878005479639810) (.w4 125327513109069826 169241981707032562 161780747286549198 166145537923813842)) (.seq (.w4 162627147835314926 232288399240890863 70375213302898 223843892234355598) (.seq (.w4 245097065535832758 163190080776507050 33289275753564942 168960158774919182) (.w4 96481700958900650 78608387767734794 72587573723955263 70158941528070033))))))) (.seq (.seq (.seq (.seq (.seq (.w4 120264287702287686 97883569563043658 47538216453607914 69315564703781437) (.w4 66781941888255166 27373752961666798 72130614968648010 12315369912078086)) (.seq (.w4 126734887992623106 98451046550669326 161641903936572130 130253050290311794) (.w4 135319861715305799 93348244156518898 80578592457950398 72130533478828770))) (.seq (.seq (.w4 27374088093472567 14567169906381874 5981345406714066 209069406593685222) (.w4 122934932666781422 98450672851813702 137996184767762858 231587567927493078)) (.seq (.w4 5387185142305478 120264313415991430 97884982650273794 57354394175870694) (.w4 86203015208835898 161360699550534018 82267601121645030 42014351610808066)))) (.seq (.seq (.seq (.w4 159103797251736750 162487582918513142 94793198918767342 23720980897564858) (.w4 173324511301144034 31879818016129026 230885212060583094 168819417065001898)) (.seq (.w4 98450681456169682 166145662476945546 78604457878295278 132507053351045442) (.w4 162484323165077566 97465566172746230 68715803652982530 130959228721498042))) (.seq (.seq (.w4 129127425117455106 97462637000986090 166006020147055342 166145662477996526) (.w4 83390034972840686 2185474863860338 161782701492475814 89579426382414622)) (.seq (.w4 246367790574965162 175713771499751654 85499327737956950 157560065809254786) (.seq (.w4 100843613908963830 222548672958499630 192179198733912666 157560065810305714) (.w4 84236590205178358 93276641670794030 125610353758115933 14566817692978678)))))) (.seq (.seq (.seq (.seq (.w4 161501333892956510 88738059611869798 157560778832675182 173323768271771855) (.w4 42432367856255402 98873920446333150 236797913222156630 145738821162042158)) (.seq (.w4 24136872332300754 169103159740399662 72131799268954494 70744761893318) (.w4 126594107364016350 231588474270059890 125083150899417798 14285076275860429))) (.seq (.seq (.w4 24136528650633994 121564949858684286 6016577024884941 122091916549232733) (.w4 20765851201637778 98450672755999322 165723321167973090 157560778832679538)) (.seq (.w4 68718805730003758 98027386615039930 165723325458748014 122127663591002738) (.seq (.w4 27378992750074297 122231245225001130 121527308787320834 10344581217321742) (.w4 206250791336345810 157274536343044822 169103159719301498 87611857945334142))))) (.seq (.seq (.seq (.w4 66504740496410442 73677387351398062 93382190501528766 130958434166311502) (.w4 206250791343686086 125049083192348322 97461434427312730 246367048676743066)) (.seq (.w4 83389833118813878 84233785521933102 159106778063375154 201608799359930870) (.w4 165723325457830378 98061737830846986 100986284061559153 28921564624388990))) (.seq (.seq (.w4 98871107152714186 175713367769811030 42433656302278346 187112314037798578) (.w4 98026214056199414 161219721474282222 201608799419961810 169382732080157362)) (.seq (.w4 99856278234271790 108268466682401194 135570345373274806 181347394256835254) (.seq (.w4 169242007487451658 31565341523906606 66217961178334062 24988057543704578) (.w4 108300725052835514 168678838349532186 201609482326184650 60627120704525878))))))))
def a15 : List (Nat × Nat) := [(349,1025091429187103133486325932177),(1465,10425562139187730488044245487976479),(515,631413500741777824811754692753),(1750,10080988998908366098268641104781385),(662,347130055983354160164721701963158586007625),(42,5760590582864879084365091824631819),(1432,72845344639078090223919136),(1154,3568489501187277186800614950362701194993180704),(430,131654025116268510738635883692463434811744323966762370481025974276)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 4011875410839225 60627528653013006 99438231832826745 237358633888716298) (.w4 115197643702338246 168677154838089626 169101248513774294 145738808306635466)) (.seq (.w4 107348535006531966 107317293426083513 89580268184600690 145420286017212842) (.w4 142185007263450282 97462624226581214 41307424794055354 194995421540063750))) (.seq (.seq (.w4 155590153224913858 168960158714108442 145738808306633454 14989558494990718) (.w4 107315068618080558 66257028260893194 104255703440101413 27092724594184205)) (.seq (.w4 98449053550446426 168678838359758434 58624848731935146 42999075879061894) (.w4 42859553960695178 98591792572863354 157560065809258038 33289275844135050)))) (.seq (.seq (.seq (.w4 157420036917100558 186130085038951867 39903894954646062 71199850038274) (.w4 123641480774353606 201609456545108666 13159412585136926 33289164230689730)) (.seq (.w4 168960210314526734 41307424683823482 168677511217617414 157560065809258038) (.w4 245519475668195835 98869397757696558 163190080623022634 245803377112581314))) (.seq (.seq (.w4 112945740836047910 157281283841134010 201611393521357502 157560065809258038) (.w4 159247502484244618 14995927925068102 66217428605272366 89579426401553134)) (.seq (.w4 168960210388193802 117874798912835962 31596538945935854 169241977294357214) (.seq (.w4 168398510205637326 123677816125329454 24840362207812141 123641515049685998) (.w4 159247502480710230 168960158910452038 33291801380063982 89579426380448170)))))) (.seq (.seq (.seq (.seq (.w4 159108878255328234 251821937371447706 194008519710803586 123643237236936262) (.w4 169800177077781698 118857247985832366 242002520138518474 157417889411695002)) (.seq (.w4 200064492395238082 107317143222555314 162484164053369778 185529216028447418) (.w4 23574291874514070 140529897675886510 99856252379402162 168398510300926378))) (.seq (.seq (.w4 107315244858019886 144574606925959690 16539835475886138 168678838359755502) (.w4 95914168239557523 99438231780791162 237358633894479042 228910308663431898)) (.seq (.w4 140529897675886510 33286436875210674 89582686251190934 168679018908553738) (.seq (.w4 145738829752504698 107353671931859326 187958134877526393 159104587619439286) (.w4 105486057008301915 186130085038951315 39903894954646062 33847368126628866))))) (.seq (.seq (.seq (.w4 237358634085843314 168960158837969278 33284873419952838 24981735342669838) (.w4 36135091108774686 186409382531896173 104217211884997542 42434373612012006)) (.seq (.w4 145738808278451378 159106735007797630 107314673668395514 102387044798598055) (.w4 159245569825768386 164034552893347086 168960158838229926 170509619833803462))) (.seq (.seq (.w4 89579426401553386 17102745627759018 39939117801346890 17102939976440185) (.w4 187926288815949658 104926353932222950 61259194878461038 196964694139536654)) (.seq (.w4 214872749258118678 74804537184423417 214841464872310050 168539325002482398) (.seq (.w4 76636503920022202 169801087558289530 74841967784563378 73400731291686173) (.w4 175008752552317478 84514251404282602 198938450797072242 99293306872988674))))))) (.seq (.seq (.seq (.seq (.seq (.w4 95351987129354990 61996304621438134 58619781753669674 168397586735105222) (.w4 16961841758408750 28080330847619150 139159047259622378 186409382531896173)) (.seq (.w4 76636503895903934 31596457557921471 211808489504786 38351728149725810) (.w4 139123798421343934 42292910253083346 169241629530067674 99295106386301646))) (.seq (.seq (.w4 28080404027214574 74837900412522922 190212846626605093 163471555610872554) (.w4 221174303910987470 76351876326165674 16960308366084138 62699940524263690)) (.seq (.w4 244817935679555938 36102200189062370 164174732076716462 168397213102707254) (.seq (.w4 99295458595246458 201611393579551470 107314673639559918 159106464332841906) (.w4 229439574337850006 200873532132888598 31877296692464386 72947914445854))))) (.seq (.seq (.seq (.w4 229479653986473438 169241990242310746 170650357263962830 61996304621438134) (.w4 42997091626322042 145738808278451394 28082272240996734 83110826744189354)) (.seq (.w4 133493710409241778 194996933430415910 168397586734580918 98448903350718510) (.w4 107314673668395514 74805177107153694 232428149022560807 31455793014577306))) (.seq (.seq (.w4 233131651636200330 189650944618332870 164034552893345054 157138214034280998) (.w4 168960506730451318 99295467185443526 170509619833803178 62703890850089962)) (.seq (.w4 83108048946398390 169805468598600882 161923288704422578 96725922524760194) (.seq (.w4 179652716037605498 84515896184347438 145877874974986670 157558820181577434) (.w4 168960158848586418 99856252410204870 35537231669432826 104959837484941326)))))) (.seq (.seq (.seq (.seq (.w4 234966053615109001 140667839041444398 157562861889852938 4016183273788118) (.w4 250972410041925646 185708804589946006 156997455124041358 101829725516531790)) (.seq (.w4 169801087558291882 74841967784563378 74806001724627321 71340550230442) (.w4 24988100619604358 115480896848855710 164034552893344966 169663850523068494))) (.seq (.seq (.w4 201611389291532998 89579426374292206 41313622276149674 140667839041442970) (.w4 169100900695873914 83110826716531438 130539709212460790 96794546376871582)) (.seq (.w4 96764026313052089 168397586734580918 99856252464468014 41313622296595094) (.seq (.w4 189644484989097114 164174732007247058 74804884991316534 98448903361466750) (.w4 201611389282093846 96795409614443246 228069135109265785 107317190429182654))))) (.seq (.seq (.seq (.w4 193866631218105255 98446377934068718 136451997011510046 183457232601025826) (.w4 136199561293529558 6406530155744805 23577298352936574 140671442523718478)) (.seq (.w4 169103335934990698 42996743678001950 145738808278451394 97466050522878334) (.w4 23576065555895934 131663947010348210 169801070377897510 99295106386301618))) (.seq (.seq (.w4 28079467687381742 104923953019421402 127476255138584162 6404996852419701) (.w4 244816243500451014 99431952526281426 23578389268207230 145877917923611918)) (.seq (.w4 74805864306512442 157420019800539866 161923417575199426 493596995162862) (.seq (.w4 107315536895871474 229439574388315746 74808935178505430 201611307627253534) (.w4 138281584277294058 41870685045853506 107352374803499942 0))))))))
def a16 : List (Nat × Nat) := [(430,23204026012851241862924255348576706659865002876960),(1154,76776087632354550456369217),(1662,2832475066948485451563926281741350359926046750),(878,1262929741877109739436075684112653323810952725239764869131),(470,1477480615911544025284435035680471472765463606959697928224),(740,34397932745466108300776622161909989392),(256,23020568826294470488835267124343565012834611118112),(283,23204026014212371330608009203500224336657608187936),(1526,91057046933550092507142664480487456814),(1385,41874880833624443027268346049974575162),(1377,343035533003670870960483774826187629895712),(762,42208100630140261915860848944739786784)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 109430125353311081 200060884616024694 42855877396596874 169801104738683162) (.w4 246963916043129522 54964605628648961 32021895438730114 97882929777677978)) (.seq (.w4 250443191820685102 14428158822651982 156855991789882066 99435895291580782) (.w4 66359987263445866 42433682071292294 42292940287837382 168679018880369858))) (.seq (.seq (.w4 169241986002127602 99295106386301646 100703825551887086 493596995160386) (.w4 76915947374709234 237072486138289003 31878001184675994 235249826399322970)) (.seq (.w4 145877870593114822 157138553413766422 168960506730451318 99295467185443526) (.w4 218924698713233487 159109883226295086 251573859051280463 98451020826739158)))) (.seq (.seq (.seq (.w4 218957202995484258 31884203117451721 197666633471296086 109142684795345378) (.w4 17100045302565898 168819416969841362 76632419443215086 169801087558289798)) (.seq (.w4 159244869789225650 168958088517714866 169100900695871866 159110733715147106) (.w4 73396191505976351 185986276802892730 45534107344902118 109144832259983094))) (.seq (.seq (.w4 229478545883072866 159106777956682482 107314879826825722 42439033632133874) (.w4 47218726610601138 58619781751047906 168397586735105222 222263010452770862)) (.seq (.w4 186412612358441034 17100045168083334 14993484020385626 42855877387028610) (.seq (.w4 157560065809257178 158964039067963746 34835073229853050 157138261292679182) (.w4 74668020461308694 161923417591321890 129972460091250863 95074957470143966)))))) (.seq (.seq (.seq (.seq (.w4 97461228243059078 34271599285436814 109146700518723946 42996606285448834) (.w4 168397586735105210 157560065799033202 83390035087395606 493644227611626)) (.seq (.w4 218919501894584818 187990622084172831 98446704200325645 224271950341014166) (.w4 37509673854636422 78011666596746 24988083438029522 101967434980856502))) (.seq (.seq (.w4 168819417054516446 201609482326184650 76632419333114670 157560778752852342) (.w4 99438506658695558 161782753120424366 493597121778414 157420036981852658)) (.seq (.w4 46484292688744954 98307375628748234 61292861961212894 62699940652980198) (.w4 76636770208123234 6127738457918102 31459645659617874 233131651636200330)))) (.seq (.seq (.seq (.w4 116038769989327390 42439102455288862 73537667765307010 42997787375109858) (.w4 159247502696452726 164034552893347086 98591749668015134 168819421349613938)) (.seq (.w4 169382732091298498 161923417509399302 107314879732848226 159106464332841906) (.w4 109183787572204270 101124736637665677 170506797905026030 100702610076145742))) (.seq (.seq (.w4 89579426470496578 23438449560752554 31461917697310894 175430200535091962) (.w4 159251621434687490 131379207953521242 168398510244039882 157419680497734330)) (.seq (.w4 169241990307844798 99295106386301646 109179840338789298 77457617392005) (.seq (.w4 168960158910321814 187995260620577370 23438446209469877 101829631051500262) (.w4 196967644746947042 237360777240711070 157419680509397746 169241990307844798))))))) (.seq (.seq (.seq (.seq (.seq (.w4 492703693474542 100704353841514994 42437208387423210 73537229642728626) (.w4 58619781753670182 168397586735105222 32127101771386926 30892761339199498)) (.seq (.w4 250586115347782090 131663904112186658 42855877387816374 169382732090643162) (.w4 161780773110616110 100704353841517050 123537186052180970 61297728199920757))) (.seq (.seq (.w4 162763010598305858 79311048671300238 187957911460056142 101829107075320530) (.w4 58618459038618654 61997107812043142 42997787375109558 159247502696452726)) (.seq (.w4 189644528132622690 164174732007247034 123502048886854198 169662050993770878) (.w4 168960506730451318 161780747351691974 33284538480267770 170649408067141646)))) (.seq (.seq (.seq (.w4 100704353841514626 123537186052180970 33568886858126557 13584189352907922) (.w4 228914934475722654 157281386913141166 169101248524390778 89579426401944498)) (.seq (.w4 91409782612102174 168397586735105222 173429245182152750 216389577192081482) (.w4 158967779961013878 42997830335402986 145738808278451394 83387999235936638))) (.seq (.seq (.w4 34835575793586554 100701003748802574 179408083399022178 156436480754783453) (.w4 71393121997194 228914934505081610 189650880184521134 164034552893344966)) (.seq (.w4 170507236000207850 157562299067075614 168819421349613938 161780790301233858) (.seq (.w4 107314879732848226 493644245042098 60558986408430066 97461215446632586) (.w4 23295088740341374 137293833117833722 168960158848585014 493596995163746)))))) (.seq (.seq (.seq (.seq (.w4 222261528690493938 23294358585543310 156856094782849998 229473782673510754) (.w4 157138544835237042 161923288704422266 116569594850249518 16542252464968734)) (.seq (.w4 85781288212435946 47219319344793722 244818343559890102 118293327297055498) (.w4 76632780147724338 98591749668013754 98451033665114490 83393114541984534))) (.seq (.seq (.w4 33284873436204010 159106464332841950 115622848610801742 228066948994895534) (.w4 218957203126425678 169242007346287649 143062291957450427 139682792583138014)) (.seq (.w4 19914859283944210 109003532093560126 88033560470161082 42713937263135110) (.seq (.w4 42573092415014070 234398997712798898 144612203996977754 168679018833055550) (.w4 157560065809910514 83390034992630510 34838529671010642 17099619956097450))))) (.seq (.seq (.seq (.w4 75508920262400174 98869397843417546 99433597616853354 186413806448084162) (.w4 145738464679760602 161923417510711678 76638522481642286 42434326284241883)) (.seq (.w4 244818343562380486 14287889568041658 32721850533741250 28647206392240098) (.w4 211129855181114 3729670146555906 17099649988755558 100702614435467954))) (.seq (.seq (.w4 118290256268823710 116605817475764274 201607738571688922 107319015786611878) (.w4 633560303243690 6122993455142202 99434452317837822 170927979729852210)) (.seq (.w4 85504546123482294 102955324667267458 168677438252974498 83390009287184762) (.seq (.w4 157560778752854146 171773362376215842 107315416697734318 14748932765847978) (.w4 19917848729420565 3255 0 0))))))))
def a17 : List (Nat × Nat) := [(1579,76435741806488237359205551898562232458),(1287,1820000465800678323524068431640421857409206937560028004757819314282542),(775,154166228256496739433671466761920306417090189198721056),(1335,174244844902891090509405248646589616226330),(1232,9939007179015953025170829154271338),(1555,42207877434492964911838981180025741344),(430,82209649251188262412886027),(1220,1569465522324283960739714825965962463171856983658359791648),(758,191585146768101069592388184777342274261771054706335789),(104,345766931943366368556641127603410502524960),(813,1671696074452718975149521566735733506876153918291889755822471917346873)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 85781172102565045 244818343559890102 114527469836505594 33151145308651981) (.w4 74666097527423950 34411151380646666 102949474892972814 16537408690526742)) (.seq (.w4 113649161853403554 171773362406231330 157138553423860094 98451033665114490) (.w4 100703825607068438 42153959501400386 107354200103655762 141374842282383737))) (.seq (.seq (.w4 218918441101888490 21856177110717114 108298676281082038 20622445559254038) (.w4 243969267273632374 242703712168249366 145738816867078078 203971212835492222)) (.seq (.w4 235953101525682834 187957890169769930 24840362304412206 157138553423862514) (.w4 218923315770364278 237355563045029602 1198212281209214 234119846356910094)))) (.seq (.seq (.seq (.w4 27056819788911018 107312371393561302 166282036289542338 99431437102814074) (.w4 99156649607889718 31600382970496786 169382732090901374 201611393520569094)) (.seq (.w4 42998156902206258 43418844526347458 42574393819076678 30189031010144986) (.w4 70478322271114 168398510261344774 169100900695871534 139965345798979959))) (.seq (.seq (.w4 85782546588962762 168397586735105222 140000963887829038 22729652195099253) (.w4 633806195724622 29207287500046346 234118738264654646 98875531108227530)) (.seq (.w4 85784440675832438 43560754504336582 14566706012554450 168398510331461634) (.seq (.w4 237354171417432110 16539002238865790 99612105036333758 211529301824685) (.w4 83112021866906574 24700264670235402 13022489108480470 168678288679174806)))))) (.seq (.seq (.seq (.seq (.w4 98451029359399282 27514623596497686 70478322271186 145738808306637318) (.w4 140003777091410522 31738483409492121 204986924283266858 98870497276270786)) (.seq (.w4 169382732080288114 99609502245522182 161923834184405794 42998156765104678) (.w4 43418844526347458 157560065809257178 83811873884508031 204955726716146274))) (.seq (.seq (.w4 221455791733803750 100980430073039170 71290044350838 201611307621227014) (.w4 42998092460136526 42716089219744962 98591749679416506 78004155720863790)) (.seq (.w4 97463779529528954 24846349320651382 31596513268271874 352537388057470) (.w4 166284359922680630 99295467185443706 78467302449548054 81980894824565126)))) (.seq (.seq (.seq (.w4 168397586735629526 159104587578413102 24843072242749323 17107183507543134) (.w4 98451033664850878 224938439963119942 134899869806167578 136727228183020294)) (.seq (.w4 249885979960610306 98448881886234358 157560065809258038 133067800069443075) (.w4 171915590184013314 83108044685907538 492677976363618 42017259265786654))) (.seq (.seq (.w4 100843351914646254 61996154297718326 42855877403806086 43418844511799578) (.w4 42574393819076678 145736677973365466 23296841210073470 201084839185420046)) (.seq (.w4 14989605546164625 232290198822387726 221455791695928086 201047683343911538) (.seq (.w4 158967779964682902 157138553279287650 201611307622535546 145738808306636878) (.w4 22729766880383358 13728409842942466 156012279724967018 186830040357739046))))))) (.seq (.seq (.seq (.seq (.seq (.w4 38638017729070050 159247502497481666 14989558301000690 42012874021208366) (.w4 169241986002128178 23295518362110742 145879554308374898 239013576180699846)) (.seq (.w4 20199452492761494 27236288238130674 98453254097405974 183420881019802398) (.w4 88317522137514454 73677396062439146 42716458463331966 76918614608124254))) (.seq (.seq (.w4 60592348587952906 28077143963009970 168960158848322034 163752923253641262) (.w4 113509592731947058 83392109478609558 100838812173273714 220857052965574242)) (.seq (.w4 66079736188832134 117451891576607826 12599005266772666 70379491891694) (.w4 17101453821935726 23295518363947482 157560778752852338 116184060280247082)))) (.seq (.seq (.seq (.w4 86346015199695546 172195304171313802 99149823835738918 354912483609170) (.w4 168960158718432406 6408819363089202 158119270414718035 178526472502707102)) (.seq (.w4 31882626933785450 234964683520540854 175573016826022546 62279179924085466) (.w4 42716076170741374 62705330748459390 211601942697547898 169382732090641638))) (.seq (.seq (.w4 163752923254427694 117868043803757722 83391770223906866 201609529600313970) (.w4 155586579830085710 211634399863968442 88320069005806857 97885171606816610)) (.seq (.w4 228488147796298122 102527262485971726 16537408690526742 182752896567416702) (.seq (.w4 161078962570988270 113509592731947058 94085555843433110 218923315771283026) (.w4 13163703286828334 186272483790262970 116182282094052030 76919761355480014)))))) (.seq (.seq (.seq (.seq (.w4 34693639894928226 85779995224900006 33144990659706890 159251002935937078) (.w4 165580689522496246 155586579830085502 201046575242349170 145877870593114482)) (.seq (.w4 168674281525808406 168960158837836530 99858056339722950 218920240668545450) (.w4 144751322292584823 8381248592746062 45530490916245486 198935439892749010))) (.seq (.seq (.w4 33289275780569050 28078977910770698 42017259204970994 168960158783313318) (.w4 170647282067901166 42439033639209090 76351979409835186 43418844501576070)) (.seq (.w4 229478485727582810 42997091558691242 157560065810564290 104322405386752690) (.seq (.w4 98307367026753718 100841745633838154 165864290576702042 89579426401554862) (.w4 198832957756871362 73394578326401 98305391385581134 214843148328175350))))) (.seq (.seq (.seq (.w4 169239838557148690 84236594520986318 61996304621438134 237356628196919418) (.w4 58623174864212350 197002438293652678 60593499559105629 89580268184600690)) (.seq (.w4 237359926800091886 196998010299945342 143205894152455961 20761461873642862) (.w4 27376428653806170 214277093242241506 3589645675596834 145595931957067778))) (.seq (.seq (.w4 100980434276783026 167830195767285214 237360777211351706 161923335905022662) (.w4 84233725549284146 93522678998565238 64670548828947654 55381492345014726)) (.seq (.w4 169801104738682718 55420194391528114 58202547287165841 245660006862883474) (.seq (.w4 186412612347299914 194995936946362854 201611393579553194 218917564794603650) (.w4 2687646894386 0 0 0))))))))
def a18 : List (Nat × Nat) := [(1555,5152328788390254505822675341418528),(707,944978347898728197044135531276462217945905997902361415495198047350805664100745248),(991,79616669444392823789208930830934338705575121617169690306475215826668285820960),(1573,42540468506036745438811701862324125769),(994,12153946460528324137273772041116831107821565708429528022728736),(1300,25612653335916309528274171154469059732863670549926692700405771),(93,40047172057006348809765831770150117408),(393,2810221961281526668089278625824524463006564384),(625,1846931605591288112034047977843182398318608518356433437883351905361952)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 42855877371300293 157560065809257178 88068173554061734 17107183328105381) (.w4 184758775111289798 37366475357094781 22730085804344002 106475166381444042)) (.seq (.w4 92400300761350146 28922428085443538 232290130130044610 245659731991136554) (.w4 190349989248305914 169382732105847986 161923417510187730 84233725484275298))) (.seq (.seq (.w4 76352615224902006 42855877403805314 157560065809257178 55384988556923246) (.w4 4011875346088598 184757993382412302 214132066812801 98305391382960086)) (.seq (.w4 214843148344165646 169239838528706070 76636770149798606 61996304621438134) (.w4 42855877396596858 98446377934034983 186413553070281823 42855877371302394)))) (.seq (.seq (.seq (.w4 157560065809257178 89158974918924327 83107765531253666 184723552158814826) (.w4 201611389282091806 218917564794603650 42997091617540402 145738808278451394)) (.seq (.w4 156856782083789182 88069169862084134 230037943771798309 80152720678261562) (.w4 83107765561137990 42014343073174818 55385052915370806 161923417565891310))) (.seq (.seq (.w4 13161525770523374 85781829249472590 73818120499955470 42716089055511734) (.w4 145738808278451386 1618727071748478 232291135213863098 31877043286645270)) (.seq (.w4 99011823184053126 177405713835297538 229478537295238690 169382732091300442) (.seq (.w4 91411569318628102 169801087558290018 100702481269854898 244502312397637954) (.w4 173182773197211326 98452476790379810 76352615171822070 99859323313129230)))))) (.seq (.seq (.seq (.seq (.w4 42997920552785822 145738808278451394 84233725477982590 232147713266848571) (.w4 129971781404787030 156716478367470514 156575246979371370 199079669212452410)) (.seq (.w4 93522313800125042 169801087558289798 145738842638062258 201611307622535550) (.w4 13161525770521394 99150523761530958 352099301398486 232293974098511570))) (.seq (.seq (.w4 76352705269925046 62699940528195298 116039371337307326 31180824921179106) (.w4 33707713088654090 60587503864710066 118150403739290098 157417889507119794)) (.seq (.w4 99295467185443522 201611393577061142 84233725549284146 157560778752858190) (.w4 170508404360287502 200236514420654454 204428398076955457 38633464995189086)))) (.seq (.seq (.seq (.w4 102811847121372098 169100544004653718 21715954962862462 213147344894624258) (.w4 28926314973954058 232294412189500522 169242531347891274 33707085885014386)) (.seq (.w4 493597117319946 15028530960206322 197668617945681209 8377469227177550) (.w4 45535949851395618 235806119261832950 42434601360492074 61997193720170114))) (.seq (.seq (.w4 42997787407615294 159247502696452726 33707712972916410 498179702850482) (.w4 168679018805658398 145738825446787826 201611393577061142 84233725549284146)) (.seq (.w4 157560778752858190 170508404360287502 23294307185918326 24565144052274746) (.seq (.w4 180502999370105574 45106474648010754 169523482322994874 169100544140708630) (.w4 119137365553516926 241405486309901486 45535949851395618 61331568307144438))))))) (.seq (.seq (.seq (.seq (.seq (.w4 117589158751572993 12315369912075018 61291930164330498 102815274437771746) (.w4 221170657376932874 61997481457682478 244817935537998110 159106735051051698)) (.seq (.w4 161078962501260018 157560778752856634 42154513546281622 173603103370085546) (.w4 75365893621619282 85645283611839234 168819764842927434 99856278245282506))) (.seq (.seq (.w4 186266487986948226 180499382916547262 29204877849070442 16255298030470106) (.w4 33425164222399378 74666097527423918 42016889907775802 23292451826895670)) (.seq (.w4 157419676213515834 161923335906333378 84233725484275298 157560778752858190) (.w4 170508404360287502 200236514420654454 65234813094003453 15977284864513026)))) (.seq (.seq (.seq (.w4 97464191967628514 191761620426622818 42434601233749918 42997787407616390) (.w4 102389557400900214 12737758512353710 89580268184600690 169523460978840242)) (.seq (.w4 159106777956683822 76636770245087738 145879322420119898 164176067781661382) (.w4 26991419335315958 71005505341691373 63826506199662658 116747272146588978))) (.seq (.seq (.w4 12603094245249434 352180902495138 4151874018148374 1479592653160550) (.w4 157420019749165862 160654847379706562 169100544142545374 11086558369747326)) (.seq (.w4 25125221607606077 208261214133619434 97883556836609269 117306923533371259) (.seq (.w4 112801584470623498 70384002859370 160797491766690586 79306934234809115) (.w4 27376437247282270 226101129509667610 114068071645514978 55522968618996842)))))) (.seq (.seq (.seq (.seq (.w4 85082303604918062 54115503489878062 82121894345770462 244817935537998090) (.w4 98450681456169650 170649146138888982 164176067713370242 118013389929124342)) (.seq (.w4 83389833061270702 201613132902897210 237075697552558130 99151860530878258) (.w4 191757441570768062 169241981717644558 76634609781248718 53416874456746306))) (.seq (.seq (.w4 112804496458450186 16537048038054834 34272703053630690 14848863758124730) (.w4 634300112765038 214133100028559370 26954263483978158 168960158837838522)) (.seq (.w4 100844563095423766 145879313830316378 164176067781661382 164029944416375286) (.seq (.w4 94085555827443762 2991495391417914 19775466191783186 27092089006523074) (.w4 89580268209111054 169100544140708590 52248885989151102 182188099706095858))))) (.seq (.seq (.seq (.w4 24563564506060666 232290224588260070 28647206606668706 4151758054162454) (.w4 1479592614494314 169523469579522774 13018928639709662 1517736373194802)) (.seq (.w4 101403819271325133 160797491832619714 20764605750610755 71208435780318) (.w4 1480846836046358 97466322288574550 85082303604918062 85781111971972278))) (.seq (.seq (.w4 166286468575332618 168960158848326446 170649060184361710 169100544145426778) (.w4 168006087628886398 179798702016629289 101263257900222670 10206369157679958)) (.seq (.w4 97463813970002314 157138583553513374 76634609846653634 157560778752854362) (.seq (.w4 170508404360287502 94085555827446326 31704236406933578 101402028374692246) (.w4 63580791100605926 0 0 0))))))))
def a19 : List (Nat × Nat) := [(1303,96718788228419618148294688),(1230,23295503718662257754506479874785527592090442735681),(524,40047151692889679660415462747914215456),(106,1544894702629312284931959697966576749113085232334726496267),(1282,1186376711346771082812378281189503154176672218837826738644397230465056),(1422,41875570435546735943473404631830601760),(191,40047151692889677852526452734804992032),(720,68792721308878399791477007508522360848),(1193,57676873573934906437078929608137002633445033780493736348962489136561262968864),(725,7528397826353458171030589896076544641866429974486398264883752263515541961049935003664),(451,920858309345941892920204952271773174413119247404529670471092407362806834148884496)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 101967443551259477 11190479339586734 14848863742396914 211799899701358) (.w4 6685041434361870 33144681413542826 167973226894793214 169241986002129266)) (.seq (.w4 159106777957470926 76638243418870266 170508404360287502 83390035052396918) (.w4 26951626326218298 157560778685747250 80573597259043495 160936317992111226))) (.seq (.seq (.w4 190913934595559898 27515014435766862 113930426573848578 54819225342645354) (.w4 42434949244982602 42997787411023326 98451012260926070 164172850863344406)) (.seq (.w4 94087819338911794 214979139920499819 86344615990858742 95068222883957842) (.w4 113932569556615458 169666307347647186 99858421433569650 169100544070977666)))) (.seq (.seq (.seq (.w4 161782753120424318 83390035052401390 113964880652208754 58478949759125801) (.w4 116323010981463230 99433580369613490 71392568900388938 208931344930768682)) (.seq (.w4 71567312868543230 85641787508458374 113928386424149946 89579752819983534) (.w4 32158969240551774 351845868830726 33144681413542826 99433314085573038))) (.seq (.seq (.w4 157138553423467626 169382732091167098 159106777956682502 84233725578121722) (.w4 170508404360287502 83390035052396918 23298735330888306 73821264401072498)) (.seq (.w4 186236008730137286 34269584869884362 157138553466460130 214170243031961978) (.seq (.w4 79312616337116205 249463127415259730 14566834853319126 21889444917975987) (.w4 16293334268182990 14285187946845133 493081746407866 232287428561797770)))))) (.seq (.seq (.seq (.seq (.w4 16255190653010742 157422493703410102 16539624863765186 234961238970269990) (.w4 157560778752852670 86910897700962966 79307213433115651 6122130331043319)) (.seq (.w4 180217714700913754 15974351340247482 55522968738791718 42434601352632502) (.w4 82121894345769398 244817935537998090 27376428834294538 12314974785831890))) (.seq (.seq (.w4 234961238960832722 167973162337370814 94083833473466738 189649875243567426) (.w4 161079061359956018 73821715497423322 170508674861697370 169100892041707894)) (.seq (.w4 98450681456169682 161923417565891350 13200820448859746 24840362151711893) (.w4 157838040447130110 168960158730617502 73857157564406362 139546573472470721)))) (.seq (.seq (.seq (.w4 141232614420322454 71290044352562 140530391678392838 98448881886238262) (.w4 218920240668545450 42855877401837942 169801078968092730 140566374846501554)) (.seq (.w4 140706596925151609 28506112500237125 232290224571351886 29632390490689966) (.w4 492583387726638 23575782093292426 229477476384703658 168960506730453594))) (.seq (.seq (.w4 42998156792238790 145738808278451394 251008416948785534 28641854849358754) (.w4 98870806647736618 190348735125719114 156855948836803762 161923417549640102)) (.seq (.w4 42997091617540402 145738808278451394 218919733746012542 201606853779328926) (.seq (.w4 41307424691556778 98167398192060950 185145579830053630 237360777240974882) (.w4 99295467185443526 42998156783455026 145738808278451394 199251970402357630))))))) (.seq (.seq (.seq (.seq (.seq (.w4 199218766055150393 159108019241553574 140561968278214242 45670627133031885) (.w4 112241645442238706 98305893700930314 71384722772398 73819546418741262)) (.seq (.w4 157420019692929694 160797491834983106 115198442592210994 9223976040764090) (.w4 30751899269529610 159251612856681390 244819374404605618 42433664927598706))) (.seq (.seq (.w4 85641370936739006 181346311887984154 168960158849503922 169100544085529290) (.w4 168677395295965566 164176067757804754 115057902667370998 159108672149460578)) (.seq (.w4 236618328619814810 33988973261291906 34558142383064034 211980288984046) (.w4 168673989319000066 168819421349613938 237073266608935618 208925782890712142)))) (.seq (.seq (.seq (.w4 33427453439705106 159245771688969134 99433314082953146 101829184378438926) (.w4 157418379009264758 169382732091167422 145877484117363462 84233725537096390)) (.seq (.w4 94085555890752714 164176067757804754 115057902667370998 140531237734127202) (.w4 114882587522433398 27373929055065090 55522968618994850 73682150583376054))) (.seq (.seq (.w4 81419143206864054 168399876067624134 98450681456169682 161078962573609750) (.w4 84233725549285946 94085555890752714 158123402182429859 6685041455465070)) (.seq (.w4 99435895496573870 12315369926888610 24699835299594242 169241986002130026) (.seq (.w4 169100544085005006 189647792198193534 164034540023255610 161925161362197702) (.w4 183909114618646954 86207920061482433 112241254550799602 100841457792648174)))))) (.seq (.seq (.seq (.seq (.w4 76636370782851122 83392109476120922 110833192385317490 131944919525032602) (.w4 163753004919231758 218923315784520246 13163243834249722 244815895618686139)) (.seq (.w4 15410864536616962 101824086075971414 98451037960737458 97322311958203158) (.w4 213570459481836663 112239506509989306 110833192400650618 183876524296700570))) (.seq (.seq (.w4 131944919431449202 115197145531222362 163753073638707250 218920240493039514) (.w4 169100887747006846 201611393579553194 30898907527157839 90004018382183102)) (.seq (.w4 35818821660936962 240875086935163478 202455118464094162 210898100581374742) (.seq (.w4 172197576364592134 44827924598952566 157838057526204926 169241238570342618) (.w4 99856278245413582 218919716585279994 42855877396596394 169801104738683162))))) (.seq (.seq (.seq (.w4 234398289038214026 159109883283443470 157560065809258038 21040982531411979) (.w4 203018231574235882 138981175384151446 141793124971910774 210198364584215018)) (.seq (.w4 172338769045952362 175434353891152670 188806485513145098 157138583423619462) (.w4 99856252475347318 218919716585279994 42855877396596394 169801104738683162))) (.seq (.seq (.w4 27514288652622426 234398289032971098 159109883283443470 157560065809258038) (.w4 108266641305176878 243971410387473442 41873816070853498 3593214869048118)) (.seq (.w4 135607813711003650 169241990308500154 200065020706492842 135640562754065074) (.seq (.w4 24986562987365529 169659761688118346 4014065789113034 159249628624001626) (.w4 185600296515732402 0 0 0))))))))
def a20 : List (Nat × Nat) := [(798,68792721308878097560026607450856054830),(1521,1226800998049375728748401359280069957859124941451447757466240184238091),(115,392120343039293691019634806679187569638202242462998532),(1280,4884437637487762267266186604079012383407915142),(381,1020139064493116191847256064145),(524,58488587707665826304442162472796045344),(999,34397932745469131205630476292807147564),(1006,12806832473805675556282234231938392545106139920619896725323808),(1415,23295503717295479027169350218001368805730714664992),(937,190834482086339264841755858592633881392890274633760800),(251,24939525796884648415604812177500527408871549190155),(1555,596749062730218140073514770464),(963,40047172057003325904920984838507806752),(1318,212287766291166731048607863247556036777262910364640858638903427104)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 232292028608746649 185602418258809222 168678318835964057 145487793198141810) (.w4 41025443877558905 185428888756097366 38638103640867526 41592366679656498)) (.seq (.w4 232288107146576518 30189164209313014 234403146611360130 169101248513776218) (.w4 168398510317046474 11474243648688174 89579426401550802 145492234204942858))) (.seq (.seq (.w4 32440882418620873 137013612144689170 145456985397333822 135605425647981066) (.w4 221598101234553355 108861394458968130 243971453480274742 157138553430413942)) (.seq (.w4 85782052661432694 43560754504336582 169103335879410898 31879293850943590) (.w4 168398510331461634 100842548754321454 218919068102889994 214555969802508303)))) (.seq (.seq (.seq (.w4 145173229798757422 100980434441144690 99432794530189702 168675784690440206) (.w4 218919716645571350 42855877396596394 169801070377895446 234398289032972338)) (.seq (.w4 157560065809258038 159108689219358478 100983964918781967 62983365597793034) (.w4 142221646618101898 3589778831906830 168681123474505730 99858412843766486))) (.seq (.seq (.w4 85786180052128170 200063521615054022 135605378381976242 134023886613580594) (.w4 54677345427849790 181765466313398226 168676476323435034 60027092234603246)) (.seq (.w4 169801087558289798 165583575740519990 168395413588480046 11862187550377710) (.seq (.w4 72838335461261918 94227921198714618 168677940739117666 42997194783527638) (.w4 145738808278451394 83813956907503998 136732682719105635 44685580717196506)))))) (.seq (.seq (.seq (.seq (.w4 129692823385344138 95211885148570078 24699895224795910 35537291853236942) (.w4 495138874130898 23576263072354186 156856713345696938 100845022654960038)) (.seq (.w4 98451029369885194 218919716642949910 42855877396596030 145738808306635482) (.w4 185391416275833214 232293986962178714 24988018943399158 157419680497730726))) (.seq (.seq (.w4 157562861833491134 100559316117328582 166288753632941690 99433966860047226) (.w4 234119837775763610 188802276261953718 157134352936010626 99295467185443190)) (.seq (.w4 78467302449548054 42855877396596114 169801104738683162 31883653372123738) (.w4 200065492965196634 100702481269854898 137047984872821258 84091175608455041)))) (.seq (.seq (.seq (.w4 145314783333914474 100980434400385810 168678224211414838 218919716645571350) (.w4 81980894824565126 216670545241507030 234398289031398282 157560065809258038)) (.seq (.w4 159107868938013486 245377479752323023 145316557077157062 100980434416372078) (.w4 62981389793038134 142362384106588298 99858412844290746 60031219683103226))) (.seq (.seq (.w4 54818559571986822 237358956028691638 31883653217981126 200065492965196634) (.w4 100702481269854898 142396009430323722 27376707827076085 62981943833465890)) (.seq (.w4 92819369376025298 88600504766763810 94089769259962998 30189164264099790) (.seq (.w4 234398289006625550 169101269999098458 161923335905022666 93522850797259082) (.w4 43560754504336582 98593283010921682 169801078968092730 135605378381976242))))))) (.seq (.seq (.seq (.seq (.seq (.w4 78005053373614894 22166826667674410 188802366639506074 22730085797790594) (.w4 202457965869596682 175434353830856902 169382732080288114 161923335906331398)) (.seq (.w4 42997920548197986 43418844526347458 145738808306635482 156997626893898110) (.w4 24982181975495018 21044426072493838 225535916071131270 181769013939473126))) (.seq (.seq (.w4 83673378278806042 42855877396596394 62418366762780182 27199193641847126) (.w4 136730560913146514 54824121747838382 62419577982355046 218919716586459834)) (.seq (.w4 85781330995512502 168397586735105222 42578048913969198 41870259757974214) (.w4 12037012069388714 169664189821421306 84130616256303826 48065513922563885)))) (.seq (.seq (.seq (.w4 76914401214399706 200762398752050790 83671441182234238 24983522008433982) (.w4 84095796934542110 45990829819626850 198373447664730453 23155055728329978)) (.seq (.w4 133069861525717658 168675157591787802 97184091327763158 42997134699989322) (.w4 145738808278451394 156575414461337982 12705697638453606 232289790800495606))) (.seq (.seq (.w4 221455791695928086 42577228556339826 168679018908553738 218922018743980078) (.w4 62985620349556279 144892553653453654 156148821225411083 23579196680766214)) (.seq (.w4 162488545121338510 28921564615607454 157838057626993518 197384329593947018) (.seq (.w4 228914934517006718 169665551420555994 169382732091036022 201609499439991558) (.w4 237356112764930378 4011875421589886 33289275766800710 228066377716006926)))))) (.seq (.seq (.seq (.seq (.w4 41627916259365290 21041085622977569 70864205295325202 99014477467028198) (.w4 31878185750697206 169240620275138562 98448903361860302 41870259787862678)) (.seq (.w4 17349686915961258 169665224992822794 157562861769134794 17521939732959942) (.w4 235423489190330382 185284680995640725 235386445035799186 84514766753041090))) (.seq (.seq (.w4 99858421368034838 170646758079402490 167693826407336066 185428728793238318) (.w4 185285724666268390 228914934413460410 24988018809048510 100703189835386314)) (.seq (.w4 33707691613815966 41872136532853682 157419680497736018 159106778022351550) (.seq (.w4 60027092232115810 169100900695869990 41628229790536298 218076648797835245) (.w4 98311906791852274 54959991754819930 97883552497469462 59009314971521690))))) (.seq (.seq (.seq (.w4 27235699919750394 198233105348629154 215265631468585678 97184177160914670) (.w4 84233725549283658 50600352053104659 98166573572359462 206399014999361090)) (.seq (.w4 62981389865391382 198938042770852874 42017259208511506 169242007422177302) (.w4 83674589460892398 75507554479703722 93522249352546694 43418844511799590))) (.seq (.seq (.w4 169103335792644850 229473744004649578 42996593369747882 145738808278451394) (.w4 43458805029605758 99149764585001957 98306009848682954 38638103687135234)) (.seq (.w4 163893965739727450 89579426401554862 163928793640145322 72838305435424929) (.seq (.w4 197670197380090202 159104587584311338 143201762553270835 23574244433137118) (.w4 250445317773005362 163930060556277734 0 0))))))))
def a21 : List (Nat × Nat) := [(1318,5753920314692796029136537348642955428840620064),(1539,479175396618671063648372537186269750640672),(597,89469402909964928559947811),(1421,4888570807739663806753049907044384),(1672,1477457411923633597927234307557464242672604299997726654496),(295,50062452625554293197343149483042347964599720230944),(308,343044673007974097212445144679942480740384),(1218,10345093603374124546783266064425129),(1164,302400403641342690629368344039141979377553200131204881699301649727633158027681290981771413567602820399136)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 97184177161048625 93522678852421962 41590498418299634 42855877356094646) (.w4 27092686017172019 124942709707835134 109285591064713957 157842854957881498)) (.seq (.w4 234961238984819594 237356778587361650 143172605046886782 23574235877148174) (.w4 124911090293476070 97320727160231010 28077143963013682 169242007422175730))) (.seq (.seq (.w4 83671402689925626 76636770111915690 100843472183040602 159110733568608602) (.w4 42855877356094646 157560065809257178 43454024713443406 128845769775710309)) (.seq (.w4 98307594487273302 177405649340143126 100980430130844934 99858412844287186) (.w4 76634416495135050 84234464282221146 42437208413373598 169801087558288562)))) (.seq (.seq (.seq (.w4 218921971488330418 181343433135855158 99014988574300638 199357523626364474) (.w4 84232711963612686 169666285888406686 99856278245151430 218919716682535338)) (.seq (.w4 85782288773219510 169801087558290018 200063148048716466 62839655890852443) (.w4 186409365437614802 136449141790410082 98448903361860310 169801070377898410))) (.seq (.seq (.w4 156575264146920114 185706364080984422 175008988787710942 42855877408393990) (.w4 145738851109373110 136449781847757182 218919716566145626 161924169115178594)) (.seq (.w4 352537384779778 190350470431441718 159108667836928690 41870684962196435) (.seq (.w4 29207845855858523 23010585789137806 25685311204825542 106473981005338962) (.w4 99294462134261678 161923335906331374 43001983592109666 145738808278451394)))))) (.seq (.seq (.seq (.seq (.w4 156998773627752830 247455854166348138 188802276331033866 32161593579602802) (.w4 98875174440075274 130114782260534139 100980430164400030 29062306389629818)) (.seq (.w4 98870806647739738 169664731073808458 161782598417978066 82830692796666362) (.w4 42855877396596834 157560065809257178 237358556703164546 89198488668277082))) (.seq (.seq (.w4 97462628400172653 156715971592655574 106047361949798759 202597663964597994) (.w4 171494700668224190 250446559042932482 492970049738726 42010859764515614)) (.seq (.w4 89162260618612554 98448881856219482 83674589518696874 60025829460744270) (.w4 93521849945884386 168397586735105222 76636770204061742 21991524487992886)))) (.seq (.seq (.seq (.w4 24981619329926266 31598785310165962 22730085804350430 100134733702300258) (.w4 250443243170761526 232293768140491278 44685520554755718 83955205443225798)) (.seq (.w4 186412612471429294 99295471480541898 201611393579553194 82826801682254154) (.w4 42855877396596834 157560065809257178 158967784319682690 42294688520933738))) (.seq (.seq (.w4 21042417150235047 48064873910965394 12174769968846070 232147318306963462) (.w4 98447150880588574 135886831894335914 106052137964441963 99014988659890654)) (.seq (.w4 198657048722345482 23437578764618074 167692864334663074 42294688447926934) (.seq (.w4 93526166379502170 42855877401840006 157560065809257178 201611307622533894) (.w4 94897434679249226 228910892828658430 198517410761870178 187957889974730926))))))) (.seq (.seq (.seq (.seq (.seq (.w4 169659804594411134 83671402593850058 157560778752858190 28083281624632598) (.w4 33289275844138058 164176067718348814 159108736522588662 42894931600937666)) (.seq (.w4 42998925584570345 233416150303310842 21751215644935998 24558895756676362) (.w4 234962458943752938 211645271835438 73817785482280962 172338318013435190))) (.seq (.seq (.w4 13582346765013802 493597117319946 42017259204315634 157420028353514802) (.w4 160798733134795458 157560778752856546 163753004919231758 174975510729527862)) (.seq (.w4 102391833564222206 116045045109033726 169241625236278562 157560778752857698) (.w4 43001811785810034 98448920540683054 76638243309030150 99436110102725814)))) (.seq (.seq (.seq (.w4 89579426401554862 164034540023256334 164175084244767146 118858016714724058) (.w4 18789148505573207 28922020083073034 175014250318990098 97461082346160318)) (.seq (.w4 23574360564372702 28080133348987590 159244882553667910 233134383207744434) (.w4 159108886851162486 173987092590956922 99009847503424246 116467257543432022))) (.seq (.seq (.w4 169666156837012422 169241981707030898 34833557016349386 244814173305243746) (.w4 99293302457307826 42434691552708938 161921514902063370 66076665357865714)) (.seq (.w4 89579426401554862 163753004919231758 157420036981854774 157560778775138354) (.seq (.w4 46097942065874775 213288958596680946 81418078045407454 99438506773513414) (.w4 492703646814638 157420058465339890 98448903361598146 83673378335296278)))))) (.seq (.seq (.seq (.seq (.w4 157560778752858190 163753004919231758 76636770215465526 42013783678750002) (.w4 213328030051271846 37510103355425821 28641446827464198 29766895979007070)) (.seq (.w4 118011349818741454 100278486343648087 232288360585171942 70379508270126) (.w4 30048413718741906 169664576462586594 99295471480541898 100843218779967538))) (.seq (.seq (.w4 493597117317234 161782753120422386 157420036986442286 117270305758842138) (.w4 26811880972032054 98305928053853022 28080094694804206 93521953001112050)) (.seq (.w4 250445966237177994 168399875952806278 116039964167441090 84234395476629090) (.w4 42439033638688686 159247502623312138 189646499305948082 159108736522588662)))) (.seq (.seq (.seq (.w4 169804789926662850 26006192444216050 116744733791295489 98446665710633734) (.w4 64669732895265238 118011392811011358 116039964200212478 85786008253961826)) (.seq (.w4 83673575983613126 42434992067909710 159247502623312138 189646499305948082) (.w4 159108736522588662 170649146137318082 86523552997379378 111397284750366213))) (.seq (.seq (.w4 215260627719619242 97182244442015470 84233725594241354 244814173162510254) (.w4 166283827169923762 493597117319946 163753004942952946 157420036981854774)) (.seq (.w4 118858016714723898 86524523665231134 71288762726814533 245377239067331302) (.seq (.w4 189931539155846722 102392232996177142 86486156759995490 99856252475347670) (.w4 145881087579854434 84233725537096390 86520202773731246 0))))))))
def a22 : List (Nat × Nat) := [(1206,596749062361211201005285810208),(304,24848215354848507645863786402816383278999717511200),(844,5111763969486400104987302962929696),(86,1819900902228172683579810799261367484330403930093129510219732423540747),(1515,5152356033952668645829250524913696),(614,68141267462156157303793551941098090701902972436930452207924227328142567737067011846914080)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 85781803446503833 244814173173384834 81417932022944434 33289275844137590) (.w4 161783530416308238 168960210383868462 161923662383747450 52251432993755890)) (.seq (.w4 35821240682218770 238341962551596614 6685939249381994 98305893700928186) (.w4 28647249365506506 70375203078782 38634693293573006 164034449828151966))) (.seq (.seq (.w4 33289275764181810 157420036917100558 160973310679781426 97886378475455237) (.w4 54964644315858194 98451905495631894 198337895133680090 23154729294955770)) (.seq (.w4 250445996327633562 97184177127364582 84233725549283658 117023863690398991) (.w4 245377475358296806 44690451296623566 24705843835766526 160936906550480110)))) (.seq (.seq (.seq (.w4 221030740227328410 90004477848520750 61997481452308098 42997787407615658) (.w4 159247502696452726 28077143963009970 169662050993768946 98451037960081786)) (.seq (.w4 201611393577061142 169100544196413770 161782753120424318 170649386661646894) (.w4 118859318017460354 180495899778385375 9219286914503634 33426091935072274))) (.seq (.seq (.w4 159251612857598894 244819374404605618 42433664927598706 85641370936739006) (.w4 168960158848324870 83673378335296278 157560778752858190 163753004919231758)) (.seq (.w4 213290234211799606 42013745993157938 204462538906994142 23152126622368073) (.seq (.w4 359014178554214 3729661553082374 102812225100251238 169662016535856890) (.w4 97184409155080570 24704237579735090 183311517138586803 189506049653932934)))))) (.seq (.seq (.seq (.seq (.w4 32158634396552042 159251612783017994 79729232637790986 42716076171266142) (.w4 85078425278679430 118155360022760626 84232999634928810 168396031988406190)) (.seq (.w4 168960158837838550 99856278245282506 83674589518696874 157560778752858190) (.w4 163753004919231758 117273140503843382 25441301078546486 20621621967001653))) (.seq (.seq (.w4 2325610997809926 95355105119898258 145877411167539926 168677476975710918) (.w4 27093355953947399 98446704196914014 116043206777047830 32159479261006530)) (.seq (.w4 37653830107990786 100134828226054802 190912350817028830 54538678139684086) (.w4 98165126233527702 190777308469854982 98590151872153326 169523473874752214)))) (.seq (.seq (.seq (.w4 83671402595158790 4011875414118870 61996695495442930 42434326356494458) (.w4 111398929835952394 244814173154514878 99435977040006422 89579426401554862)) (.seq (.w4 163753004919231758 157420036981854774 201613133001331378 56366791114592986) (.w4 171212375294675318 187115801554126070 210197041735732062 98587441759721834))) (.seq (.seq (.w4 169523469568512726 145881087579851542 4014645664748230 75507103520065666) (.w4 244814173161195910 166283827169923762 201611599697089266 33289275844137466)) (.seq (.w4 164176067718348814 169804785637593590 58657152350359978 202031638967815005) (.seq (.w4 118292429588207130 244814173186492034 169664189887483158 201611393521881802) (.w4 169100544196413770 99431158040301950 89579426401554862 163753004919231758))))))) (.seq (.seq (.seq (.seq (.seq (.w4 168960210389242422 194432324509733242 90710845389341162 75089164700814178) (.w4 75649022153918982 213570459322222254 79306942683350462 23154720704894910)) (.seq (.w4 233132957369565850 157138583488892214 99858412843503990 218919716585281122) (.w4 100702481291612210 172194105860361522 159247502638650146 189646499305948082))) (.seq (.seq (.w4 164034540023255610 169804583778980266 62985560199828255 169242007487449810) (.w4 42894557949661234 2327505122823305 102532717026019986 169100544150147798)) (.seq (.w4 174906661280092542 28647300894366153 31878018217607174 76918464169575294) (.w4 168819416940745578 35539246066897610 157136478830265286 13583721074854678)))) (.seq (.seq (.seq (.w4 172337862864474162 73677975747234610 168394692109732242 42715393430588514) (.w4 4012326462753154 33289275844138058 164176067718348814 168960360707461622)) (.seq (.w4 74983044527231354 92958083961127809 187962086240092162 6122795925308094) (.w4 51301655825550434 85641370896630966 100841281632148242 182752887977480990))) (.seq (.seq (.w4 99295467185443514 157560778752858190 159247502472187186 189646499305948082) (.w4 164034540023255610 157420036981854938 23438526826645122 101267737508249774)) (.seq (.w4 97462632852821834 169241981707031254 4015826791501874 42996872702264962) (.seq (.w4 99435977043286830 89579426401554862 163753004919231758 157420036981854774) (.w4 218920790394737330 71625060162323 214696144475065090 100137628613805086)))))) (.seq (.seq (.seq (.seq (.w4 190912350724884326 194430504551256594 23152122244828246 24986640203317914) (.w4 168819421349616098 97184409155211970 164176067784937942 181345259682730486)) (.seq (.w4 157560778752857610 169239563494424690 72694371407598294 117729814556776502) (.w4 23438248751202402 160655259712687422 169100544150147798 58617286332715390))) (.seq (.seq (.w4 213852943633417898 250444334176470454 168399875952806278 243830707271571430) (.w4 81417932150081866 99436290574455414 89579426401554862 163753004919231758)) (.seq (.w4 168960210389242422 187927375445299578 233132411822998170 157281786227264318) (.w4 157560778752856766 42996872702264962 99435977043286830 89579426401554862)))) (.seq (.seq (.seq (.w4 163753004919231758 157420036981854774 218920790394737330 23433498436737999) (.w4 24987791268678743 194432231228244674 250445270410265070 99856256813173442)) (.seq (.w4 17522674224138954 47219259218134658 244814173154514878 44127883531719346) (.w4 170649279210521782 159247502619251486 189646499305948082 164034540023255610))) (.seq (.seq (.w4 157420036981854938 23438526893366034 110978624204767406 157281584346631410) (.w4 157560778752856766 42996872702264962 99435977043286830 89579426401554862)) (.seq (.w4 163753004919231758 157420036981854774 218920790394737330 218924174766676755) (.seq (.w4 75507232357156522 244814173180987782 166283827169923762 99435977043284722) (.w4 164176067665924526 75862518 0 0))))))))
def a23 : List (Nat × Nat) := [(1143,209822622382733916696378621629412870362046219998403267933059170336),(844,623994625144358146648698265632),(416,4888568318862378075848647813578784),(304,673512226752734441572900872224),(1242,4795030487273122068825558910500098443420368925),(1223,4888570807739663725688256614375456),(789,6641530508895775596603),(1732,42207877434489941342771722811714420768),(578,14522130391106626397574982415447368609098741867510325451512948775232733200)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 168960360707459337 169244270973882746 157560778775138354 89579426374292182) (.w4 31883652216754602 81422660705256282 164176067862004414 169804785637593590)) (.seq (.w4 493597079702318 243864671949752818 101261376660243201 189365265015835474) (.w4 84234258151708270 51442169975610130 172194655840437446 33289275844134530))) (.seq (.seq (.w4 89580268184600690 168960158849503922 159106777956684490 145881087579853306) (.w4 164176067781661382 169804785637593590 57637294009584946 82690745596971474)) (.seq (.w4 85641379486565574 83673378280117510 93526736518744194 244815513204360390) (.w4 15976739397766406 242983658193357958 3870283077583782 102390004045250662)))) (.seq (.seq (.seq (.w4 168395379140658938 169241986002129622 157560778752856490 62879620550822234) (.w4 102393186462534789 31742718250124138 33143689275048046 111398582006776658)) (.seq (.w4 76076083750832906 42715122688525746 199075790845839750 118010142883120890) (.w4 168679018832006434 169241986002129622 159106777957470926 145881087689691642))) (.seq (.seq (.w4 164176067781661382 169804785637593590 42152155609238834 99156420792649346) (.w4 32164213392870254 33144681382871042 159251612773974866 213857126966430830)) (.seq (.w4 51301303509914610 85641370896630966 169241986002130182 159106777957470926) (.seq (.w4 169100544196413770 161782753120424318 100982775147598382 168677511260081430) (.w4 189399263847060186 244819387236943285 236515600598633582 70375207541618)))))) (.seq (.seq (.seq (.seq (.w4 16818205023731818 169242007487190870 161782753120424442 168677511341478446) (.w4 145877965073089214 31707981682774726 22730085960192406 159251612783017994)) (.seq (.w4 213994385542941438 75370407739201458 42715122696259854 157419676136180094) (.w4 99295467185443522 163753004919231758 24704576835490358 169100544101122426))) (.seq (.seq (.w4 224831279457833342 159107357795357958 169801568593578774 43846222795610190) (.w4 47218773859042606 244818343559890102 202030131425249618 102951394771406066)) (.seq (.w4 119277360167196918 98591758268042550 161923335906332718 169804231638190410) (.w4 100982775141569222 117869435390723238 170790278719900983 51300715097429950)))) (.seq (.seq (.seq (.w4 85499327767053494 114215212831279506 98589739645469162 83672884423496406) (.w4 157560778752856622 168677425367942894 24560682544696495 65271925964606186)) (.seq (.w4 112947420038765001 31741056097786814 70594259648714 6122795916270102) (.w4 93104374842068066 172476688992896866 42433918330671914 85499327868635182))) (.seq (.seq (.w4 191901404608006546 35398963758957814 168395950370785630 145738838342699762) (.w4 161923335906331398 145881087579851466 164176067781661382 100702678855127542)) (.seq (.w4 117868924344405298 42156059751025974 91658836017743490 79307153267557590) (.seq (.w4 23154720704894910 99152396402393754 99016311363013130 170790287294400114) (.w4 42434609831155782 169241968854370686 59885165039784654 191333919013406334))))))) (.seq (.seq (.seq (.seq (.seq (.w4 99858056339720330 182718284417010418 102533099435395406 3589778958910658) (.w4 13303096629985282 118715617013859006 159108895441883834 145881087579854434)) (.seq (.w4 164176067781661382 169804785637593590 42152155609238834 118750887304431234) (.w4 110978654274131129 51306285800295178 85779501339837638 26253617028336002))) (.seq (.seq (.w4 169664576368476918 100980906834858698 100700226309264050 118997169287793970) (.w4 163753004919231758 169804231544082998 218920128958370502 99858103503226022)) (.seq (.w4 204848248316396279 97038508979585938 234122105518490542 88459294708142510) (.w4 244819387301563146 51301114537510374 85780802743764166 101970475818748306)))) (.seq (.seq (.seq (.w4 168960158837834486 99856278245282506 145876960189157802 164176067781661382) (.w4 169804785637593590 118713830295276822 118854597864000822 110655665346254926)) (.seq (.w4 85779986830530462 21604516792436150 23154351235078958 236509733797036698) (.w4 22448503637351282 70375186956790 2463015571357806 169664181336474078))) (.seq (.seq (.w4 83673378280116938 163753004919231758 13300446487712310 2502898791682098) (.w4 27376561870017537 70744579441094 101685809623407126 199074871705144126)) (.seq (.w4 85781747767121822 166282654680810934 98450320700021550 160795133954820886) (.seq (.w4 157560778752856546 163753004919231758 84233725549285942 86067533777044158) (.w4 213853033811740090 158401010633380410 51583379739055806 33143689266267026)))))) (.seq (.seq (.seq (.seq (.w4 99433314151504382 157419676152042226 99295467185443522 163753004919231758) (.w4 13300446455599670 2467714419593266 84236525762708214 41872999931383094)) (.seq (.w4 169803406855179062 2502946066602062 218361774515489861 31739329576108906) (.w4 33143689266267026 99434057180846590 244819387395676098 51301303509256306))) (.seq (.seq (.w4 85780802714666182 44690318058129790 118714641990484038 58620245648805174) (.w4 164174732076715314 83673618857792054 157138544823834702 169241990307844474)) (.seq (.w4 159106777957470926 217199810950533622 135745364317669110 193866840629154490) (.w4 105624500918751962 233275120752066574 168960158818436266 96481700956408582)))) (.seq (.seq (.seq (.w4 157560778820884918 105623607473641959 99293031939506190 218924230693163434) (.w4 181028777495564998 71242986361234 126030530560852034 105631012160865978)) (.seq (.w4 100980425827618602 168396461492474586 99856278244888954 96480476892828074) (.w4 76636370782853558 218922310842781458 251538259232098626 72978960265872550))) (.seq (.seq (.w4 126030908376026870 212727567846936162 85504816706682882 157838388195033994) (.w4 230885212066611562 168395138728787982 145738842637275510 165723291099271550)) (.seq (.w4 83389300619022962 84238505776579030 96480730325520170 168680032460935594) (.seq (.w4 53130000813627470 93943577068377842 45389470138436190 134759991324379378) (.w4 170506467200533206 151330852359964878 151086326012514514 4607566745822))))))))
def a24 : List (Nat × Nat) := [(409,42540468506036744405789513643025776778),(463,8884304535164564744042051040436283),(1359,652198949669817451916589792031496510443289815063905137727016705317724726722117664),(366,42041723939981585698821570707540041804),(1555,72845344526488099539656736),(1543,2687544723821633967650046866490000455753908256),(1657,5111763969180183752525764377288736),(1206,4888568299215304221139379985686560),(1372,2576148299311863853593314317320224),(1204,4888568308585364802900940263104544),(667,104913621909682980834657896376068213442068426758383438137309741103),(1072,155172561665)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 152493670832214209 152775141514351278 153197345389744310 153478807481946286) (.w4 154041748845826210 154323210938028186 154745414813552782 155167614393979014)) (.seq (.w4 172759791848853626 159389949491745062 238486105869455510 14004507657968050) (.w4 147704537352962514 147563262983471126 147282058597957906 147427009448579326))) (.seq (.seq (.w4 240735960145265514 158543007709597182 191480399005028426 208930026360607482) (.w4 168393936043313762 146019608923541574 99857695562863274 153619768316465378)) (.seq (.w4 231025520051819002 168960412237894098 152352911881998646 169241457731769070) (.w4 12882017908099886 84234253712822766 169103159669623738 233274931732484478)))) (.seq (.seq (.seq (.w4 157138553393449090 193166371158952358 136027638045807322 218921168351593646) (.w4 81278761185678946 80156375583885418 77199526806620630 134758797381010630)) (.seq (.w4 161778118703776198 105628688518287826 157560778832676098 84238505776579030) (.w4 96480730325520170 136027930140152234 218921168351593646 97742513165538914))) (.seq (.seq (.w4 134758191848262363 43563748118432474 42434717159720246 45389470098330174) (.w4 206257878145633018 168392780626854702 161782190461094642 170508537501913554)) (.seq (.w4 42155028935804146 193166371111899858 169103159669623738 159106674801185150) (.seq (.w4 131244826877301466 218922310781438082 208892485202155106 42715122718676682) (.w4 63126748644051326 83390009217322594 231584913724086758 84231891586060998)))))) (.seq (.seq (.seq (.seq (.w4 96480730325520170 136027930140152234 218921168351593646 74527051070543458) (.w4 43278089853015766 45394516608485986 134759991324379378 161780742922502870)) (.seq (.w4 231724465709810379 27376480194206114 27515100273644594 157274278535430558) (.w4 161782598416667326 100702743276623458 24139350450569686 169102773296234542))) (.seq (.seq (.w4 93522249383088510 80574439224543223 71705752656612862 93946008110041698) (.w4 25124624651717030 231584913724082522 233272891754353350 161642153020819586)) (.seq (.w4 96480730325520170 169519591193383338 71747087433666194 76493752116905349) (.w4 42715148464887466 80156805081008742 164314034938775750 86907587385297042)))) (.seq (.seq (.seq (.w4 161782881883852534 170508537501913554 42155028871711342 193166371111899858) (.w4 169103159669623738 159106674801185150 76635567683736282 201613133047729938)) (.seq (.w4 56930364953101003 91129274072897218 42716076170741746 82263675511572862) (.w4 25125595247613382 136025649500062382 94085581661340846 45109588570738474))) (.seq (.seq (.w4 100700217844498902 145738808242543078 161782598417976046 96480468302107114) (.w4 170508275515857334 218922310842781458 19634140228128403 41870345555089458)) (.seq (.w4 231586567345869514 175676513805341382 59750595071510730 95068214241594774) (.seq (.w4 161782190449431218 231588465713811922 76636765909095110 83671402659254034) (.w4 98311467701602030 232850176758317614 171214685812621414 2323111430395930))))))) (.seq (.seq (.seq (.seq (.seq (.w4 62423842904935934 169242007454160102 161360596461488918 166145533628584402) (.w4 76636370782853558 218922310842781458 75792447256497810 60307308733470410)) (.seq (.w4 210194662405899938 89582432848117874 157138583370799466 161501187920958154) (.w4 157560778832677558 218922310842781458 174061145442289994 95068214379875733))) (.seq (.seq (.w4 158541190928602170 232292084325090090 28641081785649650 4011020566331406) (.w4 210191952110616694 168960158849505870 169103159717466826 168678022448615806)) (.seq (.w4 223842985996491343 100983307684741942 202034739974314442 175713367769811706) (.w4 42433656302278346 187112314037798578 84238617456477950 83672493585927978)))) (.seq (.seq (.seq (.w4 135746510942965394 157560065809519282 201611389282093846 218922091761832402) (.w4 216668436405718803 235242713961530250 42998155843699878 215545740670998602)) (.seq (.w4 98872206718473078 232290224587998146 28647249528560434 3588919769759750) (.w4 168955876829103802 166145503564337198 131519580174224054 157560778832679610))) (.seq (.seq (.w4 493665721024619 137149964533432746 84372835179107010 231587550954721090) (.w4 159106674932519622 8626737250111178 23011517797040398 100562594069682634)) (.seq (.w4 171914696845754550 170787847706708714 93099723357624390 73677370144655414) (.seq (.w4 94085607353551230 76914950994463042 137432732215348162 131519893697272350) (.w4 145738825446787826 161361683088214806 231586481443115502 133212175371014854)))))) (.seq (.seq (.seq (.seq (.w4 43949295616727118 205126240098388326 44826185013597942 122654544371058894) (.w4 23574244467085114 17246078373268198 169662274344130058 161219717248651634)) (.seq (.w4 157560778832679406 131521087763974858 157281258007498442 218920107494150846) (.w4 4015160937353594 159105008421896206 232432843413687235 28640983188576714))) (.seq (.seq (.w4 99009783012851714 75792349492089386 42433682100393674 44689862767478450) (.w4 33289275850164362 41870165225832462 157419680497732338 145738838342701762)) (.seq (.w4 161501187920956166 218924230595252838 83672579469939398 31318275622801050) (.w4 95071255110680750 247066475510697374 168675703087109166 231588465713810198)))) (.seq (.seq (.seq (.w4 135746115892090958 84374029164939978 100982169580242595 76225002013578) (.w4 43558851873671274 59885641806316734 187113396355926762 61433792786924790)) (.seq (.w4 42434236273465030 98590804707051170 133212046453180142 159106778011341498) (.w4 231588465713811946 161254785656494158 133244138400585741 190072259456077289))) (.seq (.seq (.w4 40891363662561834 41166374837754318 8937369549865774 23574235945697282) (.w4 159247442513953154 4012034346784266 130677955541535074 233132412036385266)) (.seq (.w4 157419680509396134 159108895441228478 166145503568270946 169102773296237238) (.seq (.w4 84552966140924286 132369150469409757 161221473880836450 235249341189622115) (.w4 96480403820577958 132403952777370038 0 0))))))))
def a25 : List (Nat × Nat) := [(694,133206923883383042015569183047662229137937674585522208),(219,3306347236623165621858966542999566),(964,72845344233740929084112928),(1671,234135372248473625651490420387139545202699),(1145,596749366178865405425183211552),(946,85737781901190325272069870605996146720),(600,42207877434492964247616569743356837920),(940,22016176818484895343280926089480183152938668261380)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 161218935553724081 233837881858756275 84516901298837534 76638243379284742) (.seq (.w4 14991794952573414 231586481310467770 492703762551494 24845901673105906) (.w4 198510946768195050 130677955664092002 169242007487450802 4015826791504310))) (.seq (.w4 89579426401554862 132403596248550070 96054862889555625 80152411448870078) (.seq (.w4 199080223348296066 97461898272637834 234962063765471234 246645624494162102) (.w4 168393115690666922 168819417054515898 201611389226912494 169103159782347218)))) (.seq (.seq (.w4 76636765888778622 4011875414247770 89579426401554862 168960210434984630) (.seq (.w4 188771568390181242 30189164098558106 1341767110689722 24840237746029102) (.w4 104780097544850922 100700217912528514 159245535386078898 33285444673143794))) (.seq (.seq (.w4 168676613541003378 168960158837969266 166006020203940630 169102773296237238) (.w4 100840749142708606 33324520331872602 126734110434597397 23293903535931494)) (.seq (.w4 168677133354602198 157560778832677558 85504468939606999 95210206007461638) (.w4 98868289749193602 28647249544547050 236229723191181314 168960158848319974))))) (.seq (.seq (.seq (.w4 161780790235435054 165723291103203834 169103159717466738 84233725549154686) (.seq (.w4 20343689212822166 104498420488143138 98451948533910226 84233725480209174) (.w4 50455906785790274 91133753630070466 85640065233389662 22729651998359954))) (.seq (.w4 79024110449529270 29208687522547942 232294369423590198 157419680497734322) (.seq (.w4 160516042691515070 83389300619022962 27514623508545906 104076130919317506) (.w4 23296862696184246 231308342441511606 20337213468770450 97463899699872522)))) (.seq (.seq (.w4 21890754868609678 31737598704028030 14569347287946114 234961238982329226) (.seq (.w4 246645624494162102 23292451623209898 169241981717648050 98448903339709134) (.w4 160517258160573206 157560778832677558 106611192291332846 84515432326300842))) (.seq (.seq (.w4 218921305782814850 79307864995500458 42436065808553674 85500925427516606) (.w4 2328243973458306 246647982524795602 17103592809890798 33285698143062338)) (.seq (.w4 169241625236279994 231586481436953366 135746115892090958 84515432389216386) (.w4 14992619538584038 157560778832677558 220047006996598402 21749940090111746)))))) (.seq (.seq (.seq (.seq (.w4 121949237712324078 28647305383057866 70375203078782 125468443708687626) (.seq (.w4 24840916195415234 95351987060280046 231583934376117022 94085555880399558) (.w4 493665721060310 168958432193087986 130675468848009914 99295217950726174))) (.seq (.w4 159109883330236178 96054853087365474 96194268758480554 42716853612517530) (.seq (.w4 217936817699881842 199074098578786690 27099137047068674 34976519387810418) (.w4 496569119474326 168395138589988894 168960154542871226 98448903361729226)))) (.seq (.seq (.w4 160517258158082838 169102773296237238 84234464251154814 100874610688592226) (.seq (.w4 161925852706576417 161501166448218734 84233725545091686 205690113616417383) (.w4 93521381754603646 80573597410986598 24840916283363002 84233725541026538))) (.seq (.seq (.w4 86344627819745894 91134372226337302 76210653533636702 74522911790798806) (.w4 119804173205440754 21183979270772578 97464655639020098 43564328075331422)) (.seq (.w4 164312312659642750 145738808162587522 161780790235435390 76636765917090258) (.w4 165722470687508826 20337200792375871 212727688034321162 96478595638564378))))) (.seq (.seq (.seq (.w4 20796508751071362 75371155073336709 20761393059792270 634012351529590) (.seq (.w4 74522946141618186 232294270451254078 161782894824198834 83392165358146002) (.w4 96482718715544334 231588594529534134 205798463776953030 21181281912560046))) (.seq (.w4 129267402407215682 199079669143112402 42437178214515310 98869024183616390) (.seq (.w4 164314846624158322 234961238982329226 168819756232278386 99294745631068874) (.w4 161782598417976046 231586481438266978 76636765909095110 133632790055553370)))) (.seq (.seq (.w4 165722462111466666 84513877611054254 130681438885974502 218919742295577190) (.seq (.w4 205973034802188774 198515963345437338 24983637930213490 105064621757635042) (.w4 157419680497734358 159108895441228478 169102773296237238 97184155720814974))) (.seq (.seq (.w4 216669586440161634 71350172587162 232288107172921354 175008361866136314) (.w4 99295106386301618 96480446825958126 24840929169541815 98167415516070595)) (.seq (.w4 168393279061825994 2322209544377011 188802602774501530 96478621440741766) (.w4 157136139495866482 4800847876470 0 0)))))))
def a26 : List (Nat × Nat) := [(103,57903085252639289481203521466997925912432499782878578738490537395928053317648),(1177,77077913263433972444323985),(698,347129391369299321858965497055709441253422),(322,105325098507169208546164460856501990215866486845055896865316241468),(600,596749062729925392903059128352),(690,42207877434493568710526377057944191008),(176,9371680163049494798395),(1196,46953438771212143300754998916124256037076415561739),(1117,525599051621203155781399538040161175156193896766663068156766331926724271009027337508549296139)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 32 then (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x27fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f690a01c6e38d46d00d371a3a2bc053e8a6a14ca296c51b099a12de257047708d51110220442787dc0e3414e028c84e9097a102c1fb83f607800ec41c302c4054c0a7414a021803340240045005a0084006400b0014 else 0x287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a009400) else (if page < 3 then 0x28fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440 else 0x297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a409480)) else (if page < 6 then (if page < 5 then 0x29fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0 else 0x2a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a809500) else (if page < 7 then 0x2b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315442a865508aa09540 else 0x2b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac11581))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x2c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c1 else 0x2c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb011601) else (if page < 11 then 0x2d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb211641 else 0x2d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb411681)) else (if page < 14 then (if page < 13 then 0x2e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c1 else 0x2e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb811701) else (if page < 15 then 0x2f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba11741 else 0x2f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc11781)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x30026000bff97fe2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c1 else 0x30846104c20183f307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c019802) else (if page < 19 then 0x31046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b30946124c241847308c6114c221843 else 0x31846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c421883)) else (if page < 22 then (if page < 21 then 0x32046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c3 else 0x32846504ca0193f327c64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c821903) else (if page < 23 then 0x33046604cc0197f32fc65f4cbe197b32f465e4cbc197732ec65d4cba197332e465c4cb8196f32dc65b4cb6196b32d465a4cb4196732cc6594cb2196332c46584cb0195f32bc6574cae195b32b46564cac195732ac6554caa195332a46544ca8194f329c6534ca6194b32946524ca41947328c6514ca21943 else 0x33846704ce019bf337c66f4cde19bb337466e4cdc19b7336c66d4cda19b3336466c4cd819af335c66b4cd619ab335466a4cd419a7334c6694cd219a333446684cd0199f333c6674cce199b33346664ccc1997332c6654cca199333246644cc8198f331c6634cc6198b33146624cc41987330c6614cc21983))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x34046804d0019ff33fc67f4cfe19fb33f467e4cfc19f733ec67d4cfa19f333e467c4cf819ef33dc67b4cf619eb33d467a4cf419e733cc6794cf219e333c46784cf019df33bc6774cee19db33b46764cec19d733ac6754cea19d333a46744ce819cf339c6734ce619cb33946724ce419c7338c6714ce219c3 else 0x34846904d201a3f347c68f4d1e1a3b347468e4d1c1a37346c68d4d1a1a33346468c4d181a2f345c68b4d161a2b345468a4d141a27344c6894d121a2334446884d101a1f343c6874d0e1a1b34346864d0c1a17342c6854d0a1a1334246844d081a0f341c6834d061a0b34146824d041a07340c6814d021a03) else (if page < 27 then 0x35066a08d409a7f34fc69f4d3e1a7b34f469e4d3c1a7734ec69d4d3a1a7334e469c4d381a6f34dc69b4d361a6b34d469a4d341a6734cc6994d321a6334c46984d301a5f34bc6974d2e1a5b34b46964d2c1a5734ac6954d2a1a5334a46944d281a4f349c6934d261a4b34946924d241a47348c6914d221a43 else 0x35866b08d609ac0357e6af8d5e9abc35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98352e6a58d4a9a9435266a48d489a90351e6a38d469a8c35166a28d449a88350e6a18d429a84)) else (if page < 30 then (if page < 29 then 0x36066c08d809b0035fe6bf8d7e9afc35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb8d769aec35d66ba8d749ae835ce6b98d729ae435c66b88d709ae035be6b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad435a66b48d689ad0359e6b38d669acc35966b28d649ac8358e6b18d629ac4 else 0x36866d08da09b40367e6cf8d9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c36366c68d8c9b18362e6c58d8a9b1436266c48d889b10361e6c38d869b0c36166c28d849b08360e6c18d829b04) else (if page < 31 then 0x37066e08dc09b8036fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b6036be6d78dae9b5c36b66d68dac9b5836ae6d58daa9b5436a66d48da89b50369e6d38da69b4c36966d28da49b48368e6d18da29b44 else 0x37866f08de09bc0377e6ef8dde9bbc37766ee8ddc9bb8376e6ed8dda9bb437666ec8dd89bb0375e6eb8dd69bac37566ea8dd49ba8374e6e98dd29ba437466e88dd09ba0373e6e78dce9b9c37366e68dcc9b98372e6e58dca9b9437266e48dc89b90371e6e38dc69b8c37166e28dc49b88370e6e18dc29b84))))) else (if page < 48 then (if page < 40 then (if page < 36 then (if page < 34 then (if page < 33 then 0x38067008e009c0037fe6ff8dfe9bfc37f66fe8dfc9bf837ee6fd8dfa9bf437e66fc8df89bf037de6fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df09be037be6f78dee9bdc37b66f68dec9bd837ae6f58dea9bd437a66f48de89bd0379e6f38de69bcc37966f28de49bc8378e6f18de29bc4 else 0x38867108e209c40387e70f8e1e9c3c387670e8e1c9c38386e70d8e1a9c34386670c8e189c30385e70b8e169c2c385670a8e149c28384e7098e129c2438467088e109c20383e7078e0e9c1c38367068e0c9c18382e7058e0a9c1438267048e089c10381e7038e069c0c38167028e049c08380e7018e029c04) else (if page < 35 then 0x39067208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038de71b8e369c6c38d671a8e349c6838ce7198e329c6438c67188e309c6038be7178e2e9c5c38b67168e2c9c5838ae7158e2a9c5438a67148e289c50389e7138e269c4c38967128e249c48388e7118e229c44 else 0x39867308e609cc0397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4396672c8e589cb0395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98392e7258e4a9c9439267248e489c90391e7238e469c8c39167228e449c88390e7218e429c84)) else (if page < 38 then (if page < 37 then 0x3a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc4 else 0x3a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d04) else (if page < 39 then 0x3b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d503a9e7538ea69d4c3a967528ea49d483a8e7518ea29d44 else 0x3b867708ee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89db03b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d943b267648ec89d903b1e7638ec69d8c3b167628ec49d883b0e7618ec29d84))) else (if page < 44 then (if page < 42 then (if page < 41 then 0x3c067808f009e003bfe77f8efe9dfc3bf677e8efc9df83bee77d8efa9df43be677c8ef89df03bde77b8ef69dec3bd677a8ef49de83bce7798ef29de43bc67788ef09de03bbe7778eee9ddc3bb67768eec9dd83bae7758eea9dd43ba67748ee89dd03b9e7738ee69dcc3b967728ee49dc83b8e7718ee29dc4 else 0x3c867908f209e403c7e78f8f1e9e3c3c7678e8f1c9e383c6e78d8f1a9e343c6678c8f189e303c5e78b8f169e2c3c5678a8f149e283c4e7898f129e243c467888f109e203c3e7878f0e9e1c3c367868f0c9e183c2e7858f0a9e143c267848f089e103c1e7838f069e0c3c167828f049e083c0e7818f029e04) else (if page < 43 then 0x3d067a08f409e803cfe79f8f3e9e7c3cf679e8f3c9e783cee79d8f3a9e743ce679c8f389e703cde79b8f369e6c3cd679a8f349e683cce7998f329e643cc67988f309e603cbe7978f2e9e5c3cb67968f2c9e583cae7958f2a9e543ca67948f289e503c9e7938f269e4c3c967928f249e483c8e7918f229e44 else 0x3d867b08f609ec03d7e7af8f5e9ebc3d767ae8f5c9eb83d6e7ad8f5a9eb43d667ac8f589eb03d5e7ab8f569eac3d567aa8f549ea83d4e7a98f529ea43d467a88f509ea03d3e7a78f4e9e9c3d367a68f4c9e983d2e7a58f4a9e943d267a48f489e903d1e7a38f469e8c3d167a28f449e883d0e7a18f429e84)) else (if page < 46 then (if page < 45 then 0x3e067c08f809f003dfe7bf8f7e9efc3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f709ee03dbe7b78f6e9edc3db67b68f6c9ed83dae7b58f6a9ed43da67b48f689ed03d9e7b38f669ecc3d967b28f649ec83d8e7b18f629ec4 else 0x3e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c9f383e6e7cd8f9a9f343e667cc8f989f303e5e7cb8f969f2c3e567ca8f949f283e4e7c98f929f243e467c88f909f203e3e7c78f8e9f1c3e367c68f8c9f183e2e7c58f8a9f143e267c48f889f103e1e7c38f869f0c3e167c28f849f083e0e7c18f829f04) else (if page < 47 then 0x3f067e08fc09f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f683ece7d98fb29f643ec67d88fb09f603ebe7d78fae9f5c3eb67d68fac9f583eae7d58faa9f543ea67d48fa89f503e9e7d38fa69f4c3e967d28fa49f483e8e7d18fa29f44 else 0x3f867f08fe09fc03f7e7ef8fde9fbc3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa03f3e7e78fce9f9c3f367e68fcc9f983f2e7e58fca9f943f267e48fc89f903f1e7e38fc69f8c3f167e28fc49f883f0e7e18fc29f84)))) else (if page < 56 then (if page < 52 then (if page < 50 then (if page < 49 then 0x40068009000a0003ffe7ff8ffe9ffc3ff67fe8ffc9ff83fee7fd8ffa9ff43fe67fc8ff89ff03fde7fb8ff69fec3fd67fa8ff49fe83fce7f98ff29fe43fc67f88ff09fe03fbe7f78fee9fdc3fb67f68fec9fd83fae7f58fea9fd43fa67f48fe89fd03f9e7f38fe69fcc3f967f28fe49fc83f8e7f18fe29fc4 else 0x40868109020a040407e80f901ea03c407680e901ca038406e80d901aa034406680c9018a030405e80b9016a02c405680a9014a028404e8099012a02440468089010a020403e807900ea01c4036806900ca018402e805900aa01440268049008a010401e8039006a00c40168029004a008400e8019002a004) else (if page < 51 then 0x41068209040a08040fe81f903ea07c40f681e903ca07840ee81d903aa07440e681c9038a07040de81b9036a06c40d681a9034a06840ce8199032a06440c68189030a06040be817902ea05c40b6816902ca05840ae815902aa05440a68149028a050409e8139026a04c40968129024a048408e8119022a044 else 0x41868309060a0c0417e82f905ea0bc417682e905ca0b8416e82d905aa0b4416682c9058a0b0415e82b9056a0ac415682a9054a0a8414e8299052a0a441468289050a0a0413e827904ea09c4136826904ca098412e825904aa09441268249048a090411e8239046a08c41168229044a088410e8219042a084)) else (if page < 54 then (if page < 53 then 0x42068409080a10041fe83f907ea0fc41f683e907ca0f841ee83d907aa0f441e683c9078a0f041de83b9076a0ec41d683a9074a0e841ce8399072a0e441c68389070a0e041be837906ea0dc41b6836906ca0d841ae835906aa0d441a68349068a0d0419e8339066a0cc41968329064a0c8418e8319062a0c4 else 0x428685090a0a140427e84f909ea13c427684e909ca138426e84d909aa134426684c9098a130425e84b9096a12c425684a9094a128424e8499092a12442468489090a120423e847908ea11c4236846908ca118422e845908aa11442268449088a110421e8439086a10c42168429084a108420e8419082a104) else (if page < 55 then 0x430686090c0a18042fe85f90bea17c42f685e90bca17842ee85d90baa17442e685c90b8a17042de85b90b6a16c42d685a90b4a16842ce85990b2a16442c685890b0a16042be85790aea15c42b685690aca15842ae85590aaa15442a685490a8a150429e85390a6a14c429685290a4a148428e85190a2a144 else 0x438687090e0a1c0437e86f90dea1bc437686e90dca1b8436e86d90daa1b4436686c90d8a1b0435e86b90d6a1ac435686a90d4a1a8434e86990d2a1a4434686890d0a1a0433e86790cea19c433686690cca198432e86590caa194432686490c8a190431e86390c6a18c431686290c4a188430e86190c2a184))) else (if page < 60 then (if page < 58 then (if page < 57 then 0x44068809100a20043fe87f90fea1fc43f687e90fca1f843ee87d90faa1f443e687c90f8a1f043de87b90f6a1ec43d687a90f4a1e843ce87990f2a1e443c687890f0a1e043be87790eea1dc43b687690eca1d843ae87590eaa1d443a687490e8a1d0439e87390e6a1cc439687290e4a1c8438e87190e2a1c4 else 0x4488890d1212241448088fd11f223d447888ed11d2239447088dd11b2235446888cd1192231446088bd117222d445888ad11522294450889d11322254448888d11122214440887d10f221d4438886d10d22194430885d10b221444268849108a210441e8839106a20c44168829104a208440e8819102a204) else (if page < 59 then 0x45088a0d1412281450089fd13f227d44f889ed13d227944f089dd13b227544e889cd139227144e089bd137226d44d889ad135226944d0899d133226544c8898d131226144c0897d12f225d44b8896d12d225944b0895d12b225544a8894d129225144a0893d127224d4498892d12522494490891d1232245 else 0x45888b0d16122c145808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b145608abd15722ad45588aad15522a945508a9d15322a545488a8d15122a145408a7d14f229d45388a6d14d229945308a5d14b229545288a4d149229145208a3d147228d45188a2d145228945108a1d1432285)) else (if page < 62 then (if page < 61 then 0x477aa9ad53ba30d46188c2d184230546088c0d181230045fe8bf517e22fb45f48be517c22f645ea8bd117922f145e08bbd17722ed45d88bad17522e945ce8b99172a2e445c68b89170a2e045be8b7916ea2dc45b68b6916ca2d845ac8b5516a22d345a48b45167a2cd45988b2d16522c945908b1d16322c5 else 0x54e296791d8a859489ea88d47126184a2295d14ba23d9499299fd24b293e47ce9591291a45450a292b951026494bc6a54527829d24ce29211474a4cb4a64a2b92fb25e04c109d254a6aa5b4faea1811f1a4b652909039440288b476494fd32228f052a09f712f9285f499ca1354d7253a4ca6a94d3f028e0) else (if page < 63 then 0x53fc972d4bca89c48e29c7d3b2275d4b0493cd43b23e952ce9a5132323e0511aa2294cda524508ca2b533ea87d5342a37d4b6265a4dc8a7d148723a04c18a9312bca92f49a68ebd2b6272353e6a5c9465aa4a4732a8c12b529b95468a7412aea8cd50d69005201a3c254069581229a45253d690f51c226fe else 0x9f4d41124264c50973925c2630501e8f7539427ef53fa9ce9228a62c51a4a62527228c54a8a943d345a850494c9fb51e62838))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9078 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-9078)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 27, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4059) : wantedMask i=outRhs i := by
  by_cases he0_32 : i<2048
  · by_cases he0_16 : i<1024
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
            · have h := outPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
    · by_cases he16_24 : i<1536
      · by_cases he16_20 : i<1280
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
            · have h := outPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
      · by_cases he24_28 : i<1792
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
            · have h := outPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
  · by_cases he32_48 : i<3072
    · by_cases he32_40 : i<2560
      · by_cases he32_36 : i<2304
        · by_cases he32_34 : i<2176
          · by_cases he32_33 : i<2112
            · have h := outPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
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
        · by_cases he36_38 : i<2432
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
            · have h := outPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
      · by_cases he40_44 : i<2816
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
    · by_cases he48_56 : i<3584
      · by_cases he48_52 : i<3328
        · by_cases he48_50 : i<3200
          · by_cases he48_49 : i<3136
            · have h := outPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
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
      · by_cases he56_60 : i<3840
        · by_cases he56_58 : i<3712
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1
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
