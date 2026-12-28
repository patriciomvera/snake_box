import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2e40b702d40b202c40af02b80ad029c0a602940a1028009a02500930248091024008b02280880210081020007e01f40630188061017c05e01700570158055013c04b0128049012004701180450110043010404000fc03e00f403c00ec02f00b80290094024006c01a00640180058014 else 0x50013f04f813d04ec13a04e413804dc13604d413404cc13104c012f04b812d04b0129049c1260490123048011b0464115044010f043410c042c10a04241080410103040810103fc0f203b40e803980dd03700db03680d903600d703580d503500d203440d0033c0ce03300c502ec0ba) else (if page < 3 then 0x7b41ec07ac1ea07941e4078c1e207841e007341ca07241c8071c1c6070c1c207041c006fc1be06f41ac06a81a906a01a706981a506901a3067c19a0664198065c1960654194064c192064418e062c188060c17605cc16f05b816d05b016b0598164058415f0578159055c1450508141 else 0xac02af0ab82ad0ab02ab0aa82a80a9c2a60a942a40a8c2a20a842a00a7c29e0a742980a5c2960a542940a3427109c026f09b826a09a42670990263097425b0964252091c24308f023b08e423808d023008bc219083c20b0828208080c20007f81fd07e81f807dc1f407c41f007bc1ee)) else (if page < 6 then (if page < 5 then 0xd8c3620d843600d7c35e0d443500d3c34e0d3433e0cd83350cd03330cc032e0c903170c543140c4c3060c143040c0c3020c043000bf82fd0bf02fb0be82f90be02f50bb42e90b9c2e60b942d70b582d50b4c2d20b442cf0b382cd0b302cb0b242c80b1c2c60b142c40af42b60ac82b1 else 0x103040b102840910203fc0fec3fa0fe43f80fdc3f60fd43f40fcc3f10fbc3e60f3c3cd0f283c90f1c3c60f043c00efc3bc0ee83b90ee03b70ed83b50ed03b30ec83b10ec03af0eb83ad0eb03ab0ea83a90e743990e603950e5038b0e283890e203870e183780dd436c0da43670d94364) else (if page < 7 then 0x139c4e613904e313884db132c4ca13184c213044c012fc4be12f44bc12ec4ba12e44b812dc4b612d44b412c84af12b84ab12884981250490123848311f047b11e4478114445011184451110443110844010fc43c10ec43a10e043710d843510cc43010bc42c10ac41f106c418105840d else (if page < 8 then 0x163458b162458115fc57b15e457815dc57615cc56d15b056b15a85521544550153454c1528546150454014fc53e14f453c14ec53a14e453814dc52a14a0522148451f147851c146c5191458515144c512143c50e143450c142c50a1424508141450413c84ee13b44ec13ac4ea13a44e8 else 0x19c066f19b866c19a06671994664198c661197c65e196c656194c651194064b192064718cc63218c463018bc62e18b062a18a4628189c626189060d18205f717d85f517d05f317c85ee17b45eb17085bf16ec5b616d45b416cc5b216c45ab16a85a916a05971654594164c591164058f)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x1c507131c487111c3070b1c287091c207071c187051c087011c006f21bbc6ee1bb46e71b986e41b8c6e21b846d91b586d51b346cc1b2c6c81b186c51b046be1aec6b91adc6b61ad06b11ab06ab1aa86a81a986a41a8c6a21a586951a406891a206861a106831a0467c19dc67419cc672 else 0x1f207c61f147c41f0c7c21f047be1ef07ba1ee47b81edc7b31eb47a31e707971e587951e5078d1e3078a1e207861e147831e087811e0077f1df877d1de47761dd07711da47641d8c7601d7c75e1d707561d5474f1d287381cd072a1ca47261c947231c887201c7c71d1c7071a1c64716) else (if page < 12 then 0x223c88d223088b222888421cc87221c487021bc86121808492120847211884520d082b20a8828209c8262094823208481d206880a201480320047ff1ff47f91fe07f71fd87f41fcc7f21fb87ed1fac7ea1fa47e21f707db1f687d91f607d71f587d21f447d01f387cd1f307cb1f287c9 else (if page < 13 then 0x25b896d25b096a259895c256c95a25589552550950253c94d250493d24bc92e24b492c24ac92a247891d247091b246891924609172458914244c912243490123ec8fa23e48f823d48f023b48e4238c8e223808dd236c8da23648d8235c8d322fc8be22ec8b622ac8aa22a48992250890 else 0x28aca2928a0a272898a222884a0f2838a0d2828a072818a0128009fa27e49f827cc9ee27b49ec27949e227809df27749dc276c9d927609d727589d4273c9ce26e49b626cc9b026b89ab26a89a926949a0267c99e267499c266c99a2660997265899526509932648988261097c25e496f))) else (if page < 16 then (if page < 15 then 0x2a38a8d2a30a8b2a28a892a1ca862a14a842a00a7f29f8a7d29f0a7b29e4a7829dca7429cca7229c4a7029bca6e29b0a6b29a8a6929a0a672998a652990a632988a612980a5e2970a5b2968a592960a512930a462914a432908a3f28f4a3c28e8a3928dca3628c8a3128c0a2f28b8a2c else 0x30c4c2c3090c223078c0f3034c09301cc05300cc012ff4bf92fdcbf32fc4bd12f34bc92f14bc32efcba32e84b992e4cb8f2e24b812dfcb7b2ddcb732dc4b6d2d9cb632d80b5e2d70b592d54b512d3cb4b2d1cb412bf4adf2adcab52ac4aad2aa4aa72a8ca9f2a74a992a54a932a44a8f) else (if page < 17 then 0x3cd0f333cc4f303cbcf143be4ef83bd4e993a5ce953a4ce913a3ce8d39ece693954e3f38a0e0e37c8d8f3594d643584d5f355cd2633d8cf533c0cbd327cc9d325cc95322cc89321cc8531d4c7331c4c6f31acc673194c633184c5f3174c593144c4d3124c473114c4330fcc3b30dcc35 else (if page < 18 then 0x44f913b44cd13144991244465117443510a44190fe43c90e743990e243710d9433d0c643150c142f10ba42d90b342c10ad42a50a642950a242850a041610574159052414104f413904b4129049412101940610133fd8ff53fd0ff23fc0fd03f3cfa43e8cf9e3dc0f6f3db8f6c3dacf35 else 0x4b892dd4b652cf4b2d2c64aed2b94ad12ab4a9d2a34a812984a4528d4a1528149d1270499126049612504935246490923f48e5236488521c484520b48011fa47c51eb47a11df476d1d147391c547091b846cd1af46951a3465d196462518845ed17a45d516c45a915e456914f452d143))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x500940150013ff4ff93f94fe13f74fd93f54fd13f34fc13ef4fb93ed4fb13eb4fa93e94fa13e74f993e44f8d3ba4ed93b14ead3a44e753974e453884e0937f4ded3734dbd3664d8d35c4d613524d2d3444cfd33b4cdd3304cb13284c8931f4c753164c493084c152ff4be92f54bbd2e9 else 0x51c947151c146f51b946b51a54685189461518145f5175458515d456515544a512144651114435109441510143f50f943a50e543850d943550d143350c943150c142f50b942b50a9429509d4265091421508141f507941d507141b50694175059415504d4125045410503d40e5011403) else (if page < 22 then 0x546951954615175455514543550954215075419505540950053fd4fd53e94e8537d4de53754dc53694d953614d753594d153354cc532d4c752fd4bc52e94ad52a94a952a14a352894a1528149f527949b52654975259495523d48c522d48a522148051f947d51f147b51e947851d9475 else (if page < 23 then 0x59d9674597965859296455911643590964058f163658d563358c963158bd62e58a1624588961358295fe57d55f457c55db57595d557315ca57255c557015bc56d55ae567d59d564558c562558555ed5665591561557d55a5561552554154c552d54354e153554cd530549d526549151d else 0x5da97695d997645d8175d5d6d75a5d657585d4d7505d0173e5cf173b5ce97385cdd7325cc572f5cb572c5c8d7215c7171b5c657115c3d70c5c1d7035c096fd5bf16fa5be56f55bc56ed5b996df5b716d95b5d6d35b456cf5b396c75b096bd5ad16b25a9969f5a7568d5a1d68459fd67d))) else (if page < 26 then (if page < 25 then 0x6225882620587b61e587861bd86861898616159851614184c611183d608181e607181a6065816604d80f603580a601d8055fd17f25fbd7ee5f917e15f717d45f497d15f217c15ef17b45ec97b05ebd79d5e6d7985e5d7945e4d7925e457905e3978c5e297895e1d7845e097815de176b else 0x67b99e1675d9d267359c266a99a4665998165d5966659195d65659516525948651d94064fd93b64e993964d193264c1928649d91f64719196459915643d90c642d9066415904640990163ed8fa63dd8f663b18eb63a98e863498cc631d8bd62dd8af62a58a1627189a623988c622d88a) else (if page < 27 then 0x6c89b206c75b126c35b0c6c2db0a6c1db036bfdafd6bf1afa6be1ae16b71ad46b41ace6b31ac56b09ac16ad9aaf6aadaa96aa1aa36a89a9e6a21a876a19a856a09a7e69eda7969d1a7269c1a6a6999a62697da5d6971a596961a57694da51692da4a6915a4368f9a3a68cda1b680d9fc else (if page < 28 then 0x71f9c7d71cdc67715dc4b7115c4370f9c3c70d9c3070b9c2b7095c237085c176fe1bf66fbdbec6fadbe36f79bd56f3dbc46f0dbc26ec5baa6ea5b9a6e61b976e45b8e6e31b876e01b7f6dc9b696d99b646d75b5b6d69b576d45b496d19b3e6cf1b376cd9b336cc9b316cb5b2c6ca5b26 else 0x7609d8175f5d7c75edd7675d5d7475bdd6b75a5d667591d637575d5c7569d567549d51752dd497521d4574fdd3a74cdd3174c1d2b74a9d277495d227485d1f7475d167445d0f7425cff73f9cfa73e5cf573cdcf17389cde7335cc172b5ca87289c9d7271c9a724dc927241c8f720dc81)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x79d5e7279c5e7079bde6c79a5e62797de5d7971e597961e577959e557935e4a7925e447909e3f78dde3078b1e28789de21787de1d786de1a784de107835e0b7805dfd77f1df977d1def77b9dec7781dd57725dbf76d9db476cddb276b1da97699da47689da17681d957651d937641d8a else 0x7eddfb67ed5fb47ecdfb27ebdfaa7e99fa37e55f947e4df907e3df8e7e25f837de1f777dd1f6f7d9df667d85f5d7d71f5a7d4df517cf9f3d7ce5f2f7cb1f2b7ca5f267c95f207c65f167c4df0e7c29ef07badee97ba1ee27b81ed07b15e9e7a61e937a45e907a21e847a0de7c79e1e76) else (if page < 32 then 0x84ba12d84ae127848e122848211c8456111842e0e4837e0dd83660d5834a0ca83220b082be0ae82b20a682960a4824608e8226083820a08081fe07e81ee07781ca064818a045811204180f203880c202c80ae027806e015804dffd7fe9ff77fcdfeb7f9dfe67f61fcb7ef9fbd7ee5fb8 else (if page < 33 then 0x8b7a2dd8b722db8b5a2cf8b022bb8aea2b88ac62b08ab62a88a962a28a7a29c89e6278899a2648982247891624388be227889a21b88562128842207880e1f687d61f287721d5872e1c686ce1ae867219b866219785da16f85ba16d85ae1678592163857e15b854a14f853a145850212f else 0x8fda3f58f8e3dc8f5e3ce8f2a3c98f1e3c48f0a3bd8eea3b48e9a3a58e8e39d8e5a3948e4238f8e363898e0e37d8df237a8dde3708dae36a8da63608d7a3548d363468d0233d8cf233b8ce63388cce3318cbe3258c923238c4a3088c1e2fe8bf62fb8bda2f38bca2f08bb22eb8b8e2e0))) else (if page < 36 then (if page < 35 then 0x93464ce93324ca92de4b692d24b392ca4b192c24ad92ae4a8928649f927249b926a498925248d922e488920a47f91fa47c91ee47a91da47591d247391ca46c91ae466918645891564539132442910243c90ea43890ce43190b242b90a242790924239062417905640390063ff8ffa3f8 else 0x96ca5b096be5ae96b65aa96a65a8969e5a696965a4968e5a0967e59c966e59a96625979656594964e58b9622586960e58295fe57e95ea57295c25679596561957a559955e54a952253994c652b94aa5279492521948251f946e5199452513944a4fe93b64e3937e4de936e4da93624d3) else (if page < 37 then 0x98da63598c262f98ba62d98b262a98a6628989e625988e61f987261b986a619986260c982e60a9826608981e604980e60298065ff97f65fc97ee5f997e25f697d65f397c25ee97965e297865db976a5d997625d697465cf973a5cc972e5c8971e5c4970e5c096fa5bc96ee5ba96e65b5 else (if page < 38 then 0x9a666989a5e6969a566929a466909a3e68c9a2e68a9a266889a1a68399fe67d99ea67999e267599d267399ca67199c266f99ba66b99aa66999a2667999a6639986660997e65e997665c995e656994e651993a64c992e64a99266469916644990e642990664098fe63d98f263b98ea638 else 0x27459bee6df9b7a6dd9b726db9b6a6d99b5e6d49b4e6d19b3e6cd9b326cb9b2a6c99b226c79b1a6c49b0e6c29b066c09afe6be9af66bc9aee6ba9ae66b79ada6b59ad26b39aca6b19ac26af9aba6ac9aae6a59a926a39a8269f9a7a69d9a6e69a))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2487 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 55, refAt (2432+i.val)<10054 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2487) : refAt i<10054 := by
  by_cases he0_19 : i<1216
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
    · by_cases he9_14 : i<896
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
          · by_cases he12_13 : i<832
            · have h := inPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := inPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases he14_16 : i<1024
        · by_cases he14_15 : i<960
          · have h := inPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := inPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases he16_17 : i<1088
          · have h := inPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases he17_18 : i<1152
            · have h := inPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := inPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases he19_29 : i<1856
    · by_cases he19_24 : i<1536
      · by_cases he19_21 : i<1344
        · by_cases he19_20 : i<1280
          · have h := inPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := inPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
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
          · by_cases he27_28 : i<1792
            · have h := inPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := inPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
    · by_cases he29_34 : i<2176
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := inPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := inPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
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
      · by_cases he34_36 : i<2304
        · by_cases he34_35 : i<2240
          · have h := inPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · have h := inPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
        · by_cases he36_37 : i<2368
          · have h := inPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases he37_38 : i<2432
            · have h := inPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := inPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5000, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2487) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5000, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 243690450811692761 349105037316263642 324753951524824795 148133016212279202) (.w4 52431485554200114 90432956631420134 147708355858998354 340379403229926598)) (.seq (.w4 114210544161859258 68189724843248746 18235544232201394 179652789015090158) (.w4 194156919508376894 71989623167099974 133491069056655382 186975463729865910))) (.seq (.seq (.w4 111819978534884622 263390293212989638 326728004415853558 289006629286618127) (.w4 189649471597121434 286156696221584490 46518148685831914 51301003030896206)) (.seq (.w4 186551614658514546 132514990543541426 72271442731668462 263390344790740574) (.w4 326728004415853558 72032797128461566 274509830453271809 324756257720179042)))) (.seq (.seq (.seq (.w4 90430955286892254 134199115939777790 196684684013151690 114351290311316958) (.w4 186694070191332110 263390293212988682 326728004415853558 325740926155924495)) (.seq (.w4 142778184192164022 324756099030131794 328983923104487622 45387975288619526) (.w4 340384269579652702 179656882239776442 313076029912450238 68190949102261646))) (.seq (.seq (.w4 189788585640529074 63410391750907066 228637114492191986 133352204167351382) (.w4 186551902561832490 196691285370017158 114351290305943002 186694070191332110)) (.seq (.w4 2744516356673238 194156919508376894 127585294823040070 205837096111610011) (.seq (.w4 263394253485706958 45393765193552886 279157229073835078 133497687725908042) (.w4 323064599210167430 297033274755977334 18235544534590186 189645150689886286)))))) (.seq (.seq (.seq (.seq (.w4 179514710433801674 313076029912454130 196827379986011534 119137696349883126) (.w4 243690450811685970 285632430068010714 297072307336848250 313215702060442825)) (.seq (.w4 267903578205129166 236513873994392298 129128881101016630 90991083620079646) (.w4 186551722258407226 340377711015302410 179800179445010102 197112823389037250))) (.seq (.seq (.w4 98729605269886422 123219225251482730 133778419524110226 319553184120771858) (.w4 335880286626483926 123641892876652298 135610167259499578 211466552481883062)) (.seq (.w4 127582104715991194 187116184073476286 132514732789929154 313076029912450238) (.w4 196968117474366862 79027735506914038 133778419524110226 319553184120771858)))) (.seq (.seq (.seq (.w4 334892049011412694 110131231555125390 263400854707184914 326728004415853558) (.w4 133496309083348918 113374434367442046 333940882190044886 317303278524895005)) (.seq (.w4 334081306089164558 315754766470283969 3170676179668894 179800179698106986) (.w4 334930008860992194 140108501147919557 308147065365538094 197104156137956630))) (.seq (.seq (.w4 98729605207365078 3170353811884038 179800179698106986 205838547667067586) (.w4 114351290303712950 186694070191332110 4855595950056727 325740926461453155)) (.seq (.w4 278035084016160238 314479620995487450 116463658306703030 133496309083348918) (.seq (.w4 127581967123948386 114351290305947082 186694070191332110 263396216151936726) (.w4 326728004415853558 86626572115944723 27664857290053142 197108549889363606))))))) (.seq (.seq (.seq (.seq (.seq (.w4 267157582023169502 268316835614097414 348823781379872462 194156919508376894) (.w4 205796041303598150 131381089235438822 135886183228705186 255800111350225846)) (.seq (.w4 222861706303310934 132514732838556854 194156919508376894 196827379865297990) (.w4 72272159939037238 114351290303712570 82968230519441754 133778419524504498))) (.seq (.seq (.w4 319553184120771858 63122667582623446 49895960129372162 133920862286054406) (.w4 139967957043318334 208511726735396134 194012325145676330 196681943816146662)) (.seq (.w4 133639997182645726 313076029912449166 25377045427197326 286936571208073234) (.w4 334613014323987137 286897641546387574 298584178702222094 216676038468895350)))) (.seq (.seq (.seq (.w4 349953954733035486 349103418202857722 73961009837837578 133778419524110226) (.w4 319550259248043190 263391513296573830 326728004415853558 36103689762608578)) (.seq (.w4 19356917541313026 44266211567668866 10907509706654754 265642655848272974) (.w4 194012320679920398 285628036464584138 142919072020636538 194156919508376894))) (.seq (.seq (.w4 99998406348219462 135180726548629650 70019153404430218 252276129112856358) (.w4 187116192475579762 43989194949072058 313076167156105226 129976553326187914)) (.seq (.w4 133634151776951299 199638199626016015 91556099234400306 298715875538806035) (.seq (.w4 21889101201220882 181200867195027502 186557726564881422 179521311790666938) (.w4 44684215096247486 349104964175069194 319553184114218378 179800179409882838)))))) (.seq (.seq (.seq (.seq (.w4 252317103196414658 10908656445227369 139963524790157810 142927984246201346) (.w4 286054870157040958 13300510882463802 19634518155920074 349104964174938118)) (.seq (.w4 179661374832845506 252311210618068918 317293812116423077 318707659631693582) (.w4 74381976864365670 112522836847430742 186553899798695242 134198987084076210))) (.seq (.seq (.w4 313076029912458938 196686655382558094 133639997182645722 140641078467694122) (.w4 140252056418845698 314197033479507814 132224006450382058 26114820887352398)) (.seq (.w4 319122901485688334 193871583193269006 286050248771970746 44684214880108562) (.seq (.w4 53691362568372986 184297375236555310 319553184114218378 3176980985220822) (.w4 313076029912457962 314165492449482126 11615118561446770 129275428618207554))))) (.seq (.seq (.seq (.w4 113086903431010734 111121835675814770 186693967161265778 127582611448862166) (.w4 66499448980151623 120549349048127126 99018995721636786 37368781851135934)) (.seq (.w4 138982017411780270 301815540377263878 140104219265270238 138697329743176546) (.w4 127587675324874842 285630772268829938 187256938589523670 263391513296577402))) (.seq (.seq (.w4 286052903075386358 189790483963778406 44684214844462266 53691362557363346) (.w4 194016182177698934 118825324513928262 318707445075873290 334463991976627802)) (.seq (.w4 254243653593138534 348828252564690106 179800179445010102 17566972619727554) (.seq (.w4 20203670281460577 37226150185862230 198660854222493490 180644634425762058) (.w4 11334949163828486 4996827476598058 182929247937696958 0))))))))
def a0 : List (Nat × Nat) := [(1574,149916210557182828279619757),(2486,37388716055533903370478119248684752912),(2264,6420178587211454865419),(616,280421584033558101154029273860078353768462),(2121,3040770491817241451495679514086077835707138988418389106700),(2038,12606722911471627187754727533702652627911268483083),(2480,4178674078610493525062713202024473),(2110,16774267316080086547667645477308272088071996590703261487046701),(2371,626470505960974352319627108499),(2372,596747854394743910039200882833),(2128,249954599182119335140517866236153761270361796784119885),(985,2843651301174581381809962215113560014094704687),(1792,37388716055533601139023215591860838425),(124,249958800999322577931851151095371296301851992429805613),(1299,10950040797767081604155381679049976509565702469611598169050543026696091554900379544780299526322559732825943087259685224497156)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 348823781380265037 79098304992238 26811855185708526 8516256575849162) (.w4 53972846121124054 3172076194436214 313076029912457962 142883966211528078)) (.seq (.w4 286058542193639922 189790483963778406 353185939788986 313081196684445174) (.w4 252277430706967946 249599999398544611 135885990231352842 45248651054875882))) (.seq (.seq (.w4 348827616785800250 179800179445010102 197112823389037250 50737214261925334) (.w4 336017038229603590 130119867500797222 249604298844999550 119700448698501134)) (.seq (.w4 180501345786471466 186554518030589886 132510261901595918 62136007166465506) (.w4 187538585508187358 182894063568623042 252273290070524046 184297379531654390)))) (.seq (.seq (.seq (.w4 349108069553739146 313076029912450238 285953363057382798 129129791922573321) (.w4 208508497028517758 105344279991748810 340376409766956362 208542062069226842)) (.seq (.w4 136585816217691269 51304378881873702 179519391747610010 192750377788965242) (.w4 186694070249264338 43980999839126606 53691362586598402 286054427788645494))) (.seq (.seq (.w4 179800179445016258 326732724474159810 17521969941909606 42724473027232994) (.w4 286054870157040958 184297379531654390 326728000120891074 291829169212462066)) (.seq (.w4 47643713632538522 144471535080768882 186974261160381838 179800179445011726) (.seq (.w4 67634334102135490 105344426020638002 67915650109738314 132507908186770742) (.w4 44026036969474410 255374613181041121 122096572333758170 187116183866384022)))))) (.seq (.seq (.seq (.seq (.w4 196827379855856818 110833531918552722 84797899708894414 79167051339467998) (.w4 68472252087471026 67909083171458366 17567389275589942 228632347072341077)) (.seq (.w4 186697394413705450 179800179445016250 327330184489804482 211321279707942793) (.w4 285627267645382458 105344073833317602 346010483249450290 263394253485712250))) (.seq (.seq (.w4 326728004415853558 97567607236531682 132226866821271286 14847854581714966) (.w4 51299160500412374 73258159924117982 187256938589528806 42719306271495438)) (.seq (.w4 15700959655826914 53691362589737018 179657324823123062 313076029912449114) (.w4 90990735748437390 139938404556154314 276347767437200150 148130628333405818)))) (.seq (.seq (.seq (.w4 191764949032961774 49050629032709694 119564186549158914 346145950799564918) (.w4 134203350666119234 79098448647638 53691362604156398 349105221931832438)) (.seq (.w4 189789985755436242 263390306274448570 326728004415853558 332816674634140186) (.w4 89302332337360825 40043850593665822 11329820965274518 148271464451081650))) (.seq (.seq (.w4 135182272559124058 314339416017806962 73679702337723386 99010886853528498) (.w4 90996941763578618 194152852252200542 15700959655826914 184297379531654290)) (.seq (.w4 340381314424966802 195982675903845734 186697832634848242 332813015309292938) (.seq (.w4 4433787107737769 186698434031715594 184297379531653310 3172076194440898) (.w4 194156919508376894 28218048187573318 3167978619077126 136875610655333707))))))) (.seq (.seq (.seq (.seq (.seq (.w4 348823781529427406 3167897177755318 194156919508376894 286756786969224262) (.w4 115624250099568398 3167897327572150 194156919508376894 90709452805219398)) (.seq (.w4 118997697720687134 345450032918760214 47643795315298038 189649213744813790) (.w4 314167545258386154 11333523319753582 36105451449294010 180501341544189746))) (.seq (.seq (.w4 193871583326705050 42719306070042058 48062618937393210 6694628046995546) (.w4 179800179455229962 148312099301827266 347133153485852465 263816946851577994)) (.seq (.w4 6686334342862214 314478014416748554 194156919508376894 286756924408177734) (.w4 143028766608396306 140955911358978590 143484594760649318 37369915711491582)))) (.seq (.seq (.seq (.w4 14856173766774446 186829529050849238 189649480186664118 131239011730920838) (.w4 313076029912449114 314479019693381006 140245261696274415 44267452809285614)) (.seq (.w4 222861757862447230 211186194378591358 72554030086038534 93249128101906946) (.w4 67626452722321694 118856448964103090 90994562370833738 127583058062681014))) (.seq (.seq (.w4 319550160555943154 196681943622559418 15693872777074138 340377178286129210) (.w4 252273290347085914 353207385392470 187538585362826742 186694070234060226)) (.seq (.w4 263400863389783434 326728004415853558 40040672414704883 36099679041822710) (.seq (.w4 135182792256332278 247353499622906178 118997233751760994 102951545137204326) (.w4 144471144349902426 11338119063863342 186694061650550102 134199111641011470)))))) (.seq (.seq (.seq (.seq (.w4 196968095878415550 263390306202488466 326728004415853558 125653780192366694) (.w4 320956250989074861 347134953002175986 132514732845503670 2042336406602942)) (.seq (.w4 3168232018347154 194156919508376894 231276673607083078 73258271593267530) (.w4 147566785178576182 186551490122163106 196686655118058954 43990062218412090))) (.seq (.seq (.w4 44684558471994370 192745614612299786 189789985755436242 349108069567108282) (.w4 194156919508376894 320997182154155078 147571183206731785 263823015628705826)) (.seq (.w4 136587117579934050 3176749075735458 340379531945779946 263391513102984890) (.seq (.w4 192748720004469750 186694070249264338 48062056296678646 349104964175069194) (.w4 179661374832845506 242565237272321026 136165583772519730 298719457547331082))))) (.seq (.seq (.seq (.w4 119531108049425594 73261419753049250 330948290827848218 4860887384917322) (.w4 48630383749697114 252282103451551138 53691362586592598 349108069565928566)) (.seq (.w4 194012419637843130 179655447922157002 313076029912450238 196686655382558094) (.w4 137405627929531602 68197769276498610 73256111173207938 197112823328604298))) (.seq (.seq (.w4 330916719418611158 247636353291718366 119558804905728782 68752344266116270) (.w4 74241282434992010 340379407524628530 313076029912452790 331059913812022670)) (.seq (.w4 200344043197105414 108723199706472398 189649540318824550 179521053900608786) (.seq (.w4 179800179445011442 187542674180874946 349347180204594626 138560251363534018) (.w4 349420094756560846 0 0 0))))))))
def a1 : List (Nat × Nat) := [(53,4178607233475149519324160584966169),(1299,6774834872164882615895244294144014),(124,347127064895785668416853250662961723367520),(2325,5999442243433296825258557737371588268674211917),(312,258938450070149114211988934783188896983052409595715661),(1874,5517171962803694573567817237536779),(1463,2887225568947125598475993400322715471394991252916832420795902123756926631521714325211639219060747),(892,978283947276870695137575938998409903942306832486908774703108725758736364753592334),(2480,510092050611632510383631736857),(1792,37222562556061091117820057463233306635),(2364,545850139103741356184139235474368191111192),(360,6088408366431319367621808597610413851184570382),(2482,755945268424113435371287586949805699397458393339535205461608288093714575224078350)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 42719310408787657 313076029912456194 73256042689140110 340376392608851186) (.w4 349419948619797986 2051235845443593 330944214742536090 184305338230441462)) (.seq (.w4 243691043678526334 349383119155301550 71425823739546938 332782374776540758) (.w4 186693971367238658 132514732845634834 179800179445011442 197112823389037250))) (.seq (.seq (.w4 252311081796572630 324022815836939297 21182707862537218 147567691397407466) (.w4 4999739442928330 179655499269476454 349806663180424662 263394158749878162)) (.seq (.w4 326728004415853558 114215908660815306 186694070137063306 129277839449039867) (.w4 353207674803278 133779712374408694 67907901969603342 189790200391600222)))) (.seq (.seq (.seq (.w4 42719310566462858 194156919508376894 44658858651624518 184301322361308838) (.w4 42719310422286274 332814900663098686 133921317359789097 340375099693669842)) (.seq (.w4 179800179445010102 326723460229702338 243690450811686202 50776746375057114) (.w4 279303486668481257 137715641733291754 325178002062775822 44266013911879490))) (.seq (.seq (.w4 493403737228830 349804575882413354 114351290269240634 133781632073800462) (.w4 334321905776272626 138560255658492046 252281837330177998 189790200495017566)) (.seq (.w4 179521311790667142 179800179445011442 349109310812791490 17240903124032515) (.seq (.w4 327144294105809406 75374462115184718 133778419523848066 319550259248047346) (.w4 263391513146762938 45253027705197558 126454932475847750 135323233324574218)))))) (.seq (.seq (.seq (.seq (.w4 186832960723288202 342600121569187010 314485981755939518 147568881123532238) (.w4 119141720854564570 68189376946309126 75366310143788938 147708162364999782)) (.seq (.w4 252281837346430926 189790200494888118 348828252447774086 42719310408781494) (.w4 194156919508376894 349105346560730182 135892587131083779 228632188331433942))) (.seq (.seq (.w4 314481991609942106 127582091768564862 340377711012422742 179800179445016250) (.w4 196690610923971266 133639997182645722 186694070173113102 286762504641225815)) (.seq (.w4 116751563031389418 42724215267984610 194156919508376894 129411756357002310) (.w4 76493807011860082 286761697184651454 249601945243031370 332500122652837922)))) (.seq (.seq (.seq (.w4 47639689325907594 308150239217910194 51299160500413874 186412513659391602) (.w4 179521311650288842 194152852252198078 285637386466694626 75789227105395578)) (.seq (.w4 25122047614716658 53550620779939158 44684971048898142 184297379531653178) (.w4 133779712370087306 186694070173113102 72272336264569538 67626671763164310))) (.seq (.seq (.w4 252274252190124126 325459674642425067 340377912810742710 144858336727997442) (.w4 262688912184904406 192182896667466306 314485535132554778 323636529747403002)) (.seq (.w4 129418267533450114 26811258201646166 633325141951734 53692998977388554) (.seq (.w4 243691043720074358 73961009794190650 68189376946309874 75507971117746058) (.w4 187256925705147574 340379536380335378 263391513146887862 326728004415853558))))))) (.seq (.seq (.seq (.seq (.seq (.w4 327327912454460898 114212704615209741 305614606385352518 186698154883615890) (.w4 340377509100197138 299563976782685167 15700959789649138 184297379531654390)) (.seq (.w4 326728000120884954 345444366998934514 314481549391890314 48070994152203190) (.w4 180777366111060346 184297379781345290 186551623290003394 179521311790667146))) (.seq (.seq (.w4 179800179445011442 133640216140784322 252276176573632322 299604916573906626) (.w4 72279358470036405 349945845835302966 299567180879695026 186551490338819906)) (.seq (.w4 313076334783698098 197108335271679370 285632713533756886 138563756139160442) (.w4 299605582307599026 259177767810179313 326731633495968854 133639997182650042)))) (.seq (.seq (.seq (.w4 347134638509887238 243694363587972958 68478385295658302 113226773557610378) (.w4 45387924041960574 138559950952664838 189790200626094770 340377711019365766)) (.seq (.w4 263391513146887862 326728004415853558 133640899043071446 323630047739747330) (.w4 140108306911039238 119136695743878714 75648472376216750 186833145472682082))) (.seq (.seq (.w4 189790209085084870 252282601726612962 327285177350819418 194156919508376894) (.w4 121669866280428614 138565650165205046 135323456720539554 327285164466307214)) (.seq (.w4 197108859278531586 263400597009536190 326728004415853558 71419057576963) (.seq (.w4 91558272617882346 340379536373517974 179800179572549306 132373578745586370) (.w4 197954279436160606 189790200431316250 114077055678516966 208228121474566018)))))) (.seq (.seq (.seq (.seq (.w4 132226016402673666 142078439558287346 229057798121262210 130115199117760058) (.w4 134198987084338374 79174808147271022 189227336502283186 275073502013099158)) (.seq (.w4 186693967161265846 137856263356358582 229095834149528442 496831094660329) (.w4 184300141245441286 22171602602366362 141090176118103498 142082300632700950))) (.seq (.seq (.w4 348828252447773878 105344224158880754 186410847214836742 4859392699077890) (.w4 179800179702828950 216991993619227330 229056883099379165 319553184070306818)) (.seq (.w4 229095834167611094 44404084386897037 193866412324356098 216956890801412119) (.seq (.w4 136305642603216974 42719306271496558 194156919508376894 132512739863635014) (.w4 285632430064866486 141061138961605498 86352145272472362 214273506783726890))))) (.seq (.seq (.seq (.w4 272966498455197174 329124213707577694 140394060872881270 328978214909058710) (.w4 45387975288619526 189790209085476642 179521311598646666 179800179445011442)) (.seq (.w4 326728004371161794 84515075896969154 189510731192404170 275073502013101314) (.w4 186693967161265846 127582611563159478 341042255235589578 341122874898451710))) (.seq (.seq (.w4 196549224899087645 229615276081876138 134198987086435594 275073502013105610) (.w4 229654094071534774 132222876777125705 111122724932100002 86773416992640886)) (.seq (.w4 22166306890253874 131381239548805334 108167168786635134 285630626218311806) (.seq (.w4 194012544312872662 263391513304442314 194155455048651766 132512739863635014) (.w4 229091144118113462 43707745750814581 4163122 0))))))))
def a2 : List (Nat × Nat) := [(2312,149916210557188325837742225),(2364,4178458661930572360074339226501134),(360,451937356592045998354221026280568324202508),(2302,37222765392531691844470779504905805835),(1792,62267096021927796677689421),(1630,82417328632281148603949976623322103955),(1541,1262884089680635373414402916008008630806901762091124899852),(2423,631417429713874665744857456785),(1631,633896029949335544905092956307),(1627,631417429713856629354236100685),(31,1015381740669699660967088583661126021601559554767121012479027248043519008007372811)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 21191147447713917 142084091603789086 91833987933474842 348828252447646586) (.w4 263391513146889198 68193238307116022 186412496429194890 4478386064004282)) (.seq (.w4 55811169749372789 193875642106454762 263390885918999742 343370212413871094) (.w4 255934496577621877 133915265801848190 201190276364832042 200201304445755438))) (.seq (.seq (.w4 186975463519883158 340377711015433486 105344426025878718 119140058652810246) (.w4 186555935392074834 265079194822579378 332774467796931770 71702656385166)) (.seq (.w4 145735050156254494 263395692280355182 326727557628498934 133491905690313410) (.w4 279720042612854446 3027370222747954 293797768441040898 186975450728436918)))) (.seq (.seq (.seq (.w4 105344426051044542 186410847214836742 5006336328930562 194152852252200902) (.w4 326732724506660910 319554945018569410 349663803924456991 343338699999223250)) (.seq (.w4 332773793384301786 348822200662828318 263391513146889198 68193238307116022) (.w4 186412496429194890 229054709779076282 140350614111724410 186973827104186470))) (.seq (.seq (.w4 116182169532212090 181068376003257486 189649540145283158 140360939032224634) (.w4 330666673822836234 67628450087904798 195842251721215274 4999752422463062)) (.seq (.w4 340377711015428222 313076029912458938 78189645728783726 189510731192404170) (.seq (.w4 68190699800827138 186412496429194890 319551457505776826 4864263194312831) (.w4 189649471597121114 199609763953320826 314482318044236570 11337564946637054)))))) (.seq (.seq (.seq (.seq (.w4 46233727600624998 44543417212142810 335026942038445942 193875642109330862) (.w4 179800179445011438 252415900221117838 189227241901331722 326732724603258118)) (.seq (.w4 323769964589195970 3031381604763790 189649540316599486 110524617270698874) (.w4 139262096523726542 189649540316599486 197950894879777658 133920565842613750))) (.seq (.seq (.w4 49618161630913258 229615439512799374 134198986914336406 78187764392076746) (.w4 348828020442205498 142084697189582042 186975463625525230 111824754218307478)) (.seq (.w4 186693971538675602 189510731192404170 45252877263376054 179661155822145582) (.seq (.w4 179516591472057662 344148547460998214 90430842754272854 127025786036361918) (.w4 43567849802108990 265080363156839890 332775172149151758 5000465252951738))))) (.seq (.seq (.seq (.w4 319548914853552150 344175943866193094 275073502005500270 105344396062168246) (.w4 186410847214836742 313076029912454402 257173080317826446 193867245314577486)) (.seq (.w4 127025784866444270 49470741269128346 71702652063438 229054710006087822) (.w4 105344091019349098 252276417025482378 179796185330943166 186693967164019894))) (.seq (.seq (.w4 194157117200995586 79210666965410886 126175232160369757 78783596751818238) (.w4 229086552686666253 115061549207063833 115093812861406534 205132077137600637)) (.seq (.w4 74241342344202270 282393281584760766 186412505029089382 187819892838307002) (.seq (.w4 116322336685492650 319548627279480782 73115214771161023 137862070091975594) (.w4 131520250399498610 186691347138545598 91835250743513134 116329285975869390))))))) (.seq (.seq (.seq (.seq (.seq (.w4 227085440453157610 118824555580429346 186557894081972098 134203166090138810) (.w4 310125390425204170 285490030515785670 291688767585714474 313076330488598422)) (.seq (.w4 197956689974072730 67627767027402650 186694980829383986 189790234857510066) (.w4 340377513585479682 74249524284690174 328274639069843234 132790263711207090))) (.seq (.seq (.w4 141058433305350198 267051602530339150 340234035691987318 142082313598077518) (.w4 71427400159535682 139264029031474698 338554527420586814 314480720377620154)) (.seq (.w4 106892740264927806 67909083230574070 186553328408401954 105344915658050478) (.w4 127723125488946506 118854872751740414 219626891766995806 145735058740807742)))) (.seq (.seq (.seq (.w4 186692734455587910 145598663513937074 319548507033244946 55672127504486142) (.w4 24846731762270710 180221666020884850 348823785792672698 45534511161479222)) (.seq (.w4 139261263291425862 239650510326009902 137858685683044265 145735247608879542) (.w4 146306216373068914 205127179617411962 186975454977526454 75128386256184434))) (.seq (.seq (.w4 13723930192452025 7114194766603774 21182570467888742 129128864139779390) (.w4 315326712835673046 142078525413855094 71431828327701402 267756471136626186)) (.seq (.w4 134760429466360634 111538314356525246 67626452754303090 119700861057174450) (.seq (.w4 197953322767818230 106330434583334314 217371316423301218 186693967164019894) (.w4 313076334786450690 132790276416804238 135042063395526042 45532737244302894)))))) (.seq (.seq (.seq (.seq (.w4 326726118939365422 140430426427958138 63826037960148449 146157906967332150) (.w4 17669742628510358 49756476890746470 146300658867834926 63128405364417402)) (.seq (.w4 252557883177240414 17666762028026550 99153810549835142 308575836016938950) (.w4 79456768340990842 267757184255593566 126315230954457278 105203405066144866))) (.seq (.seq (.w4 67626452728614314 118856448964103090 198096267750608202 115761048995304954) (.w4 140389186010944754 189508738403476202 189790290689463474 132790276616692418)) (.seq (.w4 135042063395526042 45532737244302894 326726118939365422 338231654510568314) (.seq (.w4 247490869819280218 338547097268849582 119284644353476506 246512180109446474) (.w4 77619342713755130 74241097633700890 140387790078941218 145735058740808242))))) (.seq (.seq (.seq (.w4 186551580350686322 189790200494888202 146025531672044614 319548910629359294) (.w4 178111328602001150 33994668306932090 48343329398129010 21610159288714574)) (.seq (.w4 130964954138615710 296367718119052470 46654861959044237 32863240766161282) (.w4 189650330460692710 194575502739186370 227898222327829922 11052705514463850))) (.seq (.seq (.w4 193875444540834098 36669933640848782 34551382232207022 123923092987777026) (.w4 344035193448500982 146025531851345434 197951561736720126 111959569077835262)) (.seq (.w4 191061609549336086 126919781983260350 186831122563139673 20625061184378050) (.seq (.w4 330205962463413374 313077614568481102 41587951553160058 63262748703786478) (.w4 279412742 0 0 0))))))))
def a3 : List (Nat × Nat) := [(2053,9696016872605473615299900977831947),(547,9655447101637939345954612041580572),(35,10425668602031588754187892912898062),(562,7600779215131275837517),(559,694255455084390897710493970081812745183358),(1627,85737741269515705980542852709239463948),(817,92386538618001293968423583170321318056),(495,98616018196411821816622569989860169553693332306678275603793694159145571401744),(1613,7708117872315381200209825027563524),(527,42373929596205345450759493922097078386),(533,9574307552449057567605232774479896),(125,3089864238526916217153284837068827421255238557490223489049),(997,77076621959817016434630732),(1528,3869391648414614851583852217071903165347217414),(76,25922927714297245119925641726753218587),(901,3384070445150184454490933476840058004803597183883286290508),(686,1010234333924861471960524267544),(146,96718788228421268288118816),(2131,3193960934922201373999228594922541285992291793507786915881)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 493219291268237 257171731519440022 71775567807850 41447209697346698) (.w4 116891320208167986 65799227676107622 319553184123127654 221032196259516118)) (.seq (.w4 66678510598558918 218075145653521549 107599515885967498 107318599355108339) (.w4 113506856744061902 94367648211897490 94403791452966394 194014665782662981))) (.seq (.seq (.w4 313078851655114302 282574314514490234 339813575563614725 120263991376813022) (.w4 217372703697734578 141092873379059730 36521406279258174 219058139121651370)) (.seq (.w4 189510533563221126 132369399737816242 134197273515859894 182195066154849498) (.w4 314445644392764462 133922180596957878 241161398046886434 128284301658494994)))) (.seq (.seq (.seq (.w4 146162120228407942 31315059704014266 313073452809520022 133639997182643890) (.w4 197816927362289382 208895856789624314 333618866836278918 133915270253453202)) (.seq (.w4 216813460473188414 146024698434357814 133639997182643890 134203840343772818) (.w4 197810588207090682 109004879562511866 121537191422660666 198090821684759174))) (.seq (.seq (.w4 189509730654164470 285632524554409138 187818226341323642 20336598503493282) (.w4 212444027006029390 222476709745594002 76041956825833221 114773859438758834)) (.seq (.w4 243693105174482770 114812393768162510 4857004611281993 139230353316193978) (.seq (.w4 5987590405298598 308432443182648926 178529904286832738 194429005532964506) (.w4 124772444314211738 109852243301566622 132083247501741282 132364834049298178)))))) (.seq (.seq (.seq (.seq (.w4 189788950751808506 70942145447050 219062344031868122 146022993388573690) (.w4 128991820310320518 6971898151633034 15982232629346594 134198892597415538)) (.seq (.w4 18827597003433418 37792420122788261 238483473053715866 114212279515811030) (.w4 134902601511407218 289429778115231899 139403984769062470 14854919648510270))) (.seq (.seq (.w4 176700720671166066 189227267724219590 68190326202242318 187538684153498802) (.w4 8655743424238778 139408893919044390 193869861030923322 133636157481883022)) (.seq (.w4 8515105705493770 80997853119349122 67915658649865362 147151586373078630) (.seq (.w4 306039791036996746 14989669973689382 194153281624801702 176700720555560530) (.w4 189649540316206346 132369614493127886 15977783180206006 132655470272512242))))) (.seq (.seq (.seq (.w4 289433407539940723 119000755732947898 5420465727409298 11192884676201250) (.w4 128992795170504998 189508420548493450 187397753389782202 15977783180206006)) (.seq (.w4 121143841425526326 12458976460210353 139408107940026850 194151061129727034) (.w4 129413817821369258 133636157481882830 13581655286285578 919102713069766))) (.seq (.seq (.w4 131381213488554202 119000308940481258 345443736552277898 200625629954379862) (.w4 36944735336866298 193869860920557994 157415029021939086 189227250544350110)) (.seq (.w4 132655470278284558 285632743607047374 194570962902652290 121562218175726022) (.seq (.w4 245941529037180845 75509294088916254 345443736552277898 37788451695038550) (.w4 196686358850503722 345300163229488606 133915729555689178 211461682171813590))))))) (.seq (.seq (.seq (.seq (.seq (.w4 134198892529916058 196686358849070538 133636157481883102 40181667507381847) (.w4 295900571422885002 345303767770144606 176698220990895826 193733869480509578)) (.seq (.w4 187396451975106262 333624510713725107 133774730149298966 345447602096246730) (.w4 67909323596434638 186693683729858738 285630780948686282 147004784215004546))) (.seq (.seq (.w4 5841830912038094 64952311842674770 133778973468591750 205556638904419466) (.w4 75649717959720962 304487564017475370 225678483196022870 187538705775137706)) (.seq (.w4 6970545273640386 177968002304118866 181763662373000186 146719177594836026) (.w4 11194752980682030 189649463009414738 187397740493214074 285628117753597310)))) (.seq (.seq (.seq (.w4 132655470277760386 15977675806802058 232851044502241459 40885904722560118) (.w4 146868135653081090 135182251072622678 130113004146589874 4860848745420170)) (.seq (.w4 132655470278289082 133636157481881266 10203727766164890 11194752912920658) (.w4 189649463009414738 182190453424066938 11337217032918062 187393351008718206))) (.seq (.seq (.w4 40146565956044078 77053898850470 146860722558927766 135182251072622678) (.w4 348828252447774086 193733869480513210 137997585017016022 8938055655851274)) (.seq (.w4 94194859553399002 82545665926826642 141234409833040818 28500189653441530) (.seq (.w4 40888627868405398 280701369348849886 130116298434085938 4860848745289094) (.w4 340379330215482554 146724769526261434 206291692348051282 6269112620752961)))))) (.seq (.seq (.seq (.seq (.w4 200622486099921118 11194061440222442 128986361413833686 176700720555561898) (.w4 189649540316206346 44969675861075402 145598654757011654 142216093416885910)) (.seq (.w4 133636157481878294 130112295723539598 219099001358061642 139408107940026625) (.w4 147144937747978062 182191363916891574 193869861166980238 186693683729864078))) (.seq (.seq (.w4 15977753252007654 146723274797547906 193733869383525098 67909468656602838) (.w4 200625780360550554 157418817097368626 189227250544350110 122092929028035854)) (.seq (.w4 241578615532230778 206395609118477558 106330692434991886 90145533192506542) (.seq (.w4 251994104393172874 219062386837625026 141239666801442970 131379315136856854) (.w4 157418817273138802 132655470327174046 133638961952788062 147112546074169386))))) (.seq (.seq (.seq (.w4 133491077620769262 139410079361600570 5987590287463370 4862330447531378) (.w4 340377711163544762 44969705721499322 145598938398523590 139368994940982658)) (.seq (.w4 133495445692815034 282220517715415082 193870144607290374 46654892028007822) (.w4 86207781743071306 82971799872675834 105344395980507490 187113542427679738))) (.seq (.seq (.w4 196968130229376186 71127099935031 176697061502035210 314481966061523882) (.w4 345443977062422039 82970820454196822 206256280301277102 257203882573758642)) (.seq (.w4 11194078562289886 295904278007841090 4859379866337450 186694061641372026) (.seq (.w4 132655470329926914 10203680521522782 219062378264069422 285630428573409110) (.w4 121145198442648962 218534028716218433 0 0))))))))
def a4 : List (Nat × Nat) := [(2131,3579469711666098061883937813163475889061068841),(2346,794796195459641286736292216864),(473,557135586968999963412805984381),(764,77379554481075164625920145),(762,9756470439506951432505087237447825),(670,5687297131908364353918624848881292943776006206),(2007,85405880525673136019791456038088335364),(677,8835179023235755219591894413232646180975406058380927831983356968536580113),(1452,592923351884529836750856449338206924740035674040909769669686332602224924715786251),(2270,25913445414230207681519514500184164626628174748983887074041867),(1580,15167145345400984831982743699659611304608849940518345250004996),(1985,708149458398775534967408812043),(815,599233708590824708416018284568),(1348,24426876864859972678165349268665278475),(653,4594323774670345179720408701655090183379492878),(133,48414472011205171361429465435910836453082600185867),(863,721436006486899302490477821235255992000523),(38,2687546084452560023349165049069605494662094859),(1556,721436006547746530696859318797084657852427),(860,721436006547746530696859242235340297175051),(1552,916743099752597433697499575745981203219781674561185235742969211002894)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 44263510101790805 178249460281052542 145599616932970570 186688426660141326) (.w4 132655470278289082 80965926373229822 209350447853013262 196825271137410042)) (.seq (.w4 146021232577680854 257201769347616358 6126154567850126 228635190425354410) (.w4 179511969962065998 225678487665708658 134203840397115530 132367557144159690))) (.seq (.seq (.w4 44969705781403574 81593982657036486 133352126745218933 144188810268181454) (.w4 81700695493382118 72552754652846026 119700448694307330 283945049114353142)) (.seq (.w4 28500189779398598 186692214851047062 193733869477762318 106332904098959062) (.w4 116326167765912542 107881068122805454 176700720626997330 86240944313404970)))) (.seq (.seq (.seq (.w4 130960633231641313 1622516272267630 10353867140169974 193869861036433050) (.w4 4859379866211726 14821033590985926 319267392562463038 295906507240447642)) (.seq (.w4 77619733532836010 130115357977413514 189508420548493450 193733869477760742) (.w4 2322428418264790 107881003579801986 340377509051177042 67627989261192890))) (.seq (.seq (.w4 242288251383652942 117027115086711314 142078877645209626 37507680995712138) (.w4 14848262557470382 194153281624801326 176700720671168782 285630828045079738)) (.seq (.w4 8515105648743810 219061192892022850 295904617590753550 6966688390780314) (.seq (.w4 94758909015687306 82545412659416450 245943066728401426 176700720671162394) (.w4 132655470327698626 275675467472244318 29485274811269977 99857618134572918)))))) (.seq (.seq (.seq (.seq (.w4 137854807430342098 187116192518307870 132655470253774030 285627834378686030) (.w4 319272589562942850 94790411517466351 90707830331089486 275638676771375474)) (.seq (.w4 146302922010729294 146440928017851770 14295195334152178 132224014953415730) (.w4 186693082434440818 340377711013074114 1481821965192890 178525716855193890))) (.seq (.seq (.w4 219063619384446978 257203307089171514 81564107088789826 46655768192030082) (.w4 275782540004922758 85782241556499770 94648853642676114 85641529975184498)) (.seq (.w4 141089905586669938 130111835909062910 157418817243388174 134198892597416862) (.w4 187395915091092938 116329924734850266 131522230400522910 75512987639417534)))) (.seq (.seq (.seq (.w4 82264736375179970 68470886239636506 77900581436335262 79878925041211118) (.w4 137856362258566814 194153281504615562 186693980052855054 8518666369176770)) (.seq (.w4 132367540015267882 89728564898201631 176700720671164418 315744561590864367) (.w4 146297862848185486 98589602241908394 319272589521782666 90707830338823582))) (.seq (.seq (.w4 141093715107844038 915032053317922 182050673562550302 257202009973789754) (.w4 11329683503125458 145742386053713586 295904621611128218 194012544136446122)) (.seq (.w4 187110639109739422 129412168866403530 146016567956799942 139231955395876046) (.seq (.w4 338827073323342306 142077125257662530 285627593783976682 257203251261804590) (.w4 132650999213530886 132505769083076746 187397877901365302 314480548533803135))))))) (.seq (.seq (.seq (.seq (.seq (.w4 145742385854350386 43143889401222418 4861359679276266 46655849755387578) (.w4 193730871606054582 314443178965663910 145739619949420502 275921637996433474)) (.seq (.w4 144191048194523454 14574857907805326 128991824516284638 2322656041178026) (.w4 187396421897094446 194147401899376790 146402218612949034 28219019906845074))) (.seq (.seq (.w4 221210059469430710 130113158918111657 44966115012841146 86202573051429279) (.w4 51443999568895926 5277700924048814 132655728031760550 5701217977341134)) (.seq (.w4 283058448598111178 319266043987171922 139264145024026578 221169416286568766) (.w4 348818013186228386 107879294218207686 314481467546341318 187396413449765666)))) (.seq (.seq (.seq (.w4 221208195646166402 283941239593310305 129132897009733494 221170533048848450) (.w4 27805251186920682 145742385928536866 128991820310320526 186694061641372026)) (.seq (.w4 6970553997268238 131382489266328782 5709314105376934 4855621709530542) (.w4 6967878039185082 319264119897227431 139264192481796022 132226918496933070))) (.seq (.seq (.w4 128992593330736723 5559583923044578 177972151170958606 130118059311829962) (.w4 228628537316545934 5595687527720634 5988028414103621 6970454900546278)) (.seq (.w4 44969675861072226 187396438085828766 17240864467783726 348823777124096142) (.seq (.w4 146549660406714042 145738164049742026 193729127729276018 309166647402761914) (.w4 325746947775077821 80856721703642174 116464680520321266 129692608549947658)))))) (.seq (.seq (.seq (.seq (.w4 68189402896597162 114490013355417842 191191892963167410 133771066476922142) (.w4 79173566867774606 187538684142883822 145738164012781638 225678487665708658)) (.seq (.w4 186693988636104066 132655470444877002 51164014813711966 80898305375667638) (.w4 142928778823274517 81000830611426858 68196712749664522 314477932868862014))) (.seq (.seq (.w4 329116036126414138 314063554519699162 193869860980465602 313076240294287630) (.w4 129412168874272202 194575528452751490 132373041741628854 51163989114953654)) (.seq (.w4 179796953887347694 209951129170679182 37515330419234317 110412908362400534) (.seq (.w4 98730983874435226 189649540316730566 124908151485599438 84938821775467442) (.w4 114355323282590962 225680725226621970 189649540318827906 187532842944898746))))) (.seq (.seq (.seq (.w4 132655470272124354 36944645138455987 139682273121865742 225681889294224522) (.w4 285630806518600890 33988930266666370 179796953960742930 196827379969627534)) (.seq (.w4 199499283305010346 132655470201214798 191763303177488634 126599824218328570) (.w4 117026363399277878 331370765121693274 127586696072340334 186553946932057638))) (.seq (.seq (.w4 340377711163544762 194995863897050810 51163989305656758 81557393854496846) (.w4 80859612134969730 308008392461886034 500997199699534 72559772435811582)) (.seq (.w4 329118952331741698 286058529541262258 81561830765563970 179797619751583822) (.seq (.w4 186553465902927474 313076317603566858 129412168874272202 285636166560581046) (.w4 81594120275036410 329150198235864301 0 0))))))))
def a5 : List (Nat × Nat) := [(1556,88065918768035465172956450468181188619),(612,721440991578725719241960164102141607247883),(635,740488661894947190564453502019568950165515),(1721,88065512978697674778184879984393420811),(103,10749949465156736704150064951640075),(40,6774597182840972272452019981230091),(41,10750184689782431007699996109840395),(916,4158322340433751180003084817653788),(39,1312260873134717616286771290123),(1571,1312260873134717625633559683083),(2196,5423770643068132515857),(574,67707372832082684608241681),(579,61660640570989158995320849),(2338,10515157590652121374754)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 157696736068969609 193874349179732266 309131458692322486 235950468845871030) (.w4 127584922087791550 132655470201213014 51163989175240954 194156919416884946)) (.seq (.w4 27806057692894394 352043438768298 193873881242468358 313078168681387402) (.w4 277439179726329230 90427407629485970 236372951863725706 133776577128635150))) (.seq (.seq (.w4 10344224743040474 4577917715159122 309131458869269926 139408108067037110) (.w4 313074616670558014 305619915088532878 51444042501000934 225677006038436090)) (.seq (.w4 186550029872076162 186412590968935690 129699853233263874 157701851403327510) (.w4 209351268326383302 225678487665713646 134203840514823354 194995863897050718)))) (.seq (.seq (.seq (.w4 285636166560585114 146724743768507822 51442041064459818 209384665882895818) (.w4 200629766073814905 271702472390410534 74708810276078 5982170042278766)) (.seq (.w4 157703040821166098 209356611059260890 145597409344032298 194149832910899470) (.w4 186412586673837442 313076330491090106 132655470278289082 194995863897050718))) (.seq (.seq (.w4 51300384363713946 337844804417069650 183314979094727534 1767170868715478) (.w4 6404382501446510 28225260207013906 348827419217171850 194575528332693086)) (.seq (.w4 285631188933608882 340375185534291498 80859405944819386 118262069630928302) (.seq (.w4 67625606658461334 36947961138447238 132085210416878930 287604107742220290) (.w4 137854738617535454 635756154782874 70441743906445346 225679956656852202)))))) (.seq (.seq (.seq (.seq (.w4 186693967164019894 132513779307189518 146441250122043446 132367656121861558) (.w4 187396413286195126 242317238214919598 40747130101108001 212074810639502)) (.seq (.w4 36951856491210154 132085210416878930 231023840707285054 106330434747963990) (.w4 79870597091756190 314481467837585442 129126725188654022 189508721259780838))) (.seq (.seq (.w4 313076330488730802 132513779229986534 146441250122043446 132367656121861558) (.w4 187396413286195126 242317238214919598 257197955450733853 270888430102059158)) (.seq (.w4 219088441514417 130112003411607554 132229954992643339 245661282470137590) (.w4 72554030179880450 198091229706127874 308995858092068146 142075531838300042)))) (.seq (.seq (.seq (.w4 28218714671882986 261560804766843046 242283836306555174 107879178464465282) (.w4 146019591743676342 309132360805717210 194571138919761330 225678487665708754)) (.seq (.w4 186412586673837442 340377711130252474 309165217251528378 106048581771534877) (.w4 105063728429205378 146299537694985114 225254733261901482 7814966043804014))) (.seq (.seq (.w4 15692687379464438 231450648696258570 131382751096545522 204711835836284930) (.w4 193731069159742662 348828252441482418 309130032879439546 194156919573646958)) (.seq (.w4 335418867236148410 236373012009915482 275779104978182258 105344761028089802) (.seq (.w4 284085322777038154 27805251186920682 225676533397390114 340379304448038070) (.w4 309130032879439546 194156919573646958 145598663347082426 183318568575276418))))))) (.seq (.seq (.seq (.seq (.seq (.w4 15551494610950826 193729123432210786 249883377265082498 240209405705396930) (.w4 185566843048756977 336860734088090770 183317281165875774 132651969935511258)) (.seq (.w4 186693967164019894 187814494011331486 236404949444005930 8659425225154237) (.w4 13019757432610470 70379496089010 261850049463386118 295900588653877822))) (.seq (.seq (.w4 193869861186246798 129980504396076426 186694203502304190 285634062159908542) (.w4 45389229596938286 127583925535184570 285634062014025794 204704066277019694)) (.seq (.w4 132655470333722918 21753576826966942 24841814134559862 36105915304312850) (.w4 314478778873355818 313076236006397322 98981931481890946 128994345775991730)))) (.seq (.seq (.seq (.w4 127588834809421354 189227241954414638 132227120303515082 142075647829804070) (.w4 193726280284308522 145597001452921171 66789466862590110 259168087002649986)) (.seq (.w4 309130033083778318 337814686175137466 300132222438936090 36953930963423234) (.w4 340377650743936050 300163790442008250 314481858382725165 106897361824582614))) (.seq (.seq (.w4 118995618798439374 189649458739875042 109990429833105126 95350625597170347) (.w4 79872534078623566 116321684073948694 198097543381327402 308429562431870458)) (.seq (.w4 132791552032839778 228629400736044306 257201842506499278 261843465041151114) (.seq (.w4 492583358498082 15551975661436934 193869861186240934 186693967164021006) (.w4 132655728168346306 193729402879148162 51863299958284627 309552382939268503)))))) (.seq (.seq (.seq (.seq (.w4 15693580732797898 46373017445795066 130117355174298922 129412168729826694) (.w4 44654761060270210 246080913793941514 52144775055875214 71908538782994)) (.seq (.w4 328274639069846726 313076455049470290 309130032882460346 183320552861439674) (.w4 44543421750779306 186553457174840554 4578016703095490 177968002357731922))) (.seq (.seq (.w4 70449582109138475 187817470405053674 261850251205087274 131379306520847082) (.w4 193867240982250738 186412586673838350 348828252558660794 309130032879439546)) (.seq (.w4 178530956630364022 193729600425759682 142042221327490602 343051637302302414) (.seq (.w4 348828252375418834 189508716928505954 193732039836767450 92403358018670266) (.w4 141092100460448074 69878742097140702 105346217030913498 217372703708874634))))) (.seq (.seq (.seq (.w4 216816501168082146 319126719596531254 128845945856140046 28224616231927826) (.w4 340377711163548394 308429562535546462 133777685162563062 187819961557259450)) (.seq (.w4 216845333370575118 27095975860967565 116321684071458326 225676645148727314) (.w4 340379313035089162 109992079071448762 339219148959715370 319273302475214346))) (.seq (.seq (.w4 186693971406035214 319304088864230454 203436058795250805 319272589464770702) (.w4 211108404855490 45394456635579630 145742385916874430 178530935099170346)) (.seq (.w4 204706926973747518 309139447507654026 204422355349182139 128011145996865358) (.seq (.w4 144186418255040574 337840682412614378 340377582092099922 211868606857970) (.w4 190415034 0 0 0))))))))
def a6 : List (Nat × Nat) := [(1924,282277532961208318074990739461),(1858,45363069694335954792167831787221925900),(2196,662081377327636497),(1706,13428817557968766566135725649747161900582260842500),(2132,2230274624828136378383640563141480750835179531),(357,871577492114929052036962582560),(1348,386141887368852745792164316209553048271583371960918027),(2400,226004606085464617281361199077063394921780655060934667),(2268,1851422997356365875294609469225474885272941751770657579019),(1454,45197808702596699269344782484158685195),(1452,2357895775957889648411080910300541458473950151762985994595786609108919209684251233712538381219149704744542219)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 493841791522481 193867297050788034 145742385951741018 219620990406296846) (.w4 145598663624692914 309140538290280802 132650995007558922 78321000715450)) (.seq (.w4 204465940553597110 139267370451671473 313076240300971406 204426650281614271) (.w4 145742386060791406 259168486625314062 6544295356204318 193731069229203638))) (.seq (.seq (.w4 4578016703095490 36103629498589778 127579394600412538 37510477120611158) (.w4 308856945888134194 313076463580021174 178103431223649738 133638961850682990)) (.seq (.w4 180360724347686954 181341535974003614 124772443387565754 47646273510770570) (.w4 146298146125450466 28226561699546114 186412586680787690 340377711130252558)))) (.seq (.seq (.seq (.w4 50596589540282042 184581659246141366 42016052461114374 237080937434682402) (.w4 70443113904802622 231027822271301007 40716958972841614 144189926983664518)) (.seq (.w4 283097488746679090 295900597315766818 340377165501109634 343054329279254202) (.w4 132090020654817162 50040816569356350 137858608406397718 116321684073941214))) (.seq (.seq (.w4 70564203267486 180360823063649214 193869942553382954 186693967164021006) (.w4 176705350649325002 130962479955121186 42012070982915014 133636157481878818)) (.seq (.w4 98731061336644543 37370203609828946 204571536561213102 15833828606811910) (.seq (.w4 44825085462642858 249887319966154754 193729123542835126 313076240294155446) (.w4 4577917717522106 178109538583781970 335592940336287342 286753356247927538)))))) (.seq (.seq (.seq (.seq (.w4 89448709104140954 50316171122249790 9081903902164418 131382480525263074) (.w4 6130608414986154 296745477598937258 70383782528466 45534794752787706)) (.seq (.w4 1900718682214446 348823558048255602 129412168866402022 43141574534168706) (.w4 178107288171381058 23856106071563199 184864324118708946 221176236596330514))) (.seq (.seq (.w4 37788876784603202 145737605795488490 228634266805801002 15552852080656810) (.w4 130115774619516934 340383169922536842 309130032882460346 11330684388971422)) (.seq (.w4 118825251498038970 283940616791328642 186554427879530486 134198982789108914) (.w4 127584445348908286 295868154198697418 90709616976265242 37789160366477378)))) (.seq (.seq (.seq (.w4 143630451890394806 7956111359414318 14995519725442718 8233617704165126) (.w4 194153281624801466 4578016703092098 130956578699682386 316454935284257734)) (.seq (.w4 36948059741031830 132650994920522802 219310942018933958 187256938550070126) (.w4 90144575546753703 234827201728809906 286762229712625542 225682997333131942))) (.seq (.seq (.w4 189649463006664066 178107287985000030 124766792153896154 134196736549783434) (.w4 340377522033726730 226239881905147578 134479130501650490 314488051891636054)) (.seq (.w4 193874641237509846 33566236891354506 16114466100020874 217371123202722866) (.seq (.w4 186412586625076450 44265992707838018 44831867351138434 221177490622709774) (.w4 130115804768570934 146306053164574394 178107369851134838 1907581936927094))))))) (.seq (.seq (.seq (.seq (.seq (.w4 204703993304776710 131663074245449090 66079465620441994 252700265697971530) (.w4 283803847690491390 318280886078344850 225678483370746602 132374253166204090)) (.seq (.w4 219343844631450842 217371123178344450 134199107305540834 132655470326912266) (.w4 283836326281942218 131097831577427789 183321013515132802 145598435827846194))) (.seq (.seq (.w4 58900638396908778 492604831630586 279434766328332726 319408194560137358) (.w4 340377586409086902 309130032882460346 11330684388971422 249883660610899594)) (.seq (.w4 22729505950602626 204705444919444650 296755016791656075 48906279356925394) (.w4 58903086357750866 139262512834216310 348823777077042110 181340393452801722)))) (.seq (.seq (.seq (.w4 146409799240451274 146157838140515722 46940378374677378 50324142590070470) (.w4 338829886450503742 257061272644030506 2603727409578210 1627008787617470)) (.seq (.w4 1901418536960450 70375187088850 203727498087302394 193869861042455822) (.w4 189649458718381454 309130032882460346 204703022597870626 61161035638217662))) (.seq (.seq (.w4 50461628787396670 15551494682902534 204563067041023874 319273302537348522) (.w4 107878641366533062 139269341967613970 204843493760630942 186554427975863922)) (.seq (.w4 132655470329926842 11334902165864578 193733869589960378 146264728129179350) (.seq (.w4 139263681379509778 37789156060763522 336857774890722163 319272739898595470) (.w4 184581685023804970 37510941015610502 204566382636106802 45106848414637830)))))) (.seq (.seq (.seq (.seq (.w4 492978516853926 2462972618276886 285630024711085554 11336993716768470) (.w4 130118055183320266 189508721230027022 340383169915983026 309130032882460346)) (.seq (.w4 28228338809934750 183314918652322538 279439787165029510 56788953103145314) (.w4 774071241475238 269723471596945410 313076235946754094 132655470278289082))) (.seq (.seq (.w4 187397358364459138 133636157481883322 45141895175017506 187393110358953929) (.w4 231023801991069851 128004106565393402 31740677047424186 132085210294060166)) (.seq (.w4 132373656089331934 100000107185278842 77336703883609802 189508721356246734) (.seq (.w4 189649540316206258 241442597242376058 77900289412894014 90426222259545230) (.w4 44825064172359626 15832973882885458 41447355937128890 139410079320965890))))) (.seq (.seq (.seq (.w4 204843493760630942 43136385967787606 186695165464219250 4578016703096266) (.w4 285632979821601362 315429273511597442 123221793624099174 142217313089555190)) (.seq (.w4 327431829111509074 44828972412902158 15832973882891538 27093003756831162) (.w4 139410079320965274 2603727452176542 225678487606335166 186693967164019894))) (.seq (.seq (.w4 340383169918735618 309130032882460346 193733869547885774 1583467510959830) (.w4 211288770418070 14847807183454390 313076235946761714 5744486550408798)) (.seq (.w4 187538400778200029 147143052032648283 187396452143402402 323213484039966454) (.seq (.w4 90424010224899654 189508721234612170 189649540316206258 5568564689970874) (.w4 219057920013304578 175024968910 0 0))))))))
def a7 : List (Nat × Nat) := [(1571,5192923316647269566738695564288031),(169,8965456470706011447803065886375994),(1454,495220447944236398352426737675),(38,40047557412885599555178846024383062027),(320,37387519177940330655209561731773898763),(39,37387519177936702512646619842773884939),(2326,41875773331452060373614950248390828179),(872,2341841778159881573071121449282853139398266456600497102910),(40,99152949624653107599442477081885577654367682115531188131061702667)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 133636157221183413 5739100974159546 68472191952165433 321236944382003074) (.w4 128007551137418046 200595909739482874 64391513410315234 189508721186637646)) (.seq (.w4 189649540316206258 133781218735396046 114219014024531974 78186437318215562) (.w4 27799994313805906 313076240330719394 65373940165977786 5424112254648338))) (.seq (.seq (.w4 204706755064700854 240133514649740746 5418567377682726 187397358200104394) (.w4 133636157481883322 335739127947429122 24143980538828358 119140737205863958)) (.seq (.w4 114353115624966902 43286413655347282 203440379653721818 45115962148594542) (.w4 25403943479608866 225678483394199570 186693967164019894 348827419220055298)))) (.seq (.seq (.seq (.w4 187396014068797158 133636157481883322 63403596829524126 5560507539987882) (.w4 348827419217171846 5603749062053562 2752535077389553 313076236006136162)) (.seq (.w4 309130032882460346 95634333922788611 251994903281994674 39625112856238574) (.w4 50313894760746754 14992577679918538 43141492655723794 130112282619872490))) (.seq (.seq (.w4 326868308137940154 296746594119516530 300408479182427522 70564170763926) (.w4 45110838268730566 348824112093135006 4583522649842258 11329416297418334)) (.seq (.w4 211164458452170 183320132911305686 45528717394256970 187392135438340166) (.seq (.w4 178705474133759674 82404456163513961 251993687765093294 91414721850051814) (.w4 247212834051820326 221735406970801922 147010913054295962 193732039836371750)))))) (.seq (.seq (.seq (.seq (.w4 146582142445753530 194153616640904790 328522734884951246 147004797107899646) (.w4 307582934034220058 132223113109378750 261842580529152426 44544783011741710)) (.seq (.w4 178249460281050346 71968785891402 45538552785867866 130111977677721670) (.w4 132655728168346306 204708395849678978 114497349380112543 98870157955108150))) (.seq (.seq (.w4 142221354663224922 37789160266600534 189508738403208878 189227267721598130) (.w4 114456140190258446 322643709496067994 225678685257928086 189508738403210626)) (.seq (.w4 189227267721598130 187396014068798734 72558591318463447 90427489236093442) (.w4 178674992755841510 186412496426962174 4577917717521866 113511992553868946)))) (.seq (.seq (.seq (.w4 133350834012228706 223004754489969982 286761113229796670 204712231144199350) (.w4 212568670671814 44826240850788794 178525957112528910 178816413175975538)) (.seq (.w4 340377521864376478 35967032426860218 322931764265550626 147149524675273678) (.w4 186412586673837014 176701704274777274 1900426391786438 45533050705870854))) (.seq (.seq (.w4 15832982514107626 340377612096438694 130117256330942734 5564587833894586) (.w4 204708395566042810 134477601551061975 137997494728985206 116605319102923298)) (.seq (.w4 251996831826250274 94649592426335414 99010895443463090 130681451944676090) (.seq (.w4 295901357580428010 142216080562922350 189508738403210198 187256934294688946) (.w4 195981047962735874 128001568151770054 44826240850792518 45106818151677966))))))) (.seq (.seq (.seq (.seq (.seq (.w4 178531416211394186 178816413175975538 204708395566039198 143311401176081866) (.w4 79871438906786806 330104166284468734 915379956289362 118997147819511726)) (.seq (.w4 116188634323159138 295901357580428010 27806264964088438 186553242564759498) (.w4 186975450727781642 196684735404512514 53554653901821406 26951437340442630))) (.seq (.seq (.w4 128001215958156426 44826240850792518 45106818151677966 178531416211394186) (.w4 178816413175975538 132655470327824514 139401579842666523 102959070137090850)) (.seq (.w4 186553453024322510 189227250541466890 146582142445753614 255375372077601998) (.w4 133356207144770106 106330692282027162 67626452667927726 118856448933037962)))) (.seq (.seq (.seq (.w4 116185602142833974 19219418449257386 146582000561225754 13160323149530382) (.w4 211121264984118 14848279630119350 193732039822345474 348828252440958134)) (.seq (.w4 176705350530043578 178529500636452046 178701595656262618 243693259764735065) (.w4 89019946849733838 72553806898857866 305618218609347074 147145113655119102))) (.seq (.seq (.w4 65796685153767494 184723586441873258 781329928881926 90429370390609926) (.w4 314488154799014346 21463147758813606 225678483311363098 186693967161267586)) (.seq (.w4 132655470278288066 176705350530043486 147000476404616842 131243955095802838) (.seq (.w4 294775783962877019 42015644444202034 216700599997594 23153264616612694) (.w4 219058065981899174 340383169922535026 176705350530043578 131102689288852434)))))) (.seq (.seq (.seq (.seq (.w4 44826666330267835 45538552585720826 954026377942406 21745043929896053) (.w4 194153286091473698 31314680963244738 194153286005752386 130680150560937346)) (.seq (.w4 348821869971571422 36522603391717050 27804684142969990 255377167380090546) (.w4 1337214469345226 5418846435475470 27093231426545186 219057919971099346))) (.seq (.seq (.w4 178670727561285702 4578016695225970 178531751183196754 178701595656262618) (.w4 200624019218572385 50314307146420306 9081908090179574 14992577655406818)) (.seq (.w4 15837277562019590 309561273250815250 52433770351099918 44544783017509690) (.w4 259169435744272386 328274664839652426 186553452958651350 189227250541466890)))) (.seq (.seq (.seq (.w4 134203840514823438 4577917717521866 130962480119095890 5564566237680594) (.w4 165721444203926487 165301254731403886 164738321957327486 164034643104830834)) (.seq (.w4 163471714625720982 162768048658125486 162205120179016382 161501454211420882) (.w4 160938530027279082 160375605843006210 159671939875803930 80999705359356714))) (.seq (.seq (.w4 167972608432738738 37793322208661930 170511883323117234 28786114453115330) (.w4 98729553622797266 132223112983544066 14990623543854602 233976261342600966)) (.seq (.w4 15836457147639454 50456054151578434 274231065547834170 243696558499634438) (.seq (.w4 297167208809955342 21749596448162426 168956714169470682 268462031281790150) (.w4 45394817428689622 160657295585776626 130961681247179718 5210270))))))))
def a8 : List (Nat × Nat) := [(2282,626470505960974353420011151507),(320,42041744306569901915369477125859434527),(2440,481889681098829242592147628033966927388683),(183,16071231917225035685039770636175828688164132354550591712755723),(39,16995589526550958599092718485034383755920252551846731388850456165567419585500636051174150868948422832067528969842484477482650636075258369565731700747)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 196827388276839225 187397968136574402 158264144084145850 176701803029795214) (.w4 186553242564759154 189649540316730566 193871673541338810 161924405433799050)) (.seq (.w4 340377711130252474 174172075739647582 198234097598141282 132650995007558518) (.w4 36099928331163139 264807181445174418 131381205017893146 287881249080283054))) (.seq (.seq (.w4 67908039385751198 147145530277832282 37366956399071222 225678483311365806) (.w4 313076231704352130 129412168866402022 180219776400294018 179797860255338122)) (.seq (.w4 45147474481975682 24981589263980849 6544295356203650 264806614681845942) (.w4 130961646886000010 314481665389925523 134902537035383586 132655728168346306)))) (.seq (.seq (.seq (.w4 186694061650548294 142221006740198670 194152177864479950 192741380029055619) (.w4 323213484039671878 313076455079089546 180218402170545610 179798264032335058)) (.seq (.w4 189649463009416374 88775889705309362 146587949043753913 314478779121337614) (.w4 139401171695110618 46515730858319250 340383169922662850 4577917717522106))) (.seq (.seq (.w4 45110705250050642 198233565026784838 186694061650548110 187397740502258958) (.w4 230177023366956291 45106380056625806 198233564863603394 348361845784253838)) (.seq (.w4 100003612913896506 113367459336490874 68195162170788598 73858448038114) (.seq (.w4 6408029155566314 295901958813581918 27796798809382246 194012544202114306) (.w4 187116183927986446 187256925704492298 340383169918735618 4577917717522106)))))) (.seq (.seq (.seq (.seq (.w4 179797555345302098 194153414794482686 40428221315354250 147143597494832802) (.w4 143770106813286698 337984714053587026 68189376971482026 28503814730222782)) (.seq (.w4 310540757823195658 314482258008810078 9640915274898190 133771641979732150) (.w4 36953016314429442 197108571374028034 313076240300972302 309130032882460106))) (.seq (.seq (.w4 179797559640396718 194153414794482686 70449580872928946 132790267831585846) (.w4 309561582591216138 219630447815235734 21603876630888818 308858754034634458)) (.seq (.w4 186412586710271002 132655470444876986 177268300483464798 145598663505154994) (.w4 157701842703287554 214238345130612226 119700448713181198 132789902834211218)))) (.seq (.seq (.seq (.w4 54121563690439798 633342320248062 90424542812111498 194016224823151850) (.w4 186412586673838350 134203840514823354 180219849373197770 179796584692518538)) (.seq (.w4 193729488671412610 146157898340270719 267622841856757826 139264114948640218) (.w4 132083230218717066 224271821477190798 214647552279838 6548757962752002))) (.seq (.seq (.w4 185284955763835062 28226072196882650 194012544036179598 348827419217040650) (.w4 129412168866402022 177405013871100034 179796584639566846 144191481912037762)) (.seq (.w4 22484190482203278 237074388735953877 109988497048668326 224132299268493174) (.seq (.w4 314477919985796382 45529228176461870 268887052759404222 144186241893205034) (.w4 193867266882077326 340383169922536842 4577917717522106 179797555345302098))))))) (.seq (.seq (.seq (.seq (.seq (.w4 194153414794482686 27093587865011459 27796798743978202 327992965684101250) (.w4 193729596000505798 90427582574988986 201049646198760418 56369480833897678)) (.seq (.w4 348823652530987754 179796189697609446 323310916457141250 142219718377147798) (.w4 187398101293404230 323389951423485114 95213293981998193 119701440864789894))) (.seq (.seq (.w4 340802530584234206 139264209521020470 145597332033310662 186412586680523022) (.w4 340835060748195002 28218616010056677 56369365037950422 266351286663450334)) (.seq (.w4 4577917715153318 179797563935498834 348823274565214426 340768773104275130) (.w4 132083230310343654 28218616076632754 348826895177944718 146262176853462714)))) (.seq (.seq (.seq (.w4 90432707533150466 142078963583094354 193732039836766210 340379330215220422) (.w4 179797559640395450 117025302737489491 147143627604822538 187398101332856778)) (.seq (.w4 37788756798148178 133779111030490150 257203384533716670 56928621374014698) (.w4 54959962752484038 15412110080017902 70375187087370 6403755442503870))) (.seq (.seq (.w4 225678483370741362 186693967161267586 129418508212704526 177686497437745282) (.w4 295906069140411382 157701765378671874 132655728032159234 201334969634685115)) (.seq (.w4 257203384480501466 194012544058197486 180077664674325186 189508721236448258) (.seq (.w4 189227241954546874 6725933985370194 147142197335497305 133774519899460726) (.w4 348828252558661002 187397465618190010 100003496811341111 123222433774899286)))))) (.seq (.seq (.seq (.seq (.w4 114351290292309306 70766340807438 84663441300193470 187398088357515210) (.w4 186553453047649674 189227250541466890 348828252558660878 214247484807646906)) (.seq (.w4 119700448713181198 134198884004731282 327996861143426506 283941789165879950) (.w4 84660138537979610 145738005136346346 314487759783137282 309556115015798462))) (.seq (.seq (.w4 225672762508122262 186412586673837442 340383169918735546 295906056092061278) (.w4 157701765378671874 132655728032159234 70449582109130939 139265476469787702)) (.seq (.w4 193732039836766254 340379313035089162 65796009835859642 221593728910560930) (.seq (.w4 119136854463023402 68189376976850934 114352690658878854 114775895094661038) (.w4 187397976778806874 132795417668031970 310541277434544930 40891264992485982))))) (.seq (.seq (.seq (.w4 133771178111730034 36953016314429442 132364984610783418 189649463013349646) (.w4 132655728168346306 177268300483464798 180079103336715186 45147474481975682)) (.seq (.w4 194008017424294433 327042786897240770 327008001806766149 157701842564883570) (.w4 4579880574850562 142363337714734595 68195823692221754 75656186210486154))) (.seq (.seq (.w4 145743206341347426 16265198046220118 130253054442537446 186553453047649794) (.w4 348828252558660794 198273370736758458 17240864467783769 132223825968660971)) (.seq (.w4 275781836581441530 119700448713181198 186550128757640438 186271741954561202) (.seq (.w4 65799291196248018 221597981052048934 243690450811686202 314482266591274098) (.w4 133638962075206422 15570314 0 0))))))))
def a9 : List (Nat × Nat) := [(2102,18278487413347693269541380964644651016),(47,46953550266766540676001053850135163899034963533829),(1522,39216911627318784303000725202756829230),(2291,38884138113135563663335222615393009692),(2323,363988829514784970015363940357),(1408,662091822688100369),(122,5423860711212389228561),(2332,1900470337369780883718830276391605958619507905854578147353),(118,1422133781746044987199492976782248145340387206540614777935270909219431690432261988446666467008731907392364550)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 313076240330719705 6404940967650762 493528290885634 44684163308651770) (.w4 194154591615523170 193729608924205130 141515554016798394 81419096189207003)) (.seq (.w4 133350284256153474 56513538499218610 222158242203247730 263813270501663466) (.w4 186695165464088242 129418508046115522 43841031316509790 44543421559932194))) (.seq (.seq (.w4 44402679772414134 19774985061466994 157703332918132746 187396443429345866) (.w4 132655728031764534 147286100275826278 96339321610273242 50316862618799002)) (.seq (.w4 326448681064008626 199498419938070062 328843752506200078 134198892594663054) (.w4 65233425767802314 141515553934999566 44688591417053274 296745189623798266)))) (.seq (.seq (.seq (.w4 44402679726145666 194154591615523170 146720216860927674 17244291681948878) (.w4 198232723333649794 247101355090945155 65938702397411433 67914387449645986)) (.seq (.w4 128151484282899214 144610876924039278 314487884468654034 147283145351439490) (.w4 233980083874496986 6404082130026666 211108381787358 2745766191367406))) (.seq (.seq (.w4 157700833245337954 198233208597583054 130115757211198034 340379308746937742) (.w4 147818982238135994 65938702441712290 64531349022114894 251996561114469898)) (.seq (.w4 91835122023598862 186131004323074086 199496543127242539 346286662530799115) (.seq (.w4 90992844382086746 64565292322721746 64532654621399253 186547637718814734) (.w4 1909390115808714 65233185210041566 634145520549902 348819168452478206)))))) (.seq (.seq (.seq (.seq (.w4 187396443290666414 4859491535360054 64569247910924674 51158607507822949) (.w4 3026124446931159 228769244779578682 139682461860955542 330528818388476798)) (.seq (.w4 181486907672825966 13164961960890158 47359524188914978 15834322502223314) (.w4 42715178524803086 146720212490069690 132650994933372110 194154591615516810))) (.seq (.seq (.w4 43528607768060650 193277843691210114 105345581381130878 198514103767869002) (.w4 101262759915622438 116180521374519170 314480711775227642 43841464997709610)) (.seq (.w4 44544783011741710 4856746912974058 195982963488395338 236794996893095122) (.w4 194152963847295030 186694061657233678 134203840399873282 51167511036372426)))) (.seq (.seq (.seq (.w4 344880786804344619 208364310454012458 114351290311313674 186694190536006414) (.w4 130256593796533990 139270046342879011 129691646489597730 7959512975738174)) (.seq (.w4 279434740834960842 134765742324911734 268606565538531530 11330851912353098) (.w4 47921370350296206 67342894620935458 44544783052244434 44266022766182402))) (.seq (.seq (.w4 4856747180753038 132509823559471490 194153281624806390 348827419220055426) (.w4 51162125340839654 40885465818695466 5143332888444930 91692494577930154)) (.seq (.w4 343052096901941786 133776577081189938 186412586710275466 187824823578203322) (.seq (.w4 137856345107276522 80013688408312026 340377156888503070 145595072847482554) (.w4 291019375622819618 70839103332997 5137895467451530 66221324172074374))))))) (.seq (.seq (.seq (.seq (.seq (.w4 146441366070430254 225679265194649110 313076240294155530 130258277154367162) (.w4 145040287598448462 116041355830954210 70161003175552458 309135805321908266)) (.seq (.w4 71615629467726 146439377658774654 144189927269532550 132085193079854418) (.w4 77479245287459798 337708483469444994 80011695364050766 70161003346595446))) (.seq (.seq (.w4 313076240294287630 108017991602874042 146300160633802530 340383839937433642) (.w4 352145756884666 233131887845900554 220327087118558650 32305509307715650)) (.seq (.w4 146159444450673974 91699456840376198 308148663015905010 189647736376854774) (.w4 136307553907183334 16547042368234066 81137410516913842 186557893896637746)))) (.seq (.seq (.seq (.w4 157696504088695994 193729402715841938 72274625469417258 95071865007048594) (.w4 191057138463082402 106225667519354034 266736417697107969 120965750425980442)) (.seq (.w4 43145637329701418 47929105841462578 189649681888511266 340376912099746498) (.w4 67627990379204470 225678260025632170 105766294912570754 189508716932568530))) (.seq (.seq (.w4 116749225451032250 36947926638202882 339529644055530442 115342512817897914) (.w4 157698428028387622 133776980918733758 189508953099015478 64529699923104946)) (.seq (.w4 340377157075799842 193729402606653114 336859054722817439 43145202733646898) (.seq (.w4 106225667523413226 103375681786682797 218360554793668550 134758024282704670) (.w4 66223158051675278 103937875821400130 67909052978236146 253120004313386302)))))) (.seq (.seq (.seq (.seq (.w4 314480063151413170 53271138894682138 46232872687699194 211121265639798) (.w4 233132124069233098 193869860911251750 187256938596603274 51162172593349314)) (.seq (.w4 309134052948903722 132367857683729634 219631130767070710 187819867068243358) (.w4 340380502743912490 300792823886712506 314482288097433702 69878432926212946))) (.seq (.seq (.w4 132083230218849010 119697609719090098 253123401645231414 108020117737776662) (.w4 219625100765629666 145598663511053498 144189605036889354 198655299627488642)) (.seq (.w4 23966620934933018 126876991381373950 134761808186906126 46373013211121446) (.seq (.w4 310687456859462958 231161326783234754 193869861043111770 309134052895958714) (.w4 186694980913529302 189507471389037746 177403652395571470 338408786326524854))))) (.seq (.seq (.seq (.w4 231206063330889590 295487833647415665 338408786337666438 102958390446236354) (.w4 146440133450468890 10631858813607934 300693639233740082 193866360551310670)) (.seq (.w4 51167631348536506 336855683325038370 262023931091559882 142077206846310885) (.w4 88916820411351186 135041496398892545 126320797201406378 105344073849703522))) (.seq (.seq (.w4 130118836809960754 136307553984517390 308436593217184338 266774611658479098) (.w4 145598663511053498 144189605036889354 194148990978171490 231202421078298486)) (.seq (.w4 314478074516150977 231164101405249478 257199179456512766 261982836733059710) (.seq (.w4 180083943887933442 266774611523604866 189509915231327622 340383169915983026) (.w4 248489658 0 0 0))))))))
def a10 : List (Nat × Nat) := [(1755,6734265105730893907540413985955857),(2196,80819406495761),(1410,115461787237160967433887775),(1589,871547570167853395591941333023),(2348,6734265100592959174178239993323531),(458,8264803437395531391007),(2380,67705269799676589801840671),(2399,554657589683770831079796760607),(859,1094415467957237317992710733882),(2393,5132046386645653612994206617821215),(754,32156805301854601812410953276417364990048252051467),(1411,411101146290786880392042784426575022866446),(2200,2981796491385118623007739987861509),(631,71450832482157436756361215112753963023),(1895,852702118358235531806834970959865706215350220005615673247121879064605)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136306226838183325 16541098200343122 317828575443095414 7815236436822250) (.w4 194153286047570222 136308305803682498 193729488625672786 21330777127297867)) (.seq (.w4 15700500207177354 492591965209342 10633529466881318 193870226015199858) (.w4 67908511796237706 105204311550272118 119700448713181662 91834507658599942))) (.seq (.seq (.w4 340383049609973786 308431894619428346 132651969931449562 180079034617107642) (.w4 313076454998615442 246642450499150667 131804864772512938 256215786638869582)) (.seq (.w4 180083316629118574 16542571364291510 105204311550267254 105344761043290770) (.w4 108019933132295498 309134052983376434 186413505807459786 225678345926156862)))) (.seq (.seq (.seq (.w4 317896499220256130 43278094076943633 2885571948904890 282116114689098830) (.w4 187114461587901262 16538216393938122 119700448717900290 132655470253907462)) (.seq (.w4 10353639470206754 70302372094060027 194437114710268166 46233087452711882) (.w4 493468168814646 15551975647150086 142083468865116386 317860429971006970))) (.seq (.seq (.w4 119700448713181662 308432908211527174 186554427975865738 51162172593345722) (.w4 139260249486857434 67908846837631538 309134053024801398 340377526470382770)) (.seq (.w4 338583260797931546 97745812941642461 338554381371508610 186554427917929230) (.seq (.w4 134198909774664902 67908846841564158 136310040780677750 132655470441207170) (.w4 292532465892562098 142077726774462354 133779652260865426 91834507830826254)))))) (.seq (.seq (.seq (.seq (.w4 310398602990521914 193729312573427754 186410851650314834 340233949904150411) (.w4 296463521660862834 142080840344475874 87614783949051274 145602404317202822)) (.seq (.w4 340383049609975050 144185876968705722 226347412715802486 204140124436759526) (.w4 309983335510638594 189649682043970962 132655470253908674 104471861480718806))) (.seq (.seq (.w4 253822880175032774 34977387010793034 87611889143981570 119277111067086850) (.w4 105344279989259182 186694980851666250 128148370304079026 145033050627843530)) (.seq (.w4 51977766337318974 88032731643447122 253828678380884026 80294944307744742) (.w4 186829413124999102 116041355711288522 93241092268165682 314486965172242382)))) (.seq (.seq (.seq (.w4 189512500684065210 136309946279863754 140390112561042818 70839284474006) (.w4 133351426972781146 70304605377208554 157696504155546346 126320797312295530)) (.seq (.w4 67626495675272290 270430736855141298 284085322793031162 106900454083985706) (.w4 310398602970991566 266772335226850874 116048365052690902 136308722265558014))) (.seq (.seq (.w4 225678487606333482 186412586673837442 340383169918735546 51167511036372666) (.w4 211573936529934122 34555058691180338 145177331477709850 326310434822229762)) (.seq (.w4 314480711838797030 340377711163548354 119143717962977062 191195367655148810) (.seq (.w4 225678260026545602 284755265622709634 193731077775360138 310432035206403254) (.w4 226385267363742065 35123476062741906 16546209213126022 327570933607268650))))))) (.seq (.seq (.seq (.seq (.seq (.w4 292951324883619786 130112278526107798 4865040462450362 266771991859106178) (.w4 51162563125911758 335035896978411386 292986191582660394 335456524546286089)) (.seq (.w4 147144843009922398 124773681503347186 67908520409369678 100564625679649714) (.w4 189227250487206970 136447789128291598 340383212799992402 295486498037108410))) (.seq (.seq (.w4 187396451968287190 51160046571693438 306640742728663410 72559987178939445) (.w4 118996761250695234 127025524051090426 301536788403130454 215047030899642)) (.seq (.w4 14849297537106274 306601048675263806 10490640330329714 116188230660065834) (.w4 4859491671941866 266771991859106178 51162563125911758 335035896978411386)))) (.seq (.seq (.seq (.w4 13024142871824170 301081613285130242 293509464398037914 282394260898385998) (.w4 93529959038002854 141233284410837106 326309811983289654 34977696248565306)) (.seq (.w4 4864383445697494 116182879318905218 295487954154883626 194010881878327594) (.w4 187256925704885646 340383169918735618 147002275877293754 335035896978411302))) (.seq (.seq (.w4 43146611444392530 131240828331954262 129275666211218842 72553360267611822) (.w4 105203542502213746 80012335413791666 145180475342261818 186693971463310962)) (.seq (.w4 136449043284173506 314868067478344910 64955163387036602 66218867379346414) (.seq (.w4 348827419224248062 90996687488388794 291682286544161222 74383166475013770) (.w4 67626525750666162 119700861009333170 122093329754557750 314487527856344602)))))) (.seq (.seq (.seq (.seq (.w4 189649463009416374 133776701565112102 314939362890812630 344880430079613565) (.w4 340376409637460986 184438283529193414 77642326807682 32301132868688878)) (.seq (.w4 127020065176094006 137995712355962418 314903220734986458 36953827916710214) (.w4 193731073454705498 64529699956400834 144335311880130342 132655470260981466))) (.seq (.seq (.w4 335035896978411602 128144698165201755 205551532072569394 186692253311369710) (.w4 88602530983679182 100705140041386902 319688007384631522 187402353297264670)) (.seq (.w4 104395667744689062 260866725044618377 320111907872900954 346292873025096958) (.seq (.w4 313076235946761002 314901691540645562 340383049657552678 114351290311313414) (.w4 186694001529787706 132367655985289486 41273969213768730 32018601125019662))))) (.seq (.seq (.seq (.w4 141230226350480066 131381222161453002 136454605274679762 132655470441206990) (.w4 314478967883894450 137995540622772691 88322726485791950 70023336787773870)) (.seq (.w4 131099764387416894 75368109762349522 87752081062169914 114352690423203714) (.w4 144335311687456058 186553453047647858 195982675638817978 147009740609889014))) (.seq (.seq (.w4 340383840071521486 247635334461361850 73820444340984050 70026738142611458) (.w4 186693971367759078 102284996368733654 88316345290793669 186555007938141730)) (.seq (.w4 119136489450448330 216671441872719278 97752693415284154 320532814532256806) (.seq (.w4 68190326138670346 193732039879232690 340379330215220422 195982675753242298) (.w4 320567874386595494 0 0 0))))))))
def a11 : List (Nat × Nat) := [(2399,67707225258146039058784287),(2205,2981796485944841727248172098756612),(2237,5132046377576754602019219973611551),(227,123317849898955772392996888),(2099,67706708749311975191339039),(726,42041744306569902542675913758020345872),(741,745940989872657749182296488912418948407441),(2277,42041581948253638392643572780271542351)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 177403544964628589 633441342259654 241013762730033158 348827419224116850) (.w4 37506697700904634 184301331195665507 21185804676176878 66225103780781154)) (.seq (.w4 313076467934498902 37506697535366842 132655470238044106 261816850481483558) (.w4 241020750641432330 118995619025587850 5146854840408814 313074552283140042))) (.seq (.seq (.w4 187396130009196218 340377144027587154 255792619845815994 105344164029335566) (.w4 186412496540477002 196686655395271866 184301331195668043 21185804676176878)) (.seq (.w4 147149159585094754 27524703916723738 130116148053738538 340383169922930058) (.w4 187396129839457978 321487724311159378 116744343009299934 122521920267819902)))) (.seq (.seq (.seq (.w4 314487699642584278 225676533396081498 187396130009191810 325635412005823058) (.w4 85079443221980081 187402353354149110 12455489150033287 13018443339211378)) (.seq (.w4 193731073542258690 129136598317106606 80716907622238762 73819293049758974) (.w4 315183677585557506 262973531350180810 13019628813492266 224124924799811590))) (.seq (.seq (.w4 265927824346784070 338408103265763622 130115890458594714 193731077809182086) (.w4 314901691707233462 132655470441205542 325600433598434982 187393935124537550)) (.seq (.w4 326133092410008958 314485719623339606 46240255981198642 339529192804909426) (.seq (.w4 157701846827474942 194012544330437990 340383169915852174 72270957323428434) (.w4 195982787354363794 193732039875040466 179969207847947962 13019495714984965)))))) (.seq (.seq (.seq (.seq (.w4 181340578284240898 147151590660547199 10352462657028178 194153281650500138) (.w4 136449043284169910 300685646067475026 193725309658145406 142216376765711790)) (.seq (.w4 216639021506434254 91693658704258654 270997878798356398 351850177954026) (.w4 180081465446565154 300685646037983274 129695086805852798 5138063194130678))) (.seq (.seq (.w4 193869861039184998 313076231704352142 309134057436546478 325600433598440906) (.w4 187393935124537550 73961035559937330 81420272770680802 191195367655148810)) (.seq (.w4 337705326535057734 132650995007558842 194435409554871291 52998043399165554) (.w4 211125602944338 134758110108256066 318141583110770434 100141842168224698)))) (.seq (.seq (.seq (.w4 119139775093214102 191195367655148278 130121744521175366 186694190536004998) (.w4 64529699956397326 136454605132338386 337705322194477650 131945443656803634)) (.seq (.w4 68190801988657358 282116685724063034 187256938596210958 105345031725978834) (.w4 340376418172869626 324443486497345210 274938489840018174 74382784171673614))) (.seq (.seq (.w4 128151445558856626 131951005457648178 187396451965542606 186551511824278910) (.w4 132655470327174322 41730663842947666 65663012711891402 97746676174229238)) (.seq (.w4 187256938682721486 286650109586247334 310266077385265129 38922890120733286) (.seq (.w4 135182276820012630 345588593033023574 87471190245582078 67626452719569842) (.w4 98448890410896126 338408103270883282 115900351889867222 193869861028832126))))))) (.seq (.seq (.seq (.seq (.seq (.w4 193732039881987466 313076257474286782 91835327925659322 132655470441205542) (.w4 133776701563142290 72417244164033287 67626452724942810 324437254417615610)) (.seq (.w4 74100458792492134 99433477283547111 186833085319554222 64362300185580742) (.w4 46233899220802770 15551984237215766 143765347964486050 132225982108340310))) (.seq (.seq (.w4 313076463639400050 16960428690974394 72556620149328715 67909052980463682) (.w4 99438167427059018 101692952370945002 71144889935799974 186551511604725722)) (.seq (.w4 309134057228801202 142215388872910282 97991507563451598 244674775728589642) (.w4 326166935668860582 72272336069658718 68189376908823286 99296132854254762)))) (.seq (.seq (.seq (.w4 193732039822347942 186693967161791670 91837192068469962 132655470441205542) (.w4 99331201288175762 12462107515224433 139402000496657390 348118118286426594)) (.seq (.w4 72271000529214566 114069815286630454 193731073454705842 91832772546073782) (.w4 132655470441205542 35436381574857790 16115896263837025 48774067412862666))) (.seq (.seq (.w4 338695002928513350 313076330495676018 68470958132135342 205551355978654590) (.w4 16118417424712150 38211308499701466 142215388841840646 186553453047647858)) (.seq (.w4 136447797600523442 132655470441206990 251568610797849351 35255915563132538) (.seq (.w4 202736477584822358 105345645958470350 194149673801942930 134907527956599994) (.w4 309135612048509490 35294007695058378 48208214021834233 61155251245618178)))))) (.seq (.seq (.seq (.seq (.w4 195132675791717738 194153285813609790 16151188300961038 52011137038091733) (.w4 139404513089103250 89300794850216858 66359158256637278 291682282306476758)) (.seq (.w4 95212314751607830 105344073863727618 127726634638576946 38492864990875638) (.w4 348114695005474478 130115890459640810 189649463009416578 196682201322169026))) (.seq (.seq (.w4 309134057228801502 99294303215232458 64538362755092510 38492044805964779) (.w4 11471593705342011 157701851352341786 211117013009466 16116424604718170)) (.seq (.w4 65655213047875366 202742975714492898 68189376950896734 35260575652580522) (.seq (.w4 193732039881987462 340383169918735546 187534264577631930 187396396096361922) (.w4 233660492065088818 313217647851669966 116464032120641154 114351290292309306))))) (.seq (.seq (.seq (.w4 186693988636103994 195982675753243850 51973505644169778 67625795598492846) (.w4 251431442196140110 101826375521868662 186694061650548294 187397740502258958)) (.seq (.w4 345443977062420035 196968117295061706 157696358114692575 134766472469487474) (.w4 139410384386073322 330389034510131110 70864334268729410 119699306266036382))) (.seq (.seq (.w4 187256938596601142 133774090176111298 124909011364809074 225676679492734198) (.w4 189508721236448642 189227241954546874 340383049610103558 184268986750799546)) (.seq (.w4 52434217027569134 348088496824849802 67633865840070210 276204878126451438) (.seq (.w4 116745558511257418 346991385137712858 145173749370787398 189508721230027022) (.w4 189649540316206258 51162125340844738 145216127905892138 0))))))))
def a12 : List (Nat × Nat) := [(2450,42539474539200755125993665969448427536),(1889,5071186779643453171720738741313681),(2207,155185376633514310401319271975394482561038),(1953,5131947339957236007035395149799503),(2380,8264803442343333715999),(502,603014585881994556663260831317247654936592),(505,748655438924156219025585163298044449439760),(114,24427100006030654693721107248227549215),(1440,41875590807106762213173681117144965265),(2212,874024055742450725620613242914),(1031,37222521991233118548659465034165387295)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 309135612056637221 64247593534001183 15694216381661602 46374413310164998) (.w4 40886166900769918 280707090245294710 130116298408010386 313076455049598342)) (.seq (.w4 132365169142343354 157696503940710894 93670132566562190 306177131345419110) (.w4 89723556995599886 102953357593086050 137994037318592090 186834928024358514))) (.seq (.seq (.w4 64533926053483786 131242138332636466 136449043284167194 40007357583398094) (.w4 287882842456663278 32308155127112182 89723556995599886 102953357593088078)) (.seq (.w4 225678483315959386 313076330491352450 195982671407293898 64215343581171378) (.w4 213092709639538 40463443136937994 238340184276540594 311390259486720002)))) (.seq (.seq (.seq (.w4 89301799821575218 191755929804804482 247635159459106526 194012544136452814) (.w4 348827419223856526 17385119288722862 133781206986590058 116751180613487130)) (.seq (.w4 200623886081795530 189649463009416374 241476064570840242 320815414973763573) (.w4 132367703246570058 328664777788558994 36103420221130694 328731705275122694))) (.seq (.seq (.w4 180224384965739361 202169404410762358 147142197564219178 105344099857271298) (.w4 118997199385200522 193869452964076238 348828252558661002 136446964250644154)) (.seq (.w4 145172757216698962 189508721236452658 189227241954546874 214385748351980750) (.seq (.w4 115900364721037618 131379285179310826 20619272581746606 132369326721008766) (.w4 63269388894767891 70375229556206 194012544053347470 27516771279078895)))))) (.seq (.seq (.seq (.seq (.w4 313072172824070930 133775022222026186 74100497683483411 314480007296780842) (.w4 36241005216731002 299037697259017398 256356197760306549 325457995299494214)) (.seq (.w4 121956723998530034 128708068869350450 105344683742924122 67907919106869154) (.w4 75930196505463150 314480222050388074 141234078942175742 20619272680705698))) (.seq (.seq (.w4 298998424043848830 133778350830584874 186975455029565710 64532186734600898) (.w4 196827100692418298 132373041820931550 335030021350818286 186694061650548294)) (.seq (.w4 187397740502258958 216700710460111 193731077666702830 157696671698422547) (.w4 72299338203142 129269163605427950 273246315573743246 239186275719912894)))) (.seq (.seq (.seq (.w4 142219619595521278 37507681082871894 40463249943495730 139404504499161874) (.w4 194151576431436286 340383169916245182 309134057268905390 200623327628693170)) (.seq (.w4 186412590971557046 119137026403931394 114351290318392558 191195359064688734) (.w4 225678260026545602 308116846876104066 320397329785096438 117025998481464766))) (.seq (.seq (.w4 37789160369229770 197113239941222062 186553663414146518 186412590968935690) (.w4 143736336701396226 31318401367869738 211177836099473058 286339823982681634)) (.seq (.w4 132649337015174534 187397981138392246 66783977824785878 327435629244026470) (.seq (.w4 325739612182062171 327432134245816818 134198888210700462 98729605261235406) (.w4 320146361988615482 314484332323996809 131381239575938170 142223038090909870))))))) (.seq (.seq (.seq (.seq (.seq (.w4 129697771256357770 84241417948437134 72272336036105454 73960563116412010) (.w4 114492027751696282 241440996093136042 225678483311367750 186412586673837442)) (.seq (.w4 313076330491090106 64532186742465994 136450975877107450 17385119516529870) (.w4 241480569950504810 40322100075496585 5143702348176894 186551511644707942))) (.seq (.seq (.w4 187396130040779954 73958677682922066 191195367655147526 186694001529786074) (.w4 270184841457244430 211576721972961 130113055710707714 34695907786167686)) (.seq (.w4 143765863431184099 20622064310095790 222298808043766910 130120546347059738) (.w4 196968130102633930 132373041868377894 73959412031358826 68189797814044642)))) (.seq (.seq (.seq (.w4 114069798122228914 36944082591618362 335032959181455854 186694001529784106) (.w4 286369652618107150 131802176208569469 137994084722610042 114069798113976266)) (.seq (.w4 36944082591618362 17383117998719962 225676726683766450 186693979995968898) (.w4 64537572598158530 195982675753248050 274228853873217567 44824896484082978))) (.seq (.seq (.w4 42723983207236850 179512047376072842 189649690646746102 51162125348709058) (.w4 99440692848138959 16541080975248210 210482889022834538 132655728025736390)) (.seq (.w4 193729553051485614 64538362805424158 326903926152434050 145030512240821701) (.seq (.w4 51162125328256918 241439591712755778 181768017516242226 141090476896199755) (.w4 253123229930950598 314480058879511082 36241005043978102 145032019995329530)))))) (.seq (.seq (.seq (.seq (.w4 71178659762070 180079167900288466 225678478938283150 51168722385179834) (.w4 340378058831631578 133780416704351930 185564236095362138 144187401644872842)) (.seq (.w4 241439591712753350 14822918967338290 273673677805522606 85782507891789686) (.w4 133350842751715486 215542257611902262 24850631448005866 177405026468168174))) (.seq (.seq (.w4 307730547865359262 52566802972348310 337418134788834546 185568024267395074) (.w4 60448608878793878 186553457253617398 348827419217827014 136314644951139758)) (.seq (.w4 197953314119033426 186412500725340258 145176502547584218 225674532132297422) (.seq (.w4 126000896266802562 94790583268740626 46939987726897210 273674407729374598) (.w4 193729123631695302 51162125340841158 198094055956484126 52706668320980998))))) (.seq (.seq (.seq (.w4 70662992625674 193867859691504926 135047844308779502 337138352272479371) (.w4 14854898196743254 49752276494001586 134898443983457906 198097427568856866)) (.seq (.w4 186412500725340258 225678345886831834 183319969693372090 15693640848579278) (.w4 70662992625674 17386996368868638 51621386011084650 127299139240004893))) (.seq (.seq (.w4 185002428716354182 197810983127682790 9650832450590202 221467884851258) (.w4 52708227399484706 14848949762591258 46091529797181026 352322625934534)) (.seq (.w4 51163993574147366 136308305795812978 64538362805424158 146412535231878530) (.seq (.w4 273664499542197298 187114461513718126 186692360874296750 189507471389037746) (.w4 48074782 0 0 0))))))))
def a13 : List (Nat × Nat) := [(379,794796195459641291683154853922),(2124,40047537130476298135184008163615023120),(2326,343044673596260547435812542675992314011706),(2274,745940823861204467935574045687714820530234),(1031,67707262151619341862928415),(1715,44432636070319738694770719),(1317,554641570162102181401272246286),(366,288946622313692909868696848659390460834154973887881380210866033244088765245729660810188702846701396901896)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 185425689124996537 177545755531613086 241440755648897578 15693636553483570) (.w4 64535987506839562 294881797671949702 22032308451607398 271559797944290962)) (.seq (.w4 51581348226081378 130115847417431914 313076253186266506 132655470278289082) (.w4 176701575297180242 241440755648897578 19915761204143410 15693649438769918))) (.seq (.seq (.w4 46373013161575358 51621390231870606 230320896285279765 68189402720706402) (.w4 256216933408639626 64391436080448594 91835495518111562 348823798434041882)) (.seq (.w4 340376912022408934 133777685266108194 145598663511053498 335032959181460746) (.w4 185425689095248142 65092507851490846 64535987506839562 273527557463053702)))) (.seq (.seq (.seq (.w4 38922894293667782 146444849497048134 123078569481279470 94788770792540914) (.w4 189649480187054722 340376912100396774 197953314236206882 186412500725340258)) (.seq (.w4 193732039877661914 291686614991998650 67628119207513606 241298055290750858) (.w4 193732039837552174 340377711015302410 38780996180872890 65661956213121194))) (.seq (.seq (.w4 313074513768419070 108020139086522042 197815973906032074 133777685162694138) (.w4 145598663511053498 335032959181460746 132650995007555370 91553805976116667)) (.seq (.w4 342913021509045482 267757497575999338 51581640421872798 25263747166045658) (.seq (.w4 46515155093618698 307730367506879418 108017583858193798 183320012605433290) (.w4 186412500725340258 145176502547584218 225674532132297422 300792772290221442)))))) (.seq (.seq (.seq (.seq (.w4 69878432926211174 253119587799341278 213430542217317706 143204794725245674) (.w4 34692896867290846 219741547594746 17383117822297558 51162172442218098)) (.seq (.w4 309134053165304830 186694980784166390 189507471389037746 64538362805424158) (.w4 180077664537745678 315295794562798642 67908206909137014 116326112187583798))) (.seq (.seq (.w4 197953314048903118 54928456250886706 62981698987558706 185149763087696490) (.w4 282957146526910282 182049492579714254 348823789917246462 136314644951142138)) (.seq (.w4 198094055915856466 186412500725340258 145176502547584218 225674532132297422) (.w4 54924728025814402 180361596094318386 348823777091981698 213187704805723834)))) (.seq (.seq (.seq (.w4 296186079639575665 63122754532738854 54959670682517518 133777685025859258) (.w4 189508759877915834 135041668264040718 123365966207485770 101832199330663162)) (.seq (.w4 130956892324433922 314487356110216262 91838575045709566 108020139363733106) (.w4 197815973906032074 133777685162694138 145598663511053498 335032959181460746))) (.seq (.seq (.w4 132650995007555370 185423562954048710 267334877169099351 142082322194566022) (.w4 224696121153357706 100001710243122486 314481467721189930 494722518024758)) (.seq (.w4 65236075781623810 259318303435063622 37797720300259110 194012544136449790) (.seq (.w4 348827419220055438 340376912100394414 197812134366220066 186692360874300922) (.w4 189507471389037746 42996791022262542 17386738489951674 193734591046813546))))))) (.seq (.seq (.seq (.seq (.seq (.w4 335027560497221662 258184900258340043 143200632805597266 83107980230731194) (.w4 73545072489203630 193869861203418214 253122418260776118 85782293129399530)) (.seq (.w4 74381895157876618 119700448717899790 197957664934402030 187819867068242018) (.w4 136308305688990986 211565763183056258 144186615817111346 131099102976478062))) (.seq (.seq (.w4 309133941496155878 308887637870055450 21326129775710149 308858015489786470) (.w4 132232351579834314 241439604540778170 183314661237133090 145032019728336070)) (.seq (.w4 37375592750224770 94934756906045262 28079218491461546 280989321399437810) (.w4 142075265479543322 130956883602636806 287321795206907654 314479019440936874)))) (.seq (.seq (.seq (.w4 309134053173175754 186412500725340258 225678345886831834 66780468693110458) (.w4 245206395069206554 37373334448578614 111538314493370466 67628119187589778)) (.seq (.w4 119700861009333170 213149071651048758 340379403176976970 197815973906026234) (.w4 133777685162694138 145598663511053498 51584337699083530 66780468825753342))) (.seq (.seq (.w4 259313291496198170 335032959181460866 37508672265750314 91557460883083206) (.w4 139269341897362666 204568809392246786 70856267990786 259310508120539154)) (.seq (.w4 309275056640821098 185423562954048710 189649463043100274 145596228265903534) (.seq (.w4 145174879037892042 193727122275637966 236902037091852882 74768982677126) (.w4 114211222775728606 133350842636506702 215549932509793610 51163864551066858)))))) (.seq (.seq (.seq (.seq (.w4 197953314235550718 186412500725340258 225678345886831834 4860256040850850) (.w4 5141254179198350 193729312520480202 71615559213650 146438510128596094)) (.seq (.w4 146160251904787334 137859050877291286 239896676334901638 67627371893951794) (.w4 88878462021470090 144189553459924906 226949544424047390 215549060554229294))) (.seq (.seq (.w4 66790428682683086 193869861041799662 134203840514823562 308429502243734958) (.w4 186692360874300922 189507471389037746 177264813086152974 180079038912205746)) (.seq (.w4 90992711133630850 340379274211561414 241439591659278010 309135805255066930) (.w4 73397776396751803 98590366610430786 89588329901000578 131944107699800566)))) (.seq (.seq (.seq (.w4 108021809955542214 186694980784169534 225678345926153394 5141254179196506) (.w4 193729312520480202 21613363406152274 118818285020972102 292244128530630530)) (.seq (.w4 55662336056297950 135039623735485162 90992208842658958 185427595885088710) (.w4 219626887339382270 225676533399626302 348823562336408842 187818294983986918))) (.seq (.seq (.w4 132655470288899070 335032959181459234 185466259356321578 145034068445177425) (.w4 315612521602556650 98590366610427186 89581483722868894 131944107805837814)) (.seq (.w4 197956689893199590 187819867068242018 90990731359360266 132655470158090182) (.seq (.w4 22879275933830946 180219978148675594 313076467758338434 11471558274553226) (.w4 48068434445010634 200900618 0 0))))))))
def a14 : List (Nat × Nat) := [(1714,188591260496763602223417418312528949496382170682343503),(2010,4746638488824616042854317310877727),(1315,343043510460973957808743503456174529978444),(496,96272312276263238377221759031989079828856329386190562847885615118),(153,174245675832679929931821878530002162917407),(1317,8264803432997484879903),(1532,1762602786330098589659813744780259086982582065634497944931584339861519)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 139261233134634485 180224681300137078 194012582674502018 51167631348536718) (.w4 215722753473450026 251542463804023333 241298544867476550 47645573592059930)) (.seq (.w4 53691362594063702 184297229264421190 194010598562928974 51168722385179918) (.w4 136314644951142138 197953314120999506 186412500805293566 145176502547584218))) (.seq (.seq (.w4 225674532132297422 314448668052493698 65655213047883390 134900853510575246) (.w4 309134053165304830 219626895929316854 145598663511053498 335032959181460746)) (.seq (.w4 132650995007555370 194153298830360894 17382207255778711 145176631442083866) (.w4 185423610462673614 261843585574540695 133359079495275906 63543742841824786)))) (.seq (.seq (.seq (.w4 177970626546040842 14856332896179154 304204087536976630 282959994037671038) (.w4 313076463639400050 145596228216620462 193729312520480202 145176378058809938)) (.seq (.w4 66780468713167566 212343610610361650 116321666812680433 238344578141201938) (.w4 139265914633127882 233137939606475714 26811258241221030 264516120115873242))) (.seq (.seq (.w4 225678483370741362 51168722385179834 241439604517835994 309134052971849162) (.w4 17386991968655346 206151161122719594 314480711876806593 139268216615928834)) (.seq (.w4 339392922254245890 279436132334903294 206115585807155522 194010598541957010) (.seq (.w4 340383169915983246 309134052973940410 185428223081125082 145176631442083842) (.w4 66780468713167566 253123228846368050 314483980184651714 186695165317028086)))))) (.seq (.seq (.seq (.seq (.w4 108021754271441602 136306398636877258 202281817710597506 224829372692758790) (.w4 8516067610658246 52707007618679434 53972837522276798 184299990916859382)) (.seq (.w4 180079116371433806 193869861104456606 51167631352731018 144191215640317994) (.w4 145032019728340374 64535506562520450 11335991926826290 257202009852282218))) (.seq (.seq (.w4 157704990949048342 134759106695994310 133917477607384658 230320896453450598) (.w4 282680099708410246 89864298777349650 94789595426260890 142084834867087898)) (.seq (.w4 37789160266993730 17383117974736558 194012544136450074 134202749478180238) (.w4 136314644951142138 219626895917654610 145598663511053498 144189605036889354)))) (.seq (.seq (.seq (.w4 241439591712757142 293620168252532018 132082637526475654 273533017516871542) (.w4 123078569485212050 94788770792540914 38921734650530434 187256938538927182)) (.seq (.w4 108020139163849998 187819867068242018 225678345976090666 193729312482463746) (.w4 135041668400620114 36380729072321615 255799087851472262 77900289375275018))) (.seq (.seq (.w4 80012296820951186 193732039830865866 186412513659393214 80048494825769982) (.w4 280700922674881037 313076463639397454 65655599661917882 80010372425384406)) (.seq (.w4 309134052982591230 134904250785402922 338408102248681074 135047217255876426) (.seq (.w4 144192139082142862 197812580939404694 225678487606335586 313076240294155530) (.w4 145596228265905914 145174879037892042 193727122275637966 97572198546088530))))))) (.seq (.seq (.seq (.seq (.seq (.w4 14851917574639278 70839308197362 2894080094830962 193729123707454474) (.w4 189649480187057334 129978438560195266 10344353616822742 74909047702622594)) (.seq (.w4 73116301404081766 285770010769688898 213435052115040174 106614508091415178) (.w4 49760299303504426 129971575469974274 313076248884481650 108021754072207078))) (.seq (.seq (.w4 115762243079573282 75367173511128522 110693365438023938 186557893896637746) (.w4 193729596074955962 196543130219383538 145176408103785782 189504997624978126)) (.seq (.w4 36944081496411834 100002705435492846 145033312631589230 340377148283232374) (.w4 339249779484461494 132651969928828086 136311625624127434 287704976311522690)))) (.seq (.seq (.seq (.w4 132228726535294614 187118271369906906 256362119558567114 40462867691409350) (.w4 288867901799335026 244399532800282610 73683855580270566 40293887582998554)) (.seq (.w4 85080147515212558 109143552293936206 145030512240821250 115759880685298370) (.w4 186557893896644042 67908846966215866 105907040982731710 189508716932568530))) (.seq (.seq (.w4 136308700681146042 139262109399982674 185427574585887818 64538362805424158) (.w4 16114960088598683 144193139620651026 285208989140065826 70160002410154046)) (.seq (.w4 68189518676954998 196541966318635054 194434670896942298 145597091480016022) (.seq (.w4 335029707980869662 193732039822346026 186693967164019894 64572756802217418) (.w4 314481751235694541 331790701230236706 14992577639029898 130960208041410982)))))) (.seq (.seq (.seq (.seq (.w4 1620897172752074 41165975449050738 498098109349946 53840281946357778) (.w4 51299160300389886 130120537685038198 186554427975734662 340383169918735546)) (.seq (.w4 136590227255666362 179516647313842770 157697659229246450 187396439134376950) (.w4 15025696304861230 345583705316992009 251710142833168418 186693988636102606))) (.seq (.seq (.w4 187538422299432138 12427766093254666 49891531973402934 320111851947885574) (.w4 340383169918736002 157705789725020250 55525056063149046 114351290374885446)) (.seq (.w4 195977410073400634 225678259987616978 64532547318388098 139543064612607787) (.seq (.w4 91560282663751782 255798066927174262 186412496426962894 136590227456992714) (.w4 194152852153770578 187396439005269754 98729605192943498 116462893802522630))))) (.seq (.seq (.seq (.w4 191195367655148810 187538683989397210 193732039875039278 85957390390070970) (.w4 208647761055780733 144469654063096714 134906316611462602 133776817501308818)) (.seq (.w4 145739392418382250 193732039875036970 51306662564564666 633333773442674) (.w4 22308564845528606 133772677126358726 348823652537663914 42719306083798714))) (.seq (.seq (.w4 146584019196907906 64534050569131214 181060344329044395 46655952919272590) (.w4 54818937489653826 348823652530853254 11189933851349998 195981447397573242)) (.seq (.w4 132651969922274514 157702276488438466 145739388077413366 55280573519041922) (.seq (.w4 314477984304930773 127017002959962126 61433797147827342 146583572490032310) (.w4 57251022 0 0 0))))))))
def a15 : List (Nat × Nat) := [(2185,871547570167862409388467167263),(2161,5776067251762957084544974163671571467717591044),(672,85737802186070670292809927236696383499),(458,1008887137145839647),(106,1008887139024887839),(392,579423643655348644090651041823),(436,24909090751859778848307479181152989390064893320673057447198731)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 314482425416457145 180642087536500342 68190948855186978 193871725102042290) (.w4 189649463043102090 147285829887533762 195982675866619690 157697659229246450)) (.seq (.w4 187396439134376950 14993045963477038 130252997575411498 258747326261429150) (.w4 180777782726039186 53699544458007562 133779712374408626 193869860917151442))) (.seq (.seq (.w4 313076330488599946 179515161204041402 157697659229246450 187396439134376950) (.w4 61469067462119470 130255562798605565 314486028870951678 62143707904018142)) (.seq (.w4 180496307706463574 53699544590254090 184303856389783874 133774511111479234) (.w4 186554427975732850 348828252558660878 309134061575409338 42713976059532270)))) (.seq (.seq (.seq (.w4 146584019196907906 147569168698774734 64530013298688426 225675683170000255) (.w4 320568862425027970 80714038466780309 326446937181327394 182609307197705846)) (.seq (.w4 775484502116046 70443912986994 193871553375043630 4860921896047798) (.w4 179655898748355774 68189797927428802 187538684153498802 3029904216495290))) (.seq (.seq (.w4 265651791188656422 14993045840269322 157700326687313706 145739388077413366) (.w4 12777852035732866 21752697326473165 249748270288143922 193875852504404002)) (.seq (.w4 157697659541722294 147287663702381558 313076261731898354 114351290311316874) (.seq (.w4 145739392418387258 132650995007558842 135178858219873343 132231260761034786) (.w4 21753500533203690 2181480583594614 147705564083716110 3026171691607102)))))) (.seq (.seq (.seq (.seq (.w4 119138044435173246 192743480027056886 61436322698433850 4856746884796514) (.w4 146583581110112642 136591451372459458 130113777364176942 225678487665841542)) (.seq (.w4 189649463006664066 309133941496160962 47927293334947627 133349244810757410) (.w4 51440705517066722 340379403236347646 179512635764187062 157696671422021770))) (.seq (.seq (.w4 111819394275283958 133776817501308818 225678260026545602 142888230933304706) (.w4 55803077972527642 137017082749717398 285637120169284998 179796953924570838)) (.seq (.w4 114351290311316878 187538684100023610 132650995007558842 132086168034381791) (.w4 46803064124153606 2463303345176598 267190171034779654 186553457253621234)))) (.seq (.seq (.seq (.w4 131950949662266566 133636157481877970 42713976059397930 179796953887605030) (.w4 100144319131260302 145737665679269882 98731842897644950 133776817501308818)) (.seq (.w4 132650995007557234 309135607800337606 4861424264873770 142960028871758210) (.w4 262695728557925205 633797598839434 184297379581591562 4856747003944898))) (.seq (.seq (.w4 193871377197502850 313076236006397322 64532216662794166 67909468585692838) (.w4 249777884290685882 118999381180746925 88604099749678490 71290231860693870)) (.seq (.w4 346151542846982910 130956879439661594 187116183927986446 187536781479318714) (.seq (.w4 249748270313838018 340377522034642726 64817843919359674 10354055904305038) (.w4 313076235990139018 136452616672838654 340377522148021454 133636157481881274))))))) (.seq (.seq (.seq (.seq (.seq (.w4 232992261966366506 353198825872666 13440836012408846 277330129306845554) (.w4 134203840514823558 16405351412606410 64532216662794166 13272972752131070)) (.seq (.w4 257198135822190246 105344184572026098 90997349928477702 277327165736423370) (.w4 177545837181731118 35968278929150898 142923083628225258 186693971463312774))) (.seq (.seq (.w4 128004862559855186 285627233104373194 142956073163888002 102956587393160741) (.w4 105345031747735214 130960581653765114 15410808663513598 187256925705147574)) (.seq (.w4 131945473584996278 3026171719516298 146724756738347394 136734091649553614) (.w4 340375584949084754 348546956823334586 130962926717045206 193586869935349338)))) (.seq (.seq (.seq (.w4 99010998655591430 90997349928471474 133354291598790610 70766051792922) (.w4 3035453137558014 146723644353872166 142924518135238446 187116183928373714)) (.seq (.w4 309139447501624506 187396043996995510 132655470213402166 122521828926525094) (.w4 121671047570892234 90996632612309910 187538400688019726 340377522092709314))) (.seq (.seq (.w4 21183638868299450 4858628195943182 179799762940273386 187255491141635850) (.w4 285636166693621362 128006464532583810 187290460952528682 131238547577178529)) (.seq (.w4 192740666840746903 348402423665462934 67909246293445942 104366444828107722) (.seq (.w4 186695165464088210 187538615521977026 179654764820370882 157696503953166126) (.w4 128010910012478454 64532216605910474 187401399815179886 321806121153435022)))))) (.seq (.seq (.seq (.seq (.w4 80159837367509930 309133919878718714 340375584949079766 194579401489616570) (.w4 133781086706016194 139121079667333902 79174653422275894 313077429952253182)) (.seq (.w4 285630780940816102 134898851955545474 179520100419702798 157697659229246450) (.w4 187257350913463286 189649463009416374 331125844653184178 10348700371850357))) (.seq (.seq (.w4 194010602764701554 309134048688022210 157696504045835246 186553255455822838) (.w4 186412590968935690 37793940705318146 64532216662794166 244252009243512923)) (.seq (.w4 114355405005982878 304492352906008434 71293641897480282 90994476683037618) (.seq (.w4 193732039822348062 309135590623089846 196827379856248534 132655470213402166) (.w4 119531417262953674 243690429500819362 68193757813085834 193732039984748730))))) (.seq (.seq (.seq (.w4 196686358849982138 251993687749629402 139937541151984154 211216276223370586) (.w4 11339476283363193 194157701337387394 285627860337628342 284819461426058626)) (.seq (.w4 10494415494391009 36953144977854542 133636157481878482 331230490418186026) (.w4 124209215239033846 121389771155904674 67909297831742778 114071219741460354))) (.seq (.seq (.w4 284786390231485618 186694061686986126 187536781485350838 128006756649211330) (.w4 51443600317548330 157669863444649842 186273292307464802 51448243033412778)) (.seq (.w4 304489531123636082 105344185737088602 130114584915551854 186694061650548110) (.seq (.w4 128006464696035002 34411443455337930 193733869650126018 331340525256117974) (.w4 258323808092356698 211217264047362434 0 0))))))))
def a16 : List (Nat × Nat) := [(2277,42041581948253637876130229619083829264),(458,123155167961119),(1035,601660766884284359631624042147037002850333),(1774,633901773564441295912705351825),(1970,212360623835478461344612202499909301157893),(1608,14251023765363324228647876068944141116191942017036),(2292,626468692572267463768976777363),(741,34230602687946923700208059842591571979),(1330,9334957827636337434655),(1046,626458414341351744918975365151),(2352,626458414857973179968643350559),(2163,5152358497742382260862574899355679),(1500,901210653490770428631151317479340137731847869864106573828)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136730651255314289 194012544298848038 309139447500969358 64532216662794166) (.w4 304530844632290510 286754052064870461 42723635276618894 79169649832034442)) (.seq (.w4 136449167688668142 186551589002483078 285627782771057234 321411208398443906) (.w4 238483477298219841 321517478767037554 313496283740834022 126315359992224526))) (.seq (.seq (.w4 72553274172444122 67907901927000042 118997173615397810 90996602604168814) (.w4 304489677186868142 225682159990539218 132373041867723958 187396043996995510)) (.seq (.w4 340375584949079802 103487343471955642 89159915563059502 123926640813213718) (.w4 122096400650279414 133774545436089042 111537923639678698 106330692262103946)))) (.seq (.seq (.seq (.w4 68471461808375774 119277093800970114 90427467774627122 331088487059104682) (.w4 189508721259777650 285630772210504890 128006464532583810 187255276580439850)) (.seq (.w4 138987957362926787 133636157481881202 331340920465721130 79174434544877658) (.w4 42723515089233166 179516149069840522 142219563584132086 194012544323620818))) (.seq (.seq (.w4 340383169915852174 193733869645139642 187256947065818838 238767864361952451) (.w4 207096028011365306 7533657371673174 242567381359466054 76076049482976986)) (.seq (.w4 68472002974256446 113931027943327626 333762963092081818 80160524663070066) (.seq (.w4 225678483311365178 186693967164019894 348827419220055298 133636157481886290) (.w4 64532044866983118 131243422468875722 299246446809514130 194574072527782902)))))) (.seq (.seq (.seq (.seq (.w4 312791303666603078 243694767314904362 105345495469197326 13021849179195274) (.w4 314477920156322346 104357163298397342 179516149069841598 200625535521461238)) (.seq (.w4 194012544136450062 189508721259779470 189649540316206258 132655470278288066) (.w4 133636157481886290 196686358909093674 331085098244445386 27663477701184570))) (.seq (.seq (.w4 286053182214309066 288445736852853750 348827419224245206 128006464532586422) (.w4 133780674378006674 118995618832521998 129132343020558606 74382556539593782)) (.seq (.w4 64537276065319858 131247141910554058 258719491752142018 157701980001993326) (.w4 179797619772039106 186553465903060358 182475951787844290 204009119294231622)))) (.seq (.seq (.seq (.w4 21895208551645554 139400802503299458 130255000315305146 326163211698114134) (.w4 74381976878390374 119699306266037422 130120945612688694 225678487665841542)) (.seq (.w4 313076240294155446 197112286460847562 131241824800675022 285636836562632850) (.w4 110129054005007746 267058855909761858 27514821151887226 132655728130204394))) (.seq (.seq (.w4 37506697535231182 133636157481886914 299463882544318250 34552356934198853) (.w4 236795301791338882 317583280190067886 285632425777105978 187393935112082818)) (.seq (.w4 110172372925486282 258751496769314253 67909323724361434 116182806099201334) (.seq (.w4 104357515775773090 179516149069841598 136449150468690934 331088946417699898) (.w4 194153285917807818 348827419217303822 309133941496155878 64532216662794166))))))) (.seq (.seq (.seq (.seq (.seq (.w4 187292423618761934 258751496769314253 132655728142914954 42719310408777874) (.w4 331126050802831746 209214791267058625 11189298500013786 136449171983634818)) (.seq (.w4 187401399932360078 193733869392172234 257171091503779542 15551516345828658) (.w4 279575027062607478 211043670132981806 73959717009041110 349243567099938706))) (.seq (.seq (.w4 22167462243931450 179520770454654682 194153281624806390 186693967161268494) (.w4 309133941496160962 131243688807961806 193733869392167058 331128640560762582)) (.seq (.w4 326159951872066273 321093612742574094 186547882305197882 5140923669882554) (.w4 285627791586427946 61010373424516822 187256947314069586 114351290267666486)))) (.seq (.seq (.seq (.w4 187538684100023610 132650995007558842 131384885812959035 13581960340644474) (.w4 492600561706402 187401519931392966 339002483820269202 11479393420649193)) (.seq (.w4 338975262313222010 72276506568364418 191195367655147574 130115890371430086) (.w4 225678487665841542 348823562336408758 131243688807960250 279016097231208594))) (.seq (.seq (.w4 187402069792588762 133636157481882826 91556175425406762 21042335713658934) (.w4 139406755046295654 130253045852210110 11471744146407434 227929986698905290)) (.seq (.w4 340383169922798594 131942539946692282 331089427481566970 193733869531632846) (.seq (.w4 21076111103692502 344877676938989433 297597577540076390 15693048161174242) (.w4 261845990473269254 60730092525657438 193869860937335730 348828252558661002)))))) (.seq (.seq (.seq (.seq (.w4 5140923669876410 34700305775133738 187256947314069586 64532216662794166) (.w4 157697023579980402 258437729019691606 25971691121476718 15975128769568094)) (.seq (.w4 774066948474362 34129869571293202 21893194243441606 34692463061569922) (.w4 193869861215080530 348827419224249738 131243422519856826 193733869392167058))) (.seq (.seq (.w4 62532734246260438 181205041733633818 21885686908126154 157697414451364158) (.w4 186273292257398894 131951499416769706 187256947179459982 193733869392167058)) (.seq (.w4 12430188391763670 39909602896184714 13019031593356950 1759276586565638) (.seq (.w4 131248353141522478 135184076450893614 181205041791140463 211868611675891) (.w4 205415961383863870 139692482132380202 135180266698637606 348828252388271798))))) (.seq (.seq (.seq (.w4 186130999889170066 147991187891228462 3026171691312823 344881478016238034) (.w4 265505281320095274 26530990105101026 63122711295098898 348828252388271798)) (.seq (.w4 37506697535229626 64532216662794166 187255744702779182 194154591615517886) (.w4 333875148780671050 36103428811065574 333866455715349510 235912008425474842))) (.seq (.seq (.w4 67909912011151066 127589079695041006 266205356694372354 139683479773839714) (.w4 178526150664192738 157698303794549702 136730947575287918 225678487665842762)) (.seq (.w4 132655470278284474 131243422519861842 133636157481878570 286020988374681386) (.seq (.w4 22171589709210354 179802352805543938 235921857002411406 133493998212162030) (.w4 266240622764301698 0 0 0))))))))
def a17 : List (Nat × Nat) := [(1471,190082356114828517044711125106793356044699526142091278),(1838,2981796494105201771183852233015308),(1330,1139521216508977183),(2352,7416253190211132317727),(444,940910596795760251920110288909),(453,4888617848251677424778451966500925),(184,596755108429340001272306229393),(1682,7416253210003683794975),(2477,212360624058671623694852238406335949176861),(1891,118512648031540451047769229531484265038601223138715036653732860771377420124171)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 264520178845687181 194012544312738146 134202749475428622 236796543030339018) (.w4 133636157481877970 279442234434094890 264516506648379830 130112484607726546)) (.seq (.w4 16406558209811138 64532216662794166 345585392213793354 13021703329089418) (.w4 272542228566578490 157701851361385978 194007128386247918 189649463043102094))) (.seq (.seq (.w4 132655728168346306 131243688807961806 193733869392167058 348719538114989782) (.w4 278739123466602697 53832100033790398 22174884108633590 130117294972539266)) (.seq (.w4 313074591033922954 133636157481878570 36250543201945386 193733869599919994) (.w4 236796542966894294 53693179330733751 22174884108640638 139828181669056898)))) (.seq (.seq (.seq (.w4 194153286123327570 133636157481886402 236796538786350890 279435711445640887) (.w4 211181408944150 10344297977020462 179511166907778238 130116294208066550)) (.seq (.w4 313076236006397318 37506697587397838 64532216662794166 13018596706064970) (.w4 157696357859262550 194152852318520714 285627838586495682 334640532303844738))) (.seq (.seq (.w4 270575893754216817 5146472653463026 193733869390987730 2473117391064790) (.w4 254778270683437642 294497087899896046 26537127849693270 194153285812945450)) (.seq (.w4 348828252558660794 5140923556499130 193733869372507178 110373971229478614) (.seq (.w4 67913038747340494 147144937785205230 225681713253125842 134198982791468218) (.w4 187256947129263562 193733869372509842 2473117391064790 299876719213749942)))))) (.seq (.seq (.seq (.seq (.w4 339671296140444905 15551975647281166 71766973030730 269727337231483434) (.w4 309133988748656934 132655470238564498 193733869390987730 2473117391064790)) (.seq (.w4 147114092302509750 13020290284856926 272543980913233070 180081762007584474) (.w4 16406128929345922 186695165464221066 348828252558660878 195982675753242298))) (.seq (.seq (.w4 285627877230710418 236792793524802946 139936480500580422 278310455600686686) (.w4 46519574614969518 193874619970031322 313076240300972302 195982675702261194)) (.seq (.w4 187396220077411986 184301258177947231 15551498955594942 189649458661496202) (.w4 42719310408786626 258927719276548482 79168958466168737 258887063069983854)))) (.seq (.seq (.seq (.w4 345582468217766210 179654051879781566 269727650765542382 193869861231460422) (.w4 313076330495677834 131243426763843258 193733869392167058 348719538114989782)) (.seq (.w4 144754629560962929 186693967164019894 187256947182343426 157661247786263746) (.w4 132651007849728918 64532216662794166 64810370472837266 180222499461207894))) (.seq (.seq (.w4 132655728142914954 16396757094432914 64532216662794166 2887096606301683) (.w4 269728208953482258 313076236006392830 193733869382860946 314481102508330710)) (.seq (.w4 104361333838650867 187392041231786730 18612609291195594 40747486703453062) (.seq (.w4 16818875201028526 284923532662080650 73871307637446 183312277242576914) (.w4 26670580849250010 176696563319907594 225678483370741362 132367656129733314))))))) (.seq (.seq (.seq (.seq (.seq (.w4 27521405290872978 187396452131341314 133636157481882826 91692643715483434) (.w4 75794097537617838 207377202369993866 183029582502887846 53981019434713106)) (.seq (.w4 227929986698905078 24841564923304414 180220768372720206 27514825512915966) (.w4 147004711100293866 194153285979147890 348827419217040566 309133941496155878))) (.seq (.seq (.w4 5140923556369614 133636157481878570 129978297086969642 133776605887430726) (.w4 263257363971514086 344881632714497778 135039189972746978 179654588677563114)) (.seq (.w4 2465352049824750 313076463639400050 309133941504026058 285627877348152522) (.w4 331086910722872706 216672494044813898 123225298304705578 68190326138670346)))) (.seq (.seq (.seq (.w4 225678397568519346 132655470327174530 1592396888478930 268456769943568442) (.w4 286054569352431094 348827419217171850 42719310408781498 315504189595390338)) (.seq (.w4 298155420966653705 27659059251580634 260585056875122326 136449150468819862) (.w4 5147022456062022 285636166636342930 187393935112082818 263259630948422858))) (.seq (.seq (.w4 137009514759653198 348827419224118662 193733869645139642 179656882176462550) (.w4 194152852153763006 117031705422169642 316703019127737898 136173117379126242)) (.seq (.w4 263250152741213138 236792394003580750 116468756449534942 191195367655148858) (.seq (.w4 194012544136449754 340383169915984142 193733869480513210 195982675638816470) (.w4 179796954052105198 135887759588529550 205938312368693842 318285778053563394)))))) (.seq (.seq (.seq (.seq (.w4 134758011384827678 274231130244581578 22870608554172146 498094078370678) (.w4 53840282111901706 51300311312172534 286054569521390342 136730646919450422)) (.seq (.w4 186695165464089990 348828252558660878 193733869645139642 187538422042529494) (.w4 179520770482181570 157697659229246450 139087996682441718 130254991735333618))) (.seq (.seq (.w4 144616498879858034 132645737791030846 193733869648811278 157701804034035414) (.w4 88981933249729526 115200834799341034 115903603371091522 21472064275415538)) (.seq (.w4 345443629286233834 114211716751363278 90145460173735834 118997186471069762) (.seq (.w4 117030911816436658 186695165409168938 193733869480513254 196968117344603862) (.w4 132655470238043786 53693179328498115 139972161862050678 285636286952576550))))) (.seq (.seq (.seq (.w4 179653373252539778 59924910742114690 318283454348728197 212130603402738) (.w4 65802809602410294 211319166322017330 194012544137373290 132655728168346306)) (.seq (.w4 179514744649097142 157701804034036722 136729152325096438 346040268910568642) (.w4 65803329474335861 194012544063177778 285630780948685506 179512635764184450))) (.seq (.seq (.w4 80152414724789234 56233180211119782 87901120947880962 133636157481881274) (.w4 136736574022158122 194152852153766854 79167283313150403 492987343250294)) (.seq (.w4 184297379581460490 178105973853462466 285636286895429002 331086910722872706) (.seq (.w4 194152852153766898 80158582118649646 344746276824354390 345444578281455934) (.w4 105345641498085258 127582104694099230 197106947866825910 3359))))))))
def a18 : List (Nat × Nat) := [(741,44432230084313132862644255),(1916,3488960733552980421874536690212893),(2118,23021260248768212700197469313233092268864886644794),(2241,363988829846826388082825355278),(2352,905304344508096543),(1975,10061293373488204589410265035514031),(971,7416253225946602643487),(1991,345768758455369390018475947085225001451551),(624,497696328428757151555384598559),(839,472486234192083304825957050181468751764633540236793913032341788186657955449520139)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 186131339339828509 345833205226345646 199496959815259150 142498654812181982) (.w4 340377586366489350 133636157481881274 4865547433215786 194152852153763006)) (.seq (.w4 75655935974018862 139832566792259474 233136066955772382 135038773333009178) (.w4 11333884287716978 61609474057896382 79166724959311541 62137055080810198))) (.seq (.seq (.w4 357352031061334 51299160300395982 142786911629153638 194010598476943470) (.w4 313076330488731918 193733869480781498 195982675638816470 179656882424714442)) (.seq (.w4 179796953924567178 145701168228013454 135182775230076058 139829904043082022) (.w4 186551515881871066 157696504053048002 183877701277783030 110974922025274102)))) (.seq (.seq (.seq (.w4 298857209769173982 119144387936329438 191195367655148782 187538684057292506) (.w4 132655470363481274 133636157481882826 346851956652738346 76500422041215886)) (.seq (.w4 112807545930452830 323070122419626674 298862685852468274 189506998900694750) (.w4 285636166829806862 196686358785625814 4865547433219546 136732395012034946))) (.seq (.seq (.w4 111819394163348586 114351290308824378 191195359064688734 187538684057292506) (.w4 132650995007558842 212517368794283 180501277042218914 263257914036913958)) (.seq (.w4 135039189922678606 313076330495546758 193733869480781498 179656882176462550) (.seq (.w4 194152852153763006 12428526231032938 49891755304886582 285636286948508678) (.w4 157698325069108610 139937378004833270 80159128700788446 55529380988128886)))))) (.seq (.seq (.seq (.seq (.w4 68190948906437802 183877611080715442 193732039828507074 64532186734597306) (.w4 331090655992419538 61157003592240943 133499744799753594 10495175861801346)) (.seq (.w4 130254991769933530 146728385945998730 68472252079214122 114215908660809022) (.w4 200622348394371342 321659161094202970 136449043284167934 186557644858008146))) (.seq (.seq (.w4 186412590968935690 187396138442757378 133636157481882826 61160550220400426) (.w4 338695002928514250 133493448457912798 222719311044223722 36946972996344898)) (.seq (.w4 113512221281291994 67907927739410010 118997186458486898 117030912005966770) (.w4 186554427975863850 189227250541466890 193733869648811278 196686655138369238)))) (.seq (.seq (.seq (.w4 187255714486752730 340383719630375450 187396138432925370 322228075803550290) (.w4 36241005045026682 265892555288675290 214982984010501854 60591893535465666)) (.seq (.w4 176702833800447678 195982675752589582 72295084000422 132655727912623914) (.w4 313072112837531018 146724838259229746 136455099003506554 187256947142632018))) (.seq (.seq (.w4 133636157481881390 263257148195964714 194012544182981634 251607493138784962) (.w4 130262808613296609 251573072950527386 51444029785183630 196825867914511410)) (.seq (.w4 187256947133059154 64532216662794166 336294485498561947 259459071051632218) (.seq (.w4 60452586172779698 232995166184345306 13019495468304130 37790023782039554) (.w4 90992792870520246 146723317830848458 195982667297132334 197108571373769938))))))) (.seq (.seq (.seq (.seq (.seq (.w4 186695165464089990 340377711163548354 193733869645139642 243517055462346454) (.w4 90989532933459262 5139295721686938 139267662791642714 45816755046390238)) (.seq (.w4 251568262707216754 135039189922684714 186554427975734662 313076240294155530) (.w4 133638961954498234 309134052949037110 187816147576235466 45851252113870890))) (.seq (.seq (.w4 224976058670065085 314485723858666498 133915270029576202 77907852875990938) (.w4 109995909969028586 285632421475059658 340377775363919574 225009971666161338)) (.seq (.w4 339812772630171469 105344589250496842 219758453263690 131804963865824918) (.w4 40462657366328442 139260245125046470 189649681997437178 146019222506114738)))) (.seq (.seq (.seq (.w4 177545751359459106 45814521491952638 197815952364348874 186412500805293566) (.w4 197108635750700250 197845772442605838 90996215885925689 37514359766977158)) (.seq (.w4 219626887278167078 186693967164021006 285630780940816102 309134052908404438) (.w4 45814521508730074 266879500127638914 133781395959644626 45814521491953142))) (.seq (.seq (.w4 285630780940821186 136308713560805078 197108764599722578 139260245339833623) (.w4 285636286895433186 136308713560805078 266953265114060258 90996215885925689)) (.seq (.w4 37514359766977158 340377710961820710 136306226839101366 186412500805296722) (.seq (.w4 225678577855960282 256180307036542338 112348084301269862 337985285280697370) (.w4 119700448717901810 285630828132507138 309134052949036758 186694980659914186)))))) (.seq (.seq (.seq (.seq (.w4 197108635790021810 270325578945599758 131381239467287273 12318599770611202) (.w4 492591970189690 212525762412822 277052111970570242 193869856627039718)) (.seq (.w4 146019192492332302 177405013871103778 146438471345443766 285628762125305678) (.w4 266912729092394710 193729595907444482 255796691422385634 69596949359430682))) (.seq (.seq (.w4 77906426878303002 109995909969028586 219629069128107978 146441817205837530) (.w4 45814177837025122 186835902892938158 186412586674361526 108160838138533050)) (.seq (.w4 132655470441205538 193729596039694122 238064648272188898 72413077845123638) (.seq (.w4 68476237770459194 313354463879568878 193729402656590902 186412513659393214) (.w4 197951325695446018 303928157516502215 129976982699443370 91557967612256703))))) (.seq (.seq (.seq (.w4 146019192492329498 309135805378531106 98308972346969710 123078788417395514) (.w4 118997173567555458 14851879049174906 10353480376189370 36525838726005202)) (.seq (.w4 313076330436036450 309134052972765110 177263679098916602 340377509100983694) (.w4 198094055819904810 187819867068242018 225678577855959082 126138004507792770))) (.seq (.seq (.w4 231867075922693638 283519744354880818 339396684487532294 130112308381942054) (.w4 146019222506116486 194152774844350602 64538525908143870 219626895929313926)) (.seq (.w4 145598663511053498 193732039884739850 26641646765543098 36108904886765322) (.seq (.w4 316311840956424938 70160994536728042 183312608170807158 108160838138537658) (.w4 170757922 0 0 0))))))))
def a19 : List (Nat × Nat) := [(1965,44432709906841126992191519),(1787,42205970697333853824277796324639227909),(1400,110510784241695),(673,77077654999977848975384607),(1259,5423905751059839311877),(2159,10506535786578511468382457530916868),(1916,6530809499963183325213),(1302,104913019215956920766104131498174018462829704610866696593082507268)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 132655470441206873 197108764599715626 183351688027378050 126174995955391289) (.w4 232992261727686398 339671296135464138 15551975647281166 126313925295282658)) (.seq (.w4 118854881300778410 36248134820367670 183320991860720082 219623743423321598) (.w4 186693967164021006 285630828193322254 309134052984295126 197108764599719130))) (.seq (.seq (.w4 177263679098916602 132655470272124302 269727005367568170 341220104378977586) (.w4 133781335808216306 186554427913865862 108161215954621626 132655470441205538)) (.seq (.w4 197108764599715626 16406274924120711 177263679098916918 65795929052747150) (.w4 285632747807117378 339425606907925890 36106082864406333 339111064961884906)))) (.seq (.seq (.seq (.w4 339392703141447910 280700922711181058 146438926479460174 193870007100705414) (.w4 348828252558661002 64532216748379834 145602365726199862 261812323481621890)) (.seq (.w4 232992262779765962 211121306666266 4862557976068546 133638962154382018) (.w4 77626287702347830 108160666276267914 116043748009643750 132655470318391358))) (.seq (.seq (.w4 145602365726197546 314443217795880418 226380332419456842 132651003567871562) (.w4 193733869533861046 77626287674953430 180114296298738610 90992943140117309)) (.seq (.w4 90146306223837126 119698331308465866 281832861538394858 186554428082296930) (.seq (.w4 109851341471814842 16401412813949318 139264200880627638 217371123158819530) (.w4 189507123422498358 177263331310113970 136306226838185418 193731167958409810)))))) (.seq (.seq (.seq (.seq (.w4 15701436346304903 53694978907773742 133781335872046978 194012127571151238) (.w4 313076240294287630 313356267708551222 128007379299403934 186412586625076226)) (.seq (.w4 340379025234922722 145602365726199482 133636157481883106 245098670834419498) (.w4 219626728420216834 336861927953990698 133638962003384590 217371123193943258))) (.seq (.seq (.w4 309134052949036598 186412586625074986 145598341351148770 132655470336873858) (.w4 112945702318542031 105914458412877714 201469440573376386 193732039879108010)) (.seq (.w4 116041411495399098 126322170750406198 118861886392438786 197953322773586666) (.w4 146447709856931658 115334855015335350 139265244580085898 77620038511436490)))) (.seq (.seq (.seq (.w4 116041965624166282 187819587857746994 186554427975864362 189649463006532874) (.w4 108161215954625218 309135805378531106 189680919296943562 91554072041825001)) (.seq (.w4 146019192492329498 309135805378531106 258610758171202830 146438926479466166) (.w4 135182263956869182 179659218710894974 108162547392910318 285632747854827298))) (.seq (.seq (.w4 348827298844446422 194012544306849226 257172964172961154 64956847014216994) (.w4 180646726109172690 228352199297537034 4856746871293434 193873752406695226)) (.seq (.w4 179656882433365386 194152173620894666 132508393460666746 36243865613669387) (.seq (.w4 257057536021692838 211741512135804542 41166078329290986 351850177954750) (.w4 130119657080423714 11928655517652358 180641146920306421 44834396992510738))))))) (.seq (.seq (.seq (.seq (.seq (.w4 150659496375552230 11472096018370698 212867416381129006 11893814601778874) (.w4 268037224652023242 68190725580856266 157559662049042058 234966723776550286)) (.seq (.w4 180501298621518826 133636157481878578 36100881624891627 273807023560527446) (.w4 148975229209741542 317996679219576834 132505842139076514 285627885936382958))) (.seq (.seq (.w4 318037009118465750 249466769519349881 273664469282259974 68472110468238954) (.w4 340380502749677462 194152173620894666 132508393460666746 211740807673480242)) (.seq (.w4 257199175161414590 179234665536885742 273703308730900406 12602836645387413) (.w4 129971570893587850 12632342945797110 129127747277488809 80158355545591978)))) (.seq (.seq (.seq (.w4 150667832860020874 41166121225230210 351845891900350 46515155136086030) (.w4 5141503498722446 193866141585446314 129410377730298862 225676022490930570)) (.seq (.w4 111819905428692418 132508393549399954 179796945475670398 179234665522993686) (.w4 193733869392434186 258051755168075478 148975160500880778 133915695236974830))) (.seq (.seq (.w4 134058794992998310 37793524060193002 67627999011739014 68753761596934014) (.w4 265089446877923230 193733869482219790 130119446833467094 132653477351984234)) (.seq (.w4 157420805779558070 205652907407381494 13018220073655606 49891531973394786) (.seq (.w4 194010594115388422 157563256980444142 257620120734207674 194152852153506326) (.w4 263115010535040458 272015863311701386 498093841515753 132650999347742454)))))) (.seq (.seq (.seq (.seq (.w4 242393509177262218 130960942490257978 1620261503173670 15692292286783238) (.w4 268456769943442450 61156063094703606 72295292405442 194010598405643826)) (.seq (.w4 245519561522746350 123223309901306126 132508393549399954 257621275961528702) (.w4 194152852153506326 298012737685890506 273809457595389314 185564158805088810))) (.seq (.seq (.w4 274228901046716102 25263747166045418 46373017445794334 286056794186646826) (.w4 179656882296788358 132649891223901626 257621275961527990 179796945513685270)) (.seq (.w4 152174272543266190 28079953136781234 154319895172679750 62423404774235354) (.w4 180641241390579954 268465114896990226 184300480547718654 63129132327831242)))) (.seq (.seq (.seq (.w4 16818132144555146 11329430342926770 225678483370739398 132652721541551086) (.w4 68472110328776798 67627582502143894 132509153684686718 234969098786635914)) (.seq (.w4 340379540662194554 193734247348113566 155312174401619655 216667225223660546) (.w4 190775513257021154 112810604004052686 157134511842199782 119142373471363350))) (.seq (.seq (.w4 68472110468238602 340381735405291414 193733869567413398 130119446833467094) (.w4 132653477351984234 157420805779558070 257029959037162486 8520946739644030)) (.seq (.w4 633831960807226 53692999221968906 193866236011418742 179656882297181578) (.seq (.w4 97849610315564082 58481140233734714 65091137816301162 46373017445793854) (.w4 286056794155189546 245519561522615686 123223309901306126 102566492901803922))))))))
def a20 : List (Nat × Nat) := [(472,694260107382376145520512061235935284281562),(2410,25512998215136411093183307314728138917235029910399905851916367),(2418,9865650207),(1282,2832466887377149997843592324464839810804367391),(84,104495967920674901556480853304697711561157626354684564953440043018),(257,33233235478102094910158192929851826205),(1932,5731588263017825067309482500444500983678189579),(1890,12756615667408576407341557987041155969763596792544782665228319),(435,1557111262093088105005088842810831833748795444916295819275),(728,640596593094848300606731073831634144737397889938925922904060414007682968739657141247363752961644692057924534781306036230)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 194152173525470049 151792551806570874 193729887962337654 61297671338557530) (.w4 61327664108601666 132083217396207901 69321421866767746 16820648934969474)) (.seq (.w4 235672073516290274 273809497464441698 64251398808471166 41167702053160742) (.w4 351910310642382 46378515171966990 286056794390463786 207662255226422990))) (.seq (.seq (.w4 252418661995189574 193871694960594038 119141922659439598 275073502011526226) (.w4 84233489265266358 305472777975040950 195697571418672314 132651970001834366)) (.seq (.w4 285631532278288750 151793243133382358 135182251072626058 179796945513682306) (.w4 267158308063090062 184295747734672538 10351320301896122 130254991595995222)))) (.seq (.seq (.seq (.w4 179656882297050502 133638961864708478 193729785083265162 194152852153506326) (.w4 133352138554451402 266069021371337862 133634138700717506 68190725565255282)) (.seq (.w4 68472110468243082 193732039883425686 157562788894811594 132650569742226830) (.w4 289113901516263094 155589384472437154 319835312068559318 257199243891119738))) (.seq (.seq (.w4 494000740828638 179656882296920410 77760140461546862 275073502010608954) (.w4 67627582356131514 68611623771506558 4856824326985146 193729785083266238)) (.seq (.w4 194152852153506326 308008727442597322 153755721330786366 286056794443023658) (.seq (.w4 17390629716956186 289149918090432222 117308594420387110 257620120660021622) (.w4 179516582856036690 116463907387546570 305474762443130770 195697571418672314)))))) (.seq (.seq (.seq (.seq (.w4 179796945611854206 225679733206490478 135182452940150146 127723820175822398) (.w4 70023210976383134 289151146450294046 334467315267245838 155726033294787802)) (.seq (.w4 206817830203759814 130253050147704974 257620120650588862 250309712791277170) (.w4 119136613984963006 132653477351984366 67485689496407734 195697571418672314))) (.seq (.seq (.w4 340379540641487382 45251227989774714 301675390384964990 209492349387481142) (.w4 46093458263709494 211237270127030 52426318583103490 131097501039797122)) (.seq (.w4 289149772061544158 117308594420387110 49478777181643022 89866364726215942) (.w4 275073502010608954 68753761596935862 340378423985506206 194155454924525946)))) (.seq (.seq (.seq (.w4 132650995007560214 52850876225752806 257198105905767103 194012544058203446) (.w4 184268587311633390 341648780890153654 154749722758546474 179516587130820406)) (.seq (.w4 275073501985838066 43700319485493386 157563257058164738 151230293215219386) (.w4 179796945513682306 341679481383359886 36951349821903149 15693580732663394))) (.seq (.seq (.w4 46373017445795066 341648982743123242 193869860947301314 275073501985838062) (.w4 71702371303562 151232818856140086 157562788894807426 132650569742226830)) (.seq (.w4 129830785093832374 100001744406250538 15701629631668278 46373017445793854) (.seq (.w4 130120537745065258 89863259451495814 132508393549399954 151230293179961726) (.w4 194152852153506326 193729707599144394 226520984223777191 223843449966493702))))))) (.seq (.seq (.seq (.seq (.seq (.w4 255791529984073478 154749722614897722 43704507033655094 263108736665847554) (.w4 87757462769438322 275073501969451514 67485689521573562 257620120757540282)) (.seq (.w4 194152852153506326 149254243269158346 193729767808238598 49052540181055235) (.w4 149258417976575746 133912826301453598 155871512327296314 127725608017010714))) (.seq (.seq (.w4 151227196613266978 77765101036839614 68190867304548474 67627582356135562) (.w4 68753761596934014 340378423985506206 194155454924525946 132650995007560214)) (.seq (.w4 52850841866014438 302944030248968895 180638239214080238 155452314918524318) (.w4 53833770988278062 493755917993042 263254980268721342 130116423166795506)))) (.seq (.seq (.seq (.w4 179516578600392070 87757462835762162 68189643219863714 105486791357570698) (.w4 234967209024096130 157425268284658046 228319425420268534 278730743903879182)) (.seq (.w4 179661791444802714 225079912019202426 46092985817302714 16543636399915010) (.w4 133915720972703950 44266031154405402 119141922659308934 132512739863629038))) (.seq (.seq (.w4 68611623771513322 157425268250580410 225678487732032502 49473322531755394) (.w4 234962617808524202 44861442401435770 150664070551773853 216669944124611486)) (.seq (.w4 148976943160694266 9503755471622266 323914311195365566 63544584501795030) (.seq (.w4 46374409015197698 193869860946386062 250309712778040706 76352460499913150) (.w4 68190897366830394 105486791357570698 68753761375291266 194152173584320414)))))) (.seq (.seq (.seq (.seq (.w4 135043107044271562 234962617808520574 14007471107639055 60592035004225270) (.w4 319833791461523926 130113227516086078 265084537728472454 119136613984967626)) (.seq (.w4 132653477351984366 67485689496407734 195697571418672314 157425268284658046) (.w4 179652913692349430 212831739084211462 13901948009120146 64670329759139621))) (.seq (.seq (.w4 228770387196970318 49473348234445194 20481879826077110 69033522872911502) (.w4 73258391924967202 296608231716880786 47359958193472974 70375235716922)) (.seq (.w4 46374409057927178 129273350967860366 492622030898426 178953181848864090) (.w4 263250852846703602 52856476862978882 193732039881723454 340380580123710446)))) (.seq (.seq (.seq (.w4 68191073420909514 157559662049042058 234966723776550286 149220838085693186) (.w4 130115782992008950 77765101162534274 68190867304548474 105486791357570698)) (.seq (.w4 68753761375291266 157562788843947934 179796945611855246 206855235103655391) (.w4 132505867855267029 132231806238228567 134764999405149242 177971077438968110))) (.seq (.seq (.w4 228213927119754182 275073502020176378 156153051669532346 234967148972547226) (.w4 340379540662194554 22166202900121130 290132671090986602 177971953705356058)) (.seq (.w4 206815875958640766 190208328275267730 155450532513518882 127720965240463386) (.seq (.w4 156156105534278918 193732039822348490 89863259517427054 68190867304548474) (.w4 67627582356135562 68611623771506558 194152173620893114 108504522))))))))
def a21 : List (Nat × Nat) := [(1869,699656770387918099036802008998243698204683),(1276,26919443090183677863998237191312785439),(911,2865988802684253989105874898599371454064205855),(21,822029969002212509922344804363),(827,13604281691627885250446717455240640172075653705661564530937724123310782246663256313598849454439594550821673615364)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 133494994672356589 195281449201108398 194573625839916454 55100073181904958) (.w4 352322653061134 179512232152335654 279298284078470534 43562927883754258)) (.seq (.w4 112810603951105314 55521031637371110 127587628027289538 113366725029200318) (.w4 108867858465097618 225678534793430938 234968875725559170 179796945475670398))) (.seq (.seq (.w4 194995864016195258 51441113395697070 46513754985137382 193871368488033422) (.w4 156011399376175551 128283781904400830 128006833894823298 67628407127608582)) (.seq (.w4 157566005774452606 179796945513682318 108160855100296914 152349476003286279) (.w4 194155227390221778 234965280644470146 195002177662161274 493927862703534)))) (.seq (.seq (.seq (.w4 51304292975838506 250587682070697350 194012544265426030 51304773954639234) (.w4 26671688927843723 257621117238582810 184159687317065878 112523691496248714)) (.seq (.w4 90989580207594130 197953275402849942 285635127194225814 242844604247116734) (.w4 195697562828475414 250312010598783246 157420805779560982 133493551540278262))) (.seq (.seq (.w4 108162719249798578 153897588375194887 298015546577455642 253964704128767526) (.w4 132508393393949958 340379587919814582 157422051354153342 194575537042691062)) (.seq (.w4 37514728037385654 194575537041903250 135185648415317451 153335183875839826) (.seq (.w4 105489712058668014 114632743765216634 108867858272815010 225678534793430938) (.w4 132649891223901570 157422051413266102 153379065494442998 273945617987473717)))))) (.seq (.seq (.seq (.seq (.w4 210055492552691962 58054280570149386 114640006704471830 121394173341271970) (.w4 67485689496412190 68330140199492342 340379527820023226 194152173620894666)) (.seq (.w4 132508393460666746 21748054433103935 156575113971435058 126742198015295550) (.w4 132649126742787986 228210641469903230 55104213730665930 21753577855682079))) (.seq (.seq (.w4 156575113805758554 156572146107978083 153336248835968770 194155227390221770) (.w4 157422051296875906 195418076674855926 51445489968027046 494352906784406)) (.seq (.w4 51304292975838506 91132103485396358 210058129568501926 127164865707706222) (.w4 298016251048169690 46513754987896770 228211315779509390 67627582502145402)))) (.seq (.seq (.seq (.w4 68753761596934014 108867858455791518 225678534793430938 234968875725559170) (.w4 179796945475670398 194575537041772218 286088138854041014 56088525611667701)) (.seq (.w4 66924685260561158 280563183215221511 125752796318603158 265084971590422794) (.w4 275073502020177162 228210645707591350 234966857013859878 340379540662194554))) (.seq (.seq (.w4 54255283216354807 60028376421175518 58054216094515954 156713235767297642) (.w4 289289611936210710 305472777975040950 265081153177849018 68330140199492342)) (.seq (.w4 250312010628535738 157420805779560982 131382489214948342 193729922455508130) (.seq (.w4 130962501562304171 80152136648559110 345726199375663350 26530947356362490) (.w4 57774506348969990 127161107688523318 199503251737218818 184160675190608218))))))) (.seq (.seq (.seq (.seq (.seq (.w4 77763374461165506 132649126742787986 194152173719066042 133494994672359958) (.w4 194575537099969970 70024233306129846 149396874858268902 63268499723462242)) (.seq (.w4 234540731647590406 132508470721057130 62879242657272994 245239632641597029) (.w4 193732039847254390 68191073585143150 157559666343878282 234966723776550286))) (.seq (.seq (.w4 70024233253311658 33007500250122470 154882733374382610 71388972389546) (.w4 58054229017429610 156853638235063923 77760140282502762 184162865706764178)) (.seq (.w4 228214382351550318 68611623771513322 105491575940652398 108867858271766402) (.w4 225678534793430938 157562788894811594 132650569742226830 213037000756918)))) (.seq (.seq (.seq (.w4 273950306805057134 3175344805843250 125758255241171190 211159944333062) (.w4 126735871401984002 257626060806752146 280002015591339122 68753761596938582)) (.seq (.w4 289289611970545566 242844595656919990 195697562828475414 234968875725560078) (.w4 179796945475670398 193729922405699258 34559220410648171 101267955508547242))) (.seq (.seq (.w4 40325849642895302 33425155669959186 36943932197110698 186134156778475826) (.w4 269170721400919214 56088551582408298 234545434728926942 280002015591335530)) (.seq (.w4 125047631454865146 275073502020177162 105491575940651350 114640006554781570) (.seq (.w4 242850625791920034 195697562828475414 132649891223902478 199501301911719606) (.w4 157422051344850074 62884860481967094 193867103779750317 8515105645467022)))))) (.seq (.seq (.seq (.seq (.w4 59321364880982259 60307261456188542 633342319985990 33003978285712310) (.w4 36947630290441606 80152136588362667 33006971878314134 87755302364578110)) (.seq (.w4 132512739863627938 67485689496407738 185990262512620986 184162865624061098) (.w4 194152852153506326 28363266117543370 194571147728193274 133495471448724910))) (.seq (.seq (.w4 156719910029037914 49895997801993602 297311884848340290 273948662931067242) (.w4 89863564487758182 121393048252123026 67485689496412190 68611623771513322)) (.seq (.w4 68472110468242798 340380502749677462 194152173620894666 132508393460666746) (.seq (.w4 28363266117539366 286050862811123978 194997749564638646 156297697579046322) (.w4 149365299370593542 129128782557676938 156714335131083010 250305503661592938))))) (.seq (.seq (.seq (.w4 28359456596889866 156295068993258294 89863564473866510 132649126742787986) (.w4 195697571418672314 234967161863349706 195418076525302138 51445489968027046)) (.seq (.w4 193733869466492866 55944674227688835 5985531974094518 5950349819709962) (.w4 17100479056647198 34560142631735098 150380766107836691 301671895203647662))) (.seq (.seq (.w4 13018692460028290 47781839733063686 16397482918872394 68189480035617214) (.w4 132510983279544206 132647150864894910 195697537057885110 157418860213772994)) (.seq (.w4 16432602896208802 45391441409937209 116180521107263166 119139886849003690) (.seq (.w4 305474762250323858 114636085310332270 313076515062351778 130398679734228986) (.w4 44125319450530002 108160944226272858 131379306645359898 1255))))))))
def a22 : List (Nat × Nat) := [(911,349852148765167723279525744457930079051807),(1906,2312429927302880679318862164148255),(1729,4103609371835282064563386335896995209172025409),(411,5664737771612290177953622424285431035060527163),(1376,4564037380665144142063148301131807),(397,822029969186679950659440320524),(975,3033229412436166841421157420512994582855794700),(121,275395140257444572189149339694809306008366334314012686),(2116,777463219307059528277344641053),(116,189339092470814218138442646298768281139222277668446220),(406,48049721167044647729780726639781697212368887767052),(313,45309405580714156271776158416435665779266710511651)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 35964847144501929 178948487443713678 68048656642413542 176981439860384234) (.w4 195697571418672314 176841458240529090 42577185619906170 304732618800956790)) (.seq (.w4 79626312209205462 197673591495400541 150240406481084010 5985430036873350) (.w4 637916466584866 12456043081957690 45388701152117434 35963000341598010))) (.seq (.seq (.w4 178953336530608514 79027559424136166 129973147176340910 176985481390265734) (.w4 105768266413316854 105486795592107914 108865070837991298 313076515062089626)) (.seq (.w4 176841458160834554 13444336456500410 133638961853038606 66082777125525847) (.w4 122378670253479878 150662537385810910 125047936327418170 128004862448699282)))) (.seq (.seq (.seq (.w4 133638961846095470 67485689496412190 130399873880102330 150942457516855674) (.w4 240878375717801190 214138120904968906 190214139598281122 34558662159569082)) (.seq (.w4 41309998373605034 228205852540338558 87751926474146510 134899294280027618) (.w4 137152588799483830 105491575968174242 253404378344392578 68189480040206010))) (.seq (.seq (.w4 215971230218258318 68931581695037050 4715854817336281 151648653194757974) (.w4 298020176627963846 151089074877307638 251012725856739818 100142331725815350)) (.seq (.w4 87754447688766578 121388160386665954 105766316359617722 68472110305183626) (.seq (.w4 133638961955145622 105491575935798838 313076515061303170 176841458160834554) (.w4 150351127469167598 296889741044163026 57215743994173946 67485689562988894)))))) (.seq (.seq (.seq (.seq (.w4 68189480035617214 215971230218258318 128006142432185978 133638961846095470) (.w4 137153288796967082 12174700060967106 134760734303257482 133356430406912822)) (.seq (.w4 71397416698050 46096155264090122 257206304850117926 217515704855108342) (.w4 184159614385592734 151509376022418398 68753761425493474 67767173063313310))) (.seq (.seq (.w4 134898967858973718 116182703034539958 67485689496412190 272120531638096878) (.w4 68189480040208322 215971230218258318 150101928103972474 107459623301517114)) (.seq (.w4 68048656642417082 130399873880102330 107492352147394938 13729754168100145) (.w4 107457683050009990 213996829528494266 68189480090669250 215971230218258318)))) (.seq (.seq (.seq (.w4 128006142432185978 150100076947509050 132513586144642347 157424435081318010) (.w4 100139319889597346 128005369473731566 68859096567323682 3456372909474258)) (.seq (.w4 100139269387000750 68189480035623302 133638961955145614 151085239372681410) (.w4 230748434645848278 242844630017707194 68472110383175718 105767501931808662))) (.seq (.seq (.w4 289289611786782602 67485689496411170 130399873880102330 272155024544567674) (.w4 230889116118488621 251011841156651778 71005879035436470 105491575890970514)) (.seq (.w4 313076515061303170 176841458160834554 492991571859875 17804711787169702) (.seq (.w4 132085223189184610 280001861163620770 230745750315014902 116182075985566426) (.w4 114634388815810730 67909065863268258 68330140199487366 150944862658305974))))))) (.seq (.seq (.seq (.seq (.seq (.w4 67627582468726814 215971230218258302 137154079175282298 181628693192936431) (.w4 253402454307312550 33147791054902315 298015207187225182 179234665638076858)) (.seq (.w4 134195271827000802 128004823996632826 67627582468726814 215971230218258302) (.w4 150664878057393786 149818447446974871 37085455750471958 257207017894511638))) (.seq (.seq (.w4 302519842092422534 126739728259810590 67909065862743954 215971230218258310) (.w4 285632129390153338 253402454303379158 197533621837074618 150240569704519714)) (.seq (.w4 131379306546270010 67767173027661698 195697554238278970 157418860213772994) (.w4 133638961954493346 148970745409864463 46100759708115334 210332934408832182)))) (.seq (.seq (.seq (.w4 125050728211223666 105491575890970514 313076515061303170 176841458160834554) (.w4 27518179876082670 148944663097318434 125049289264012726 313076515061827474)) (.seq (.w4 176841458160834554 124596029645070262 303081177183357994 193865892497662358) (.w4 267618753217495746 151509376022020878 134898959268777442 253406676229623350))) (.seq (.seq (.w4 195697537057885110 157418860213772994 181592964374926242 46099376528621674) (.w4 184162736742142958 115622334372713862 151510325221466818 297977743348144122)) (.seq (.w4 303363691306225150 42436899055407290 184156023610612878 285628809297333778) (.seq (.w4 150946434611089110 67909066024623138 114636519162840966 157420852941359010) (.w4 212588586988671906 151509749809089750 210335953892218874 244956899292515775)))))) (.seq (.seq (.seq (.seq (.w4 68190948920328994 133638961954490254 191476881401124346 68611623771510618) (.w4 157421471644325306 33464961510216610 130257117469802665 3590191266208270)) (.seq (.w4 148978081172626314 634613745516742 24418712315035650 71004436011619294) (.w4 128002822339366038 243268835405664450 105490480793326874 157420852940310402))) (.seq (.seq (.w4 115622334372713378 151510325221466818 33461358032656378 307162396647692957) (.w4 244116743503547086 249321006984401082 132083230218716114 243270557742465974)) (.seq (.w4 131103389409940926 68190772770441378 134899723785799566 289289813711593398) (.w4 67485689496411170 130399873880102330 117977278923739514 91553037072409066)))) (.seq (.seq (.seq (.w4 150099810646693842 151507812723265238 114632760945610042 313076515062351778) (.w4 176841458160834554 33989113948114662 340096725488829462 122934748044135678)) (.seq (.w4 100138835536449722 251009113798282026 189089674114179570 151650684757415226) (.w4 305478129702079786 289292949115831558 179234665527840962 110975145374452158))) (.seq (.seq (.w4 105484824202513838 114632743765216634 68472110305970082 128005360727164822) (.w4 241861984471289062 105768846156306386 313076515061565322 176841458160834554)) (.seq (.w4 73115318034140539 300552510700062762 118297330237245874 108018167884746010) (.seq (.w4 151510454005208282 119136489427372478 67626865036560274 215971230218258302) (.w4 134198591919820410 150099325327707366 73115318034139419 252807210))))))))
def a23 : List (Nat × Nat) := [(565,79763131983868703071191441051430830225),(195,42540184510207496132719151444673273891),(1901,42540427918933105902097514536911609891),(909,9335137992515709894691),(582,633901773564436769216554958883),(1928,544517920385543123160965544226620447981584)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 68189518642748961 215971230218258318 129413517315739258 192603039018032675) (.w4 107033538004978090 108020066109689062 129691881714452430 244534476512102646)) (.seq (.w4 73121408111939190 219764128617662506 81418894100602774 75367207852771218) (.w4 129410180042525890 227363557949117654 195697545648081854 157418860213772994))) (.seq (.seq (.w4 124066324839109538 213434266047547822 229198410951362878 302804435204640966) (.w4 184159047325255630 119137550297141458 67909065862743954 68330140199487366)) (.seq (.w4 130399873880102330 128004841075183994 128146063815412966 191158840044883506) (.w4 68753761533761950 237674528893634462 37085219425951793 340096738373731286)))) (.seq (.seq (.seq (.w4 216666744277244038 117448112116142278 313076515061827474 176841458160834554) (.w4 151222983418646698 52426692304995591 37655247729268366 213716475424739018)) (.seq (.w4 148971183369555642 190916139061289018 230320514033326690 151509513459143794) (.w4 68048656642410942 130399873880102330 151226526653813114 91553685505773110))) (.seq (.seq (.w4 128146085330882730 150943458197840150 132088851334399950 129133137595142330) (.w4 43841452291594050 212143520548126 52426318583234562 148971183523702210)) (.seq (.w4 179234807261765690 68048656613184610 130399873880102330 150100648221806970) (.seq (.w4 51023255986836462 34557772064198858 37649036984096883 285771582615523502) (.w4 220188398387665258 56513950822501974 57352521560032478 633320845280198)))))) (.seq (.seq (.seq (.seq (.w4 210764767649400278 179234807261757954 68191129268327522 215971230218258318) (.w4 134902279361597050 193870496729075882 210794188404098474 228918245831809641)) (.seq (.w4 101269940868422018 290277046376140938 132789108201429030 68191129259018686) (.w4 67485689496405902 195697545648081854 157418860213772994 128004862510306210))) (.seq (.seq (.w4 135182938233179366 127024677953278142 302624073272723738 130254059477861538) (.w4 150527769808541802 295344347570839638 131239891961192210 218640286205412382)) (.seq (.w4 195843901067562682 191336204148744086 289289195326344486 298016259485143234) (.w4 128145359474593982 179372722861444866 125048000881431522 105484824202513722)))) (.seq (.seq (.seq (.w4 114632743765216450 313076515062351778 176841458160834554 116182703050919654) (.w4 313778818494075050 239043893275596902 117171404382347230 67628411444339098)) (.seq (.w4 151224452101638014 119141312641306166 313076515061827474 176841458160834554) (.w4 117203238819007718 88315464941506721 199361264578920746 244959433399670254))) (.seq (.seq (.w4 230745750213559722 151510935037612230 79027735472441790 67627582342105354) (.w4 68611623771506558 134195263236803518 132364155546307814 150660535976396634)) (.seq (.w4 68048656597587906 130399873880102330 49611358526837114 150941061607002314) (.seq (.w4 81456367715553082 149960366123454645 20621995571223774 41588303630238846) (.w4 302655992337596806 108301545579025894 68048656632449530 130399873880102330))))))) (.seq (.seq (.seq (.seq (.seq (.w4 132364155571212666 49611358529323990 137153288757907658 643696596062346) (.w4 222585608559464646 197246074690931210 150102151436240146 66220495239709182)) (.seq (.w4 298012763435503818 197283320665277398 129133352185041073 182190234385586322) (.w4 20627433112408230 33989368510748322 45538956272010078 132513586049389958))) (.seq (.seq (.w4 150660613040444902 179234665522992242 68048656613184610 130399873880102330) (.w4 150100076991156602 114916344826495486 128005360879077210 116745485584733671)) (.seq (.w4 217656274730818590 68048656639003070 27797412763703339 179093923712926766) (.w4 26250301297427179 45538956272009986 184019886257017030 68048656639004882)))) (.seq (.seq (.seq (.w4 130399873880102330 17948610512621946 151224452126936890 212588586002124342) (.w4 285773446631593830 68189991161370526 67485689496405902 130399873880102330)) (.seq (.w4 298013652539216250 212764478697050314 132365164728230445 40154764903122778) (.w4 127861277474882450 151090930358878230 150241845142037038 212728723085265442))) (.seq (.seq (.w4 179512060160311394 100143495576098754 151513000869434854 195697554238277602) (.w4 157418860213772994 150100076951442338 114916344826495486 71041286783307978)) (.seq (.w4 150667223047152057 249323867385828798 196267668359155382 119138100112332230) (.seq (.w4 67627582296098706 68611623771506558 195697562828475414 157418860213772994) (.w4 127019128861823906 268740628598265287 219202458626759358 197669811831246562)))))) (.seq (.seq (.seq (.seq (.w4 118720294258677230 305479937824984346 265087887825112070 176983011694937474) (.w4 151509371727320174 119136489429601762 68190699790862534 67485689496405902)) (.seq (.w4 105766316359617722 313076515061565322 176841458160834554 148974177045253862) (.w4 196122300712947226 137152588815863978 62001096938720450 26389092963124154))) (.seq (.seq (.w4 184159601307616278 179093923744388074 84938588611645614 232574444213701874) (.w4 134899938708753814 34518926080412902 27835423225741446 305476458812742353)) (.seq (.w4 90427407644036386 265083665762943766 135041496467574982 125049882107381730) (.seq (.w4 68048656642411730 195697571418672314 157418860213772994 116182913488458658) (.w4 148974138392645802 198797455635942611 293093449688618318 87755555887453498))))) (.seq (.seq (.seq (.w4 128145578509798882 302100678019222054 289295156729021826 128144552165707970) (.w4 151508452544942270 68048656634809826 114632743765216182 67909065863268258)) (.seq (.w4 215971230218258310 151227828010815098 111011274631089718 149822819578611893) (.w4 240878823714786790 90427927365095598 118718099598412326 190213349324557594))) (.seq (.seq (.w4 251009921229988330 303508002399263482 67767173105914994 79027735468641762) (.w4 68048656640838666 134195289007393978 110974599905349370 67627582502146218)) (.seq (.w4 215971230218258302 45674711744319098 137152588815864002 129132741481041090) (.seq (.w4 257199484482950978 46092865371701994 52565454048396018 151083250862196178) (.w4 123834050 0 0 0))))))))
def a24 : List (Nat × Nat) := [(1928,515045322516465967765447049251),(1515,91057330917005382103136986265380069420),(1688,181107915327460032596651482527851483202171010110537862),(1564,94905362722606416618930205),(816,76473450322068468203356195),(1546,526799145737919312552772401353460618117226),(186,6125782928911477602197078207127569),(711,46408141014959863659300473533829379834184306081898),(2014,91061894459166506181798217934448115756),(788,76473450322074515517308963),(2156,633901773564454813851634204707),(944,1963369776041102448077470540251819495270910014966700943614348116933482782754738682359379864712408337112891409)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 195842011306200769 184160808285441070 87754447692829806 67627582296098706) (.w4 68330140199487358 130399873880102330 134900978004595066 150099918006979814)) (.seq (.w4 135182963960255470 150800779384267030 128005360884190778 220858109430665018) (.w4 230324151947564358 117449069804067634 116182891952015250 68753761527341546))) (.seq (.seq (.w4 261673218079524766 57633150626497722 90428421170331782 151084998950984094) (.w4 179513975810626674 128005360742106386 128146085312007994 134765407315501334)) (.seq (.w4 68191129363746254 101264739706013582 105491575967386706 313076515061303170) (.w4 176841458160834554 122518660376073199 302235309116919195 225954039750793842)))) (.seq (.seq (.seq (.w4 132648821684241438 190210510241338350 127020185575686666 45678577194176058) (.w4 176983011712114718 68191129327703142 67485689496405902 130399873880102330)) (.seq (.w4 151226548128649594 114916344795958838 105522512580381502 192320438679571413) (.w4 132507611690898782 40180589572298075 32306188010849434 52992193676247058))) (.seq (.seq (.w4 182191454096656458 307725771798022278 201610517432964394 151646200663053658) (.w4 135182233892364566 77760140399416434 67485689467833314 187676531071847654)) (.seq (.w4 18369628914780114 114635265112084670 68048656595355554 157421471644325306) (.seq (.w4 193869869637768098 132513586049385742 137152588815862710 53130017905282242) (.w4 66218545383932674 90432931030958826 133216689348747818 18371845186721378)))))) (.seq (.seq (.seq (.seq (.w4 114635265112084670 68048656595355554 157421471644325306 193869869637768098) (.w4 132513586049385742 137152588815862710 64820231734398146 66218545201218290)) (.seq (.w4 238629506239628010 116181474720419214 18369628877687614 114635265112084670) (.w4 68048656595355554 157421471644325306 45532556911252386 105486791516033222))) (.seq (.seq (.w4 114916344806969546 122655004017069027 130396549471604114 105487371346188282) (.w4 28500322829372387 223988310619653150 41447991416264746 52987666513855218)) (.seq (.w4 70441791005328850 18370286224085190 68753761576489150 137152588815861662) (.w4 187679172586572994 119983336776077522 124486184935823130 125048477584395234)))) (.seq (.seq (.seq (.w4 313076515061827474 176841458160834554 150099918006979814 238621211637944058) (.w4 133208035063562994 222018892167709862 135182234050828058 193867279731068370)) (.seq (.w4 302801308394652170 132512997563763774 137152069078289334 184159584203771074) (.w4 125047936456922210 68753761375815570 215971230218258334 134902279361597050))) (.seq (.seq (.w4 347940934691524810 26247685484382002 18370191623786670 302801316891395930) (.w4 222018890927935690 211125599012322 183597450210771714 151645797185783603)) (.seq (.w4 230466216498106530 41171618916797218 201610998306242790 133209525229518858) (.seq (.w4 133354347270702254 222019519114322474 151509509164176498 68048656647916278) (.w4 130399873880102330 193870007100313978 66217548846138146 151231672000644522))))))) (.seq (.seq (.seq (.seq (.seq (.w4 98766438849515102 176981963634713057 245948100344710195 37796822592062358) (.w4 68048656603878310 130399873880102330 148974671005553018 127863665569203251)) (.seq (.w4 150381371449741526 257905478271045770 181763211390816442 343194268956693538) (.w4 9923257964889674 11752342673491538 351863062593766 52707806444322822))) (.seq (.seq (.w4 51020352497190358 184019671407593306 68191129357587430 215971230218258318) (.w4 134198591919820410 193869431532097274 28221910408958150 128005360618637758)) (.seq (.w4 232575977516993271 232607760195325690 292105229177789493 150668709144757274) (.w4 110274919682870050 68048656647917778 130399873880102330 302800823087337850)))) (.seq (.seq (.seq (.w4 100319739536805558 340092890083033809 178953336441995358 18367103493411814) (.w4 56789305298428307 232568701777674946 184019727178205986 125049882106991590)) (.seq (.w4 313076515061827474 176841458160834554 87753824877219558 100319739526581942) (.w4 13582458453955589 3308080471801874 98730408384201726 178953113096487434))) (.seq (.seq (.w4 128005360772518886 28257094580768398 191195603923444361 187818054647487502) (.w4 52712319499472098 307723804677177354 183597450357445638 84093464730961263)) (.seq (.w4 150520850554357842 32300213642793082 48913383349617546 308713704673186006) (.seq (.w4 196546841185950614 24425296560980766 60171974326161582 25404381566928478) (.w4 35958980494819346 179234807256913010 84233686906639462 134196096460064642)))))) (.seq (.seq (.seq (.seq (.w4 187816856244391674 193869118102637794 298013188579724978 28222051961474586) (.w4 126736202124561594 67907914811641146 215971230218258310 130397906658201978)) (.seq (.w4 151226475231514822 24700160547851830 56928432204097050 178953113073943238) (.w4 183597523371758506 24700160428314254 57069169692452378 178953113074074314))) (.seq (.seq (.w4 183597523371758506 42156380693171854 52565578798268426 148972772469047302) (.w4 298013652422037170 28222051961474586 67767173105914978 68048656649489722)) (.seq (.w4 195697571418672314 157418860213772994 151226548088935330 151085235031707190) (.seq (.w4 256600487981949342 68048656632061262 33538763004908986 34833539857581834) (.w4 150241858027592594 242007609631771982 191200474486476986 179377649347925254))))) (.seq (.seq (.seq (.w4 67907897631249382 68753761423394694 187816856247273374 282816095514988742) (.w4 298015172912287482 125048623604373970 137154654617667474 157418924719152462)) (.seq (.w4 215971230177104802 31596503637921402 151649237308606078 76779036649130058) (.w4 272687351252322434 90850620982894210 30899457303715982 104925263081833206))) (.seq (.seq (.w4 72271030373910690 68611623741885754 298015598076432102 151511961553410514) (.w4 229196830330262766 105768266492743878 192464135353730954 128145600137073998)) (.seq (.w4 100704710362467554 195697554238279138 157418860213772994 150487527002674082) (.seq (.w4 175719221794114390 150242635654040086 26534391937831818 52430098153935762) (.w4 184784390 0 0 0))))))))
def a25 : List (Nat × Nat) := [(623,9335137978763224383523),(919,37222440794739894793297852231288381457),(460,6146124745733261245167361654546464),(1652,691496143857761467499810874978233748701322),(2148,37220980270591460907755251213187391505),(902,49696743034476631658355248353149538236722811519110),(347,174240690659728839218614896196158138613789),(28,705104279325904538808066629635230050517008),(29,713271056132007061931187620213592487591952),(200,626470505223100034638420647971),(1875,23112693358530358090561235702612447946379747213446),(957,5132046379694514856408132836982819),(923,86404951772407386502886265797988646947),(1409,24506277214913419583358005813109403474652440347585072117665483006067716169441326495043471582453777)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 65940901515695965 87751900669741990 67767173063318234 130399873880102330) (.w4 51021250261225850 137152588815864006 150379069339636635 175575404900977998)) (.seq (.w4 174449449181320058 172901293858558802 171493876023890726 169804974622577406) (.seq (.w4 168397552492942030 171353095581930154 181767785687096278 56652399067075634) (.w4 30048735864624134 167692683777869010 166709445660054162 165441979335381626)))) (.seq (.seq (.w4 164175303284298326 171775088999600690 242849625140957726 230604248216703802) (.seq (.w4 178952829780302194 183738260860113898 105767635022058358 68472110305183626) (.w4 162345655804299158 161078979753218558 160093787268911578 158967853001413054))) (.seq (.w4 157841918733652382 158405444212430186 87753919480009642 282817585809789742) (.seq (.w4 116045719348252410 232577794147946042 68191129289296686 151227042067449742) (.w4 132513586154507830 313075166543417722 134761885445462010 52958221317509310))))) (.seq (.seq (.seq (.w4 248332889513592294 181908750789447286 307725290830633870 133216689464349994) (.seq (.w4 134761898384103010 298013188763881274 110270895438895570 77762086019601522) (.w4 195697554238279138 157418860213772994 128005360727167906 151087610174966206))) (.seq (.w4 150804129463869854 53137753144132386 251146595581493970 131383043269919718) (.seq (.w4 191200534666746718 179234652642940514 68190948914434258 68611623771506574) (.w4 130399873880102330 151226548128649594 116043790864551478 132513586049389958)))) (.seq (.seq (.w4 148971492705504826 56647570456152226 306455900244739678 178953336425218142) (.seq (.w4 131102573354751086 291542278063752166 68189724852682898 215971230218258318) (.w4 291578288273165946 44974885565039849 211125600322490 291538490984432386))) (.seq (.w4 134057042583553090 266636081826832662 219199185849486334 184019671363814374) (.seq (.w4 67485689564959718 68048656642410618 128005360727166694 128147399573047742) (.w4 77762008565485758 227367032543451506 187820008811337198 195697545648081854)))))) (.seq (.seq (.seq (.seq (.w4 157418860213772994 227400640803836834 16540600009822369 250732998858968694) (.seq (.w4 44967244752688162 634643734136098 184155817434480646 183597669394222714) (.w4 157419504549304314 151087610241684386 149010362142499230 149819241873872781))) (.seq (.w4 151507851146756230 68048656605055098 195697562828475414 157418860213772994) (.seq (.w4 302801317018669986 95635698726178486 131379280848162998 25685388464424010) (.w4 51019098456659158 266495387337691310 197532003566684942 187820008841745874)))) (.seq (.seq (.w4 28222468592044194 151509371727320178 68191180842666918 87753730403141518) (.seq (.w4 132513586133930182 195697545648081854 157418860213772994 233417721224598434) (.w4 104920985163075746 128005360643936058 132789696748785862 114634728259128254))) (.seq (.w4 119138151574734754 67767173028186002 157421471644325306 38953079330640802) (.seq (.w4 300828393820197077 240455760791930662 184018292790467050 72272516417784742) (.w4 134898942088382390 298017573860871394 68753761436110362 68190948916004766))))) (.seq (.seq (.seq (.w4 195697545648080782 176841458240529090 91835121841017042 151225658948128570) (.seq (.w4 132513586049388086 288302757229267507 27373808844473798 35114748543828914) (.w4 181345800781631674 65518805074904650 46234002296735202 775080558920874))) (.seq (.w4 27092797584769042 128142670729904886 184019740127073394 134198660663677926) (.seq (.w4 116040737183174394 194716261703030150 128005360643936058 132789696748785862) (.w4 114634728259128254 119138151574734754 67767173028186002 157421471644325306)))) (.seq (.seq (.w4 131241687319647138 219480128160960147 66218085652169470 151226436435253174) (.seq (.w4 151087640213392950 105768274918973718 68753761435853214 68190948916004766) (.w4 195697545648080782 176841458240529090 51971298057588946 52993168611284014))) (.seq (.w4 211125599012130 176842274108015362 79310145778193506 259876301543514874) (.seq (.w4 59750169866994582 70379495948518 52006442628613594 56652386203271862) (.w4 46234002406972722 184155405115655338 5235 0)))))))
def a26 : List (Nat × Nat) := [(127,321247159679170637676773382231296594649105),(2071,36890133842843550149756430776325660687),(1058,412458454329451748591618927536442060636195),(1333,4422072909465583284878247486316559),(751,76473450344616703447072803),(926,5132046387854764138740351930490909),(1304,412459449688448013410016452081189612945437),(1308,3371883263000794126856678046241713262002941620900957287190931037530632506790590102270466035591931116162275985069245160987906064092185088901840420868)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 39 then (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x27ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c4428074b8e911d1e39ec7348e281b1e2b7c5478a8d150e2a0c53c8a7714d429945218a3f133826584b6095a125c1c8038985b30afe14f029d85380a6e142c1fb83f306d20c4c158029d028204b400b0014 else 0x286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f7) else (if page < 3 then 0x28ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437 else 0x296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c1477)) else (if page < 6 then (if page < 5 then 0x29ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7 else 0x2a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f7) else (if page < 7 then 0x2aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c1537 else (if page < 8 then 0x2b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac215832b045604ac0157f2afc55f4abe157b2af455e4abc1577 else 0x2bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b8)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x2c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f8 else 0x2cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c9638) else (if page < 12 then 0x2d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c9678 else (if page < 13 then 0x2dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b8 else 0x2e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f8))) else (if page < 16 then (if page < 15 then 0x2eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c9738 else 0x2f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc9778) else (if page < 17 then 0x2fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b8 else (if page < 18 then 0x306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f8 else 0x30ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c30966128c249848308e6118c22984430866108c209840307e60f8c1e983c307660e8c1c9838))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c42988431066208c40988030fe61f8c3e987c30f661e8c3c9878 else 0x31ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8) else (if page < 22 then 0x326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910321e6438c86990c32166428c849908320e6418c82990432066408c80990031fe63f8c7e98fc31f663e8c7c98f8 else (if page < 23 then 0x32ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c32966528ca49948328e6518ca2994432866508ca09940327e64f8c9e993c327664e8c9c9938 else 0x336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c33366668ccc9998332e6658cca999433266648cc89990331e6638cc6998c33166628cc49988330e6618cc2998433066608cc0998032fe65f8cbe997c32f665e8cbc9978))) else (if page < 26 then (if page < 25 then 0x33ee67d8cfa99f433e667c8cf899f033de67b8cf699ec33d667a8cf499e833ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0339e6738ce699cc33966728ce499c8338e6718ce299c433866708ce099c0337e66f8cde99bc337666e8cdc99b8 else 0x346e68d8d1a9a34346668c8d189a30345e68b8d169a2c345668a8d149a28344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18342e6858d0a9a1434266848d089a10341e6838d069a0c34166828d049a08340e6818d029a0434066808d009a0033fe67f8cfe99fc33f667e8cfc99f8) else (if page < 27 then 0x34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b2695cd2b1a5534a86948d289a50349e6938d269a4c34966928d249a48348e6918d229a4434866908d209a40347e68f8d1e9a3c347668e8d1c9a38 else (if page < 28 then 0x35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a else 0x35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x36746ce4d9c1b37366c6cd4d9a1b3336646cc4d981b2f365c6cb4d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a36326c60d8b9b16362a6c50d899b1236226c40d879b0e361a6c30d859b0a36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa else 0x36f46de4dbc1b7736ec6dd4dba1b7336e46dc4db81b6f36dc6db4db61b6b36d46da4db41b6736cc6d94db21b6336c46d84db01b5f36bc6d74dae1b5b36b46d64dac1b5736ac6d54daa1b5336a46d44da81b4f369c6d34da61b4b36946d24da41b47368c6d14da21b4336846d04da01b3f367c6cf4d9e1b3b) else (if page < 32 then 0x37746ee4ddc1bb7376c6ed4dda1bb337646ec4dd81baf375c6eb4dd61bab37546ea4dd41ba7374c6e94dd21ba337446e84dd01b9f373c6e74dce1b9b37346e64dcc1b97372c6e54dca1b9337246e44dc81b8f371c6e34dc61b8b37146e24dc41b87370c6e14dc21b8337046e04dc01b7f36fc6df4dbe1b7b else (if page < 33 then 0x37f46fe4dfc1bf737ec6fd4dfa1bf337e46fc4df81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd737ac6f54dea1bd337a46f44de81bcf379c6f34de61bcb37946f24de41bc7378c6f14de21bc337846f04de01bbf377c6ef4dde1bbb else 0x387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f383c7074e0e1c1b38347064e0c1c17382c7054e0a1c1338247044e081c0f381c7034e061c0b38147024e041c07380c7014e021c0338047004e001bff37fc6ff4dfe1bfb))) else (if page < 36 then (if page < 35 then 0x38f471e4e3c1c7738ec71d4e3a1c7338e471c4e381c6f38dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c5738ac7154e2a1c5338a47144e281c4f389c7134e261c4b38947124e241c47388c7114e221c4338847104e201c3f387c70f4e1e1c3b else 0x397672e8e5c9cb8396e72d8e5a9cb4396672c8e589cb0395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98392e7258e4a9c9439267244e481c8f391c7234e461c8b39147224e441c87390c7214e421c8339047204e401c7f38fc71f4e3e1c7b) else (if page < 37 then 0x39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc439867308e609cc0397e72f8e5e9cbc else (if page < 38 then 0x3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d043a067408e809d0039fe73f8e7e9cfc else 0x3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d503a9e7538ea69d4c3a967528ea49d483a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c)))))) else (if page < 58 then (if page < 48 then (if page < 43 then (if page < 41 then (if page < 40 then 0x3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89db03b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d943b267648ec89d903b1e7638ec69d8c3b167628ec49d883b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c else 0x3bf677e8efc9df83bee77d8efa9df43be677c8ef89df03bde77b8ef69dec3bd677a8ef49de83bce7798ef29de43bc67788ef09de03bbe7778eee9ddc3bb67768eec9dd83bae7758eea9dd43ba67748ee89dd03b9e7738ee69dcc3b967728ee49dc83b8e7718ee29dc43b867708ee09dc03b7e76f8ede9dbc) else (if page < 42 then 0x3c7878ecf1d1e393c7078dcf1b1e353c6878ccf191e313c6078bcf171e2d3c5878acf151e293c50789cf131e253c48788cf111e213c40787cf0f1e1c3c367868f0c9e183c2e7858f0a9e143c267848f089e103c1e7838f069e0c3c167828f049e083c0e7818f029e043c067808f009e003bfe77f8efe9dfc else 0x3cfa79ecf3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e653cc8798cf311e613cc0797cf2f1e5d3cb8796cf2d1e593cb0795cf2b1e553ca8794cf291e513ca0793cf271e4d3c98792cf251e493c90791cf231e453c88790cf211e413c8078fcf1f1e3d)) else (if page < 45 then (if page < 44 then 0x3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f5a1eb33d647ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea73d4c7a94f521ea33d447a84f501e9f3d3c7a74f4e1e9b3d347a64f4c1e973d2c7a54f4a1e933d247a44f481e8f3d1c7a34f461e8b3d147a24f441e873d0c7a14f419e823d027a00f3f9e7e else 0x3dfc7bf4f7e1efb3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf3dbc7b74f6e1edb3db47b64f6c1ed73dac7b54f6a1ed33da47b44f681ecf3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf) else (if page < 46 then 0x3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f273e4c7c94f921f233e447c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f173e2c7c54f8a1f133e247c44f881f0f3e1c7c34f861f0b3e147c24f841f073e0c7c14f821f033e047c04f801eff else (if page < 47 then 0x3f027e00fbf9f7e3efa7df0fbd9f7a3ef27ddcfbb1f753ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f683ecc7d94fb21f633ec47d84fb01f5f3ebc7d74fae1f5b3eb47d64fac1f573eac7d54faa1f533ea47d44fa81f4f3e9c7d34fa61f4b3e947d24fa41f473e8c7d14fa21f433e847d04fa01f3f else 0x3f8a7f10fe19fc23f827f00fdf9fbe3f7a7ef0fdd9fba3f707edcfd99fb23f627ec0fd79fae3f5a7eb0fd59faa3f527ea0fd39fa63f4a7e90fd19fa23f427e80fcf9f9e3f3a7e70fcd9f9a3f327e60fcb9f963f2a7e50fc99f923f227e40fc79f8e3f1a7e30fc59f8a3f127e20fc39f863f0a7e10fc19f82)))) else (if page < 53 then (if page < 50 then (if page < 49 then 0x400a8011001a00240028000fff9ffe3ffa7ff0ffd9ffa3ff27fe0ffb9ff63fea7fd0ff99ff23fe27fc0ff79fee3fda7fb0ff59fea3fd27fa0ff39fe63fca7f90ff19fe23fc27f80fef9fde3fba7f70fed9fda3fb27f60feb9fd63faa7f50fe99fd23fa27f40fe79fce3f9a7f30fe59fca3f927f20fe39fc6 else 0x408e8119022a04440868109020a040407e80f901ea03c407680e901ca038406e80d901aa034406680c9018a02f405c80b5015a02a405280a1013a026404a8091011a0224042808100fa01e403a807100da01a4032806100ba016402a8051009a01240228041007a00e401a8031005a00a40128021003a006) else (if page < 51 then 0x410e8219042a08441068209040a08040fe81f903ea07c40f681e903ca07840ee81d903aa07440e681c9038a07040de81b9036a06c40d681a9034a06840ce8199032a06440c68189030a06040be817902ea05c40b6816902ca05840ae815902aa05440a68149028a050409e8139026a04c40968129024a048 else (if page < 52 then 0x4190831d06320c54188830d06120c1418082fd05f20bd417882ed05d20b9417082dd05b20b5416882cd05920b1416082bd05720ad415882ad05520a94150829d05320a541468289050a0a0413e827904ea09c4136826904ca098412e825904aa09441268249048a090411e8239046a08c41168229044a088 else 0x42128421083a106420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee41da83b1075a0ea41d283a1073a0e641ca8391071a0e241c2838106fa0de41ba837106da0da41b0835d06b20d541a8834d06920d141a0833d06720cd4198832d06520c9))) else (if page < 55 then (if page < 54 then 0x429285210a3a146428a85110a1a1424282850109fa13e427a84f109da13a427284e109ba136426a84d1099a132426284c1097a12e425a84b1095a12a425284a1093a126424a8491091a1224242848108fa11e423a847108da11a4232846108ba116422a8451089a11242228441087a10e421a8431085a10a else 0x431286210c3a186430a86110c1a182430286010bfa17e42fa85f10bda17a42f285e10bba17642ea85d10b9a17242e285c10b7a16e42da85b10b5a16a42d285a10b3a16642ca85910b1a16242c285810afa15e42ba85710ada15a42b285610aba15642aa85510a9a15242a285410a7a14e429a85310a5a14a) else (if page < 56 then 0x439487250e421c7438c87150e221c3438487050e021bf437c86f50de21bb437486e50dc21b7436c86d50da21b3436486c50d821af435c86b50d621ab435486a50d421a7434c86950d221a3434486850d0219f433c86750cda19a433286610cba196432a86510c9a192432286410c7a18e431a86310c5a18a else (if page < 57 then 0x441488251042207440c881510222034404880510021ff43fc87f50fe21fb43f487e50fc21f743ec87d50fa21f343e487c50f821ef43dc87b50f621eb43d487a50f421e743cc87950f221e343c487850f021df43bc87750ee21db43b487650ec21d743ac87550ea21d343a487450e821cf439c87350e621cb else 0x44968929124a248448c8915122224344848905120223f447c88f511e223b447488e511c2237446c88d511a2233446488c5118222f445c88b5116222b445488a51142227444c8895112222344448885110221f443c887510e221b4434886510c2217442c885510a221344248845108220f441c8835106220b))))) else (if page < 68 then (if page < 63 then (if page < 60 then (if page < 59 then 0x45168a29144a288450e8a19142a28445068a09140a28044fe89f913ea27c44f689e913ca27844ee89d913aa27444e689c9138a27044de89b9136a26c44d689a9134a26844ce8999132a26444c68989130a26044be897912ea25c44b6896912ca25844ae895912aa25444a68949128a250449e8939126a24c else 0x45968b29164a2c8458e8b19162a2c445868b09160a2c0457e8af915ea2bc45768ae915ca2b8456e8ad915aa2b445668ac9158a2b0455e8ab9156a2ac45568aa9154a2a8454e8a99152a2a445468a89150a2a0453e8a7914ea29c45368a6914ca298452e8a5914aa29445268a49148a290451e8a39146a28c) else (if page < 61 then 0x461a8c31185a30a46128c21183a306460a8c11181a30246028c0117fa2fe45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ed45d88bad17522e945d08b9d17322e545c88b8d17122e145c08b7d16f22dc45b68b6916ca2d845ae8b5916aa2d445a68b49168a2d0459e8b39166a2cc else (if page < 62 then 0x46a08d3d1a7234c46968d291a4a348468e8d191a2a34446868d091a0a340467e8cf919ea33c46768ce919ca337466c8cd519a233346648cc5198232f465c8cb5196232b46548ca51942327464c8c95192232246428c8118fa31e463a8c7118da31a46328c6118ba316462a8c51189a31246228c41187a30e else 0x47208e3d1c7238d47188e2d1c5238947108e1d1c3238547088e0d1c1238147008dfd1bf237d46f88ded1bd237946f08ddd1bb237546e88dcd1b9237146e08dbd1b7236d46d88dad1b5236946d08d9d1b3236546c88d8d1b1236146c08d7d1af235d46b88d6d1ad235946b08d5d1ab235546a88d4d1a92351))) else (if page < 65 then (if page < 64 then 0x47a48f451e823cf479c8f351e623cb47948f251e423c7478c8f151e223c347848f051e023bf477c8ef11dda3ba47728ee11dba3b6476a8ed11d9a3b247628ec11d7a3ae475a8eb11d5a3aa47528ea11d3a3a6474a8e911d1a3a247428e811cfa39e473a8e711cda39a47328e611cba39547288e4d1c92391 else 0x48249045208240f481c9035206240b481490252042407480c901520224034804900520023ff47fc8ff51fe23fb47f48fe51fc23f747ec8fd51fa23f347e48fc51f823ef47dc8fb51f623eb47d48fa51f423e747cc8f951f223e347c48f851f023df47bc8f751ee23db47b48f651ec23d747ac8f551ea23d3) else (if page < 66 then 0x48a49145228244f489c9135226244b489491252242447488c9115222244348849105220243f487c90f521e243b487490e521c2437486c90d521a2433486490c5218242f485c90b5216242b485490a52142427484c9095212242348449085210241f483c907520e241b4834906520c2417482c905520a2413 else (if page < 67 then 0x492c9255249a49249229241247a48e491a9231245a48a4912921d24324854908920d2412481490091fd23f247d48f691e923ca47848ee91d923aa47448e691c9238a47048de91b9236a46c48d491a5234246748cc9195232246348c49185230245f48bc917522e245b48b4916522c245748ac915522a2453 else 0x49b2936126ba4d649aa9351269a4d249a29341267a4ce499a9331265a4ca49929321263a4c6498a9311261a4c24982930125fa4be497a92f125da4ba497292e125ba4b6496a92d1259a4b0495e92b9256a4ac495492a525424a7494c929525224a349449285250249f493c927524e249b4934926524c2497)))) else (if page < 73 then (if page < 70 then (if page < 69 then 0x4a36946928ca5184a2e945928aa5144a249445288250f4a1c9435286250b4a14942528425074a0c941528225034a04940528024ff49fa93f127da4fa49f293e127ba4f649ea93d1279a4f249e293c1277a4ee49da93b1275a4ea49d293a1273a4e649ca9391271a4e249c2938126fa4de49ba937126da4da else 0x4abc95752ae255b4ab495652ac25574aac95552aa25534aa495452a8254f4a9c95352a6254b4a9295212a3a5464a8a95112a1a5424a82950129fa53e4a7a94f129da53a4a7294e129ba5364a6a94d1299a5324a6294c1297a52e4a5a94b1295a52a4a5294a1293a5264a4a9491291a5224a3e947928ea51c) else (if page < 71 then 0x4b4696892d0a5a04b3c96752ce259b4b3296612cba5964b2696492c8a5904b1e96392c6a58c4b1696292c4a5884b0e96192c2a5844b0696092c0a5804afc95f52be257b4af495e52bc25774aec95d52ba25734ae495c52b8256f4adc95b52b6256b4ad495a52b425674acc95952b225634ac495852b0255f else (if page < 72 then 0x4bd0979d2f325e54bc8978d2f125e14bc0977d2ef25dd4bb8976d2ed25d94bb0975d2eb25d54ba8974d2e925d14ba0973d2e725cd4b98972d2e525c94b90971d2e325c54b88970d2e125c14b8096fd2df25bd4b7896ed2dd25b94b7096dd2db25b54b6896cd2d925b14b6096bd2d725ad4b5896ad2d3a5a5 else 0x4c6a98d1319a6324c6298c1317262d4c5698a5313a6264c48988d31126214c40987d30f261d4c38986930ca6184c2e985930aa6144c269849308a6104c1e9839306a60c4c149821303a6064c0a9811301a6024c0298012ffa5fe4bfa97f12fda5fa4bee97d92fa25f24be297bd2f725ed4bd897ad2f525e9))) else (if page < 75 then (if page < 74 then 0x4d1a9a31345a6894d109a1d34326854d089a0d34126814d0099fd33f267d4cf899ed33d26794cee99d933aa6744ce699c9338a66d4cd899a933326654cc8998d331265e4cb6996932ca6584caa9951329a6524ca0993d326a64a4c929921323a6464c88990d32126414c8098fd31f263c4c7698e531c2637 else 0x58b2c229844af3c603cb5b137da6df4db29b6136ba6d64daa9b51369a6d24da09b3d36726cd4d969b21363a6c54d809afd35f26bc4d769ae935ca6b84d6e9ad935aa6b44d669ac9358a6b04d5e9ab535626ab4d549aa535426a74d4c9a9535226a34d449a85350269f4d3a9a7134ba6954d289a4d348a68e) else (if page < 76 then 0x5f24a3057f5293c5fcaba9d86c2a1c5992aa858392d7b5990b88582cb0395a70bdf13feb0ce60609fbd455ae885d949eb54e0a9d354eabc1d8122f1d53c8a901521291f60e0be653ec29f44f24acad3e1a95b52aab64d53bada152eaa5e13b4a9695e96b69585ead4b5b48b91982228ae6104c13987b2e98 else (if page < 77 then 0x546ab1ed5b42f5d4f8aba653b1a7625142ab317d52dba5224ab754daaf24541aa0016a82d625bbcb4c57672ad35d66a0254bdaf8a4f7eac55469aca651c2b81d75c2ad54eb6b109749aea85da49e6985c30b0523cbed5720aefd5f189ff9485a9025ce8b41581d2d8e5c68a441815a9e65f6ebf3d3efb05c else 0xb18962f2ae4)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10054 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-10054)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 3, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4931) : wantedMask i=outRhs i := by
  by_cases he0_39 : i<2496
  · by_cases he0_19 : i<1216
    · by_cases he0_9 : i<576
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
            · by_cases he7_8 : i<512
              · have h := outPg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
              · have h := outPg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
      · by_cases he9_14 : i<896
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
            · by_cases he12_13 : i<832
              · have h := outPg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · have h := outPg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
        · by_cases he14_16 : i<1024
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
    · by_cases he19_29 : i<1856
      · by_cases he19_24 : i<1536
        · by_cases he19_21 : i<1344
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
            · by_cases he27_28 : i<1792
              · have h := outPg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
              · have h := outPg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
      · by_cases he29_34 : i<2176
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
            · by_cases he37_38 : i<2432
              · have h := outPg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := outPg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
  · by_cases he39_58 : i<3712
    · by_cases he39_48 : i<3072
      · by_cases he39_43 : i<2752
        · by_cases he39_41 : i<2624
          · by_cases he39_40 : i<2560
            · have h := outPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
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
        · by_cases he43_45 : i<2880
          · by_cases he43_44 : i<2816
            · have h := outPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := outPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
          · by_cases he45_46 : i<2944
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
      · by_cases he48_53 : i<3392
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
            · by_cases he56_57 : i<3648
              · have h := outPg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
              · have h := outPg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
    · by_cases he58_68 : i<4352
      · by_cases he58_63 : i<4032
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
            · by_cases he61_62 : i<3968
              · have h := outPg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := outPg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
        · by_cases he63_65 : i<4160
          · by_cases he63_64 : i<4096
            · have h := outPg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
            · have h := outPg64 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
          · by_cases he65_66 : i<4224
            · have h := outPg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
            · by_cases he66_67 : i<4288
              · have h := outPg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · have h := outPg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
      · by_cases he68_73 : i<4672
        · by_cases he68_70 : i<4480
          · by_cases he68_69 : i<4416
            · have h := outPg68 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
            · have h := outPg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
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
            · by_cases he76_77 : i<4928
              · have h := outPg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := outPg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1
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
