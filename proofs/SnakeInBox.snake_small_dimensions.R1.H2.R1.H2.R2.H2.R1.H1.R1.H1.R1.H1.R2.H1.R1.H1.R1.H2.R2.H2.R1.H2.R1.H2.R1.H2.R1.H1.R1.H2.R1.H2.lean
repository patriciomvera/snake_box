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
def prevDec (w : Nat) : Nat := (List.range 38).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x3100b502cc0b202b80ad029c0a602900a2026809502500930248091024008d02280890220087021808001fc07e01f007a01d807201c406c01a0063017c05e01740590160057015805501500530148051013c04d012c04a012404800c002f00b802b00a8024006c01a00640180058014 else (if page < 2 then 0x618185061018306001520544150053814d052c14505101430508141050013f04f813d04ec13a04e413804dc13504d013104c012c0498124048c11a0460112043410c04241060414103040810103fc0f603c00ec03ac0ea039c0e603900dc03640d603540d303480d003300cb03200c5 else 0x8ec23a08e423808d423408cc23108c0210083c20e082c208081c203080820108001ff07f81fd07f01fb07e81f907e01f707d81f407cc1f207c41f007bc1ee07b41eb07a81e9079c1e507901e307801d5072c1ca07241c707181c4070c1c207041c006f81bc064018f063818d063018b)) else (if page < 5 then (if page < 4 then 0xb202c70b182c50b102b60ad42b40ac82b10ac02af0ab82ad0ab02ab0aa82a90aa02a70a982a50a902a30a882a10a8029f0a7829d0a7029a0a602970a5029309c427009bc26e09b426a09a4268099c2660994264098c262097c25e097425b09682590960257094c252094024e08f423c else 0xe203870e183780dc036c0da83690da03670d983650d903630d8835f0d783520d4434f0d3834d0d043400cf833d0cb83280c9c3260c903180c5c3160c543140c4c3060c143040c0c3020c043000bf42fc0bec2fa0be42f20bc02e70b5c2d60b542d40b4c2d20b382cd0b302cb0b282c9) else (if page < 6 then 0x11a4461117845b1160454114444d112c4461114444110c44210f843d10ec43a10e4438108041f107841c106c4160ff03fb0fe83f90fe03f70fd83f50fd03f30fc83f10fc03cf0f343cc0f2c3ca0f243c70f183b90ee03b70ed83b30ec83b10ec03ae0eb43aa0ea439c0e5038b0e28389 else 0x143450c142c50a1424508141850514104fe13f44fb13e84f913b84ed13b04eb13a84e913a04e713904e313884d713504d313404cd13244c112f84bb12e84b812dc4b512d04b212c04ae12b04ab12984a01270498125c493124048e123448311f847d11f047b11e847911e047411c846a))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x17905dd17685d917445c817085bf16ec5b316b45ac16a85a916a05a4168859f165c594164058d163058b1614581160057f15e056d15b056b15a854d1528546150454014fc53e14f453c14ec53a14e453814dc5231488521148051f147851d147051b1464518145c515144c512143c50e else 0x1af86bb1ae46b71ac46ab1aa86a81a9c6a41a8c6a21a546901a2468319f0668199c66519906631988661197c65e197465c196c65a1964658195c653194064d193064a1920645190864118f463c18c062d18a4628189c6261894622186460d18005fd17e85f917c85ee17b45eb17a85e9) else (if page < 10 then 0x1e507931e487911e4078f1e3878d1e3078b1e287881e1c7861e147841e087781dd87741dc075f1d747561d507501d3074b1d0c73c1ce07311ca87291c9c7261c947241c8c7201c7c71e1c7471c1c6c71a1c647181c5c7131c3c70b1c287091c147031c086ef1ba06e71b586d51b506cc else 0x211883420ac8272090821208081d2060816204881020307fd1ff07fb1fe87f91fe07f71fd47f41fcc7f21fc47ef1fb87ed1fb07eb1f987db1f647d81f5c7d61f507d31f487d01f3c7ce1f347cc1f2c7ca1f247c51f047be1ef47bc1eec7b91ee07b71eb87aa1e7c79e1e6c7971e58795)) else (if page < 13 then (if page < 12 then 0x25b496c25ac96a2598963258895d257095a256495725589552550950253493d24f093a24e092e2468916241c8fa23dc8f523c48f023b88ed23b08e423848e023788db23648d623548d423488ce232c8bb22e48b622ac899225889522508932248890223c88e223488c222888321c886f else 0x2944a4d2930a4a2924a462914a432904a4028fca3d28f0a3b28e8a3928e0a3728d8a3528c4a2c28aca2a28a4a282884a20283ca0a28189ed27a89e8279c9e327889e0277c9dd27709db27509d227409cf27389b926c09aa269499c26609972658994264c98d262897c25e497125bc96e) else (if page < 14 then 0x42b50a942990a54280e993a5ce953a4ce913a3ce8d39ece693954e3f38a0e0e37c8d8f3498cbd2b7ca8f2a38a8d2a30a8b2a1ca862a14a832a00a7f29f8a7d29f0a7929e0a7729d8a7429cca7229c4a7029bca6e29b0a6b29a8a682994a64298ca622984a60297ca5e2970a5b2968a58 else 0x483520047f91fc47c11ee47b11e1477d1dd474d1d1473d1c747151c346e91b946dd1b546bd1a946a11a746951a0466d199465d18d462d189460117e45f117b45d516e45b116b458515f4571158454114e452514044f913444c512d449111744290fe43c90e643710cf43150bc42d90b0)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x4c593144c493094c213064c152ff4bed2f94bd52ef4b9d2e54b892dd4b5d2d54b512cf4b2d2c44b0d2c24aed2b94ad12b14abd2ab4a9d2a34a892a04a612964a4528d4a152834a0527449c92704991263498925f4961253494524f4919242490524048e523848dd221487d21d484520f else 0x509d424508d422508541e507141a5065418505d4165055414504d411503540b50154004ffd3fe4ff53ee4fb53eb4ea13a44e713974e513934e3538a4e213824df537b4dd13714dc136a4d913604d5d3524d393474d193444cfd3394ce13374cd93304cb132a4ca53284c8931f4c7931d) else (if page < 18 then 0x53a54e8539d4e653954e4538d4e153814de53614d252d14b352c94b052a94a952a14a752954a4528d4a2528149e527549c52594935249491524148e523548a5221487521548351f547a51e547851dd47651d547451cd47251c547051bd46e51a5468519d43850dd43550c942d50b1428 else 0x598965d596d6575951650593164a592564158dd628589d625587d610583960458015f357715cc570d5c256d15ad56955a4568d597560957755d957455655575559555552953d54e553154a15265489520547d51e547151b5469519545d5155451512544550c5425507541950153bd4ea)) else (if page < 21 then (if page < 20 then 0x5e717975e517925e357885de57775dc97715dc176f5db17665d8d75a5d597545d4174f5d117425d0573e5cf573c5cdd7335cc972f5ca97295c9d71f5c617125c3970b5bfd6f75bd96f35bbd6ee5bad6e95b956d95b516be5a956a35a8569d5a5d6925a3568359f967959d566b5991663 else 0x63798d763298c962f18ac62a58a762898a06279897623d886620587e61cd87061b9868619d864618985b61598546149851614184d61298486111827606d81a6065813602d7fa5fd97f25fb57e75f957e45f7d7dd5f5d7d65f417ce5f297c65f117c35f097c05ee17b65ed57aa5e917a2) else (if page < 22 then 0x688da21685da0967f99e7676d9d567219c3669d99a6661996663d987661597865b9964658d95d653994d6529949651994264f193a64e593664d193364c993064bd92e648d922648191f647991d64719156449911644190d643190b6421905640d90163f18fb63d98f463c98f163c18e8 else 0x6c65b186c5db166c41b0f6c39b0a6c25b086c1db066c0dafe6bf1af56bc1ae46b81adf6b79add6b65ad86b59ad56b51ad26b41acf6b31ac76b15ac46b0dabb6ae9ab76ac5aaf6ab5aa76a99aa46a8da9e6a6da936a3da8c6a25a8269fda7d69eda686945a496921a4068e9a3968c1a2d))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x6f99be16f75bdb6f65bd86f5dbd66f55bd26f41bcd6f29bc96f15bc46f09bc06ee9bb76ed1bb36ebdbab6ea9ba06e7db9e6e75b946e4db8f6e39b896e15b846e0db776dd9b746dcdb716da5b606d7db5e6d75b5a6d5db566d39b4d6d01b3f6cd5b346cb9b2d6ca1b236c85b1e6c71b1b else 0x7609d7775bdd6d7579d5d751dd3874d9d3474c9d2c74a5d1c744dd127401cfd73f1cf67391cd6733dcc4730dcaf72b9caa7291c9e7259c937231c8a7219c7871d9c6a714dc527119c4170f9c3a70e5c3370b9c28709dc1c7045c056ff9bfb6fe5bf76fd9bf56fd1bf26fc5bef6fa5be8) else (if page < 26 then 0x7c9df267c95f247c81f177c25f057c0df017bedef97be1ef77bc5eea7ba5edc7b61ec97acdea27a85e957a49e907a35e887a1de8579f9e7c79d5e637985e607975e5c795de55793de4e7929e3478b5e2b7871e11780ddfa779dddf7775dd676d1dae76a9da97699da17665d8f7621d84 else 0x83d60ef83660d7833a0cd83260c383020bf82920a381fe07581d207381c606e819205f817605c816a059814a02e8092020805e00f803a00d803200b802a00980220028005ff97fc5fe37f41fc67f0df9b7e61f927e3df8e7e19f697d81f587d51f517d1df467cf5f3c7ce5f307cb5f28)) else (if page < 29 then (if page < 28 then 0x8a3e28e8a2a27a895624b891a24388fa23d88c622c88ae22a88a221b8842203880a20087a21e687961e287561cc872e1c8871a1bd86da1b086a21a2868619f867619b864618085e616a858e162857e1578552153853214184e612f848a11f846e11084361098422107841a1028406100 else 0x8e0a3808dfe37e8df637c8dea3788dda3748dca3718dc236f8dae36a8da63678d963648d8e3628d8235e8d7635b8d5a34c8d2e3498d223428cea3388cc632e8cb232a8c8e3218c7e3068bc22e88b9e2e38b8a2e18b722db8b6a2d68b4e2d28b462ce8b322c88b0a2ae8a9a2a38a4e290) else (if page < 30 then 0x954a551953a53294ba51c942a4e6932e4b2929a4a3924e48691ea47091b646b91aa467919245f915a44c90fa43b90a2427909641f907a41d9062417904a411903240b9026407900e4028fda3ef8fb63e98f823da8f3a3ca8f1e3b98ed63b38eca3ad8e4a3918e3a38c8e2a3898e22387 else 0x9d927349bfe6fd9bf26fb9bea6f89bde6f69bd66f49bce6f19bc26ef9bb26e99b9e6e69b966e49b8e6e29b866da9b5a6d49b466b99aca6b09a666979a2e67d99ae66a9966656994e63498a661c97825de97765ca97225b8967e55e)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<1972 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 52, refAt (1920+i.val)<10085 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<1972) : refAt i<10085 := by
  by_cases he0_15 : i<960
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
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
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
          · have h := inPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := inPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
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
          · have h := inPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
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
          · have h := inPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
    · by_cases he23_27 : i<1728
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := inPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5031, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<1972) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5031, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 114210505529564877 65937529843289138 178533692485076814 118715887645429230) (.w4 176696400072056527 203439786892398014 277468788188845934 160514363345673874)) (.seq (.w4 43984216914858458 254809026116783578 259458014538702498 66641238796078434) (.w4 66078271667244206 268320975855486802 125049821923316690 245238837182696750))) (.seq (.seq (.w4 123787084397874474 49611191022981306 64105932388631146 67628158015577774) (.w4 254813690310106802 160797491998035366 124631500694291682 153618647278755022)) (.seq (.w4 70722595857173986 66078271671307314 162342726547082154 125471093839961546) (.w4 124767522309738650 203685589085134466 109848146068310706 162342709366687866)))) (.seq (.seq (.seq (.w4 245694551286681070 8515479397139221 32018656922238982 232569659547779994) (.w4 158265269365443870 96762132223431194 149680239668041542 125049839126253746)) (.seq (.w4 66219464390936890 66641238796076886 245518556394490622 162342692186295034) (.w4 125471093839961546 123782377072300186 232434105112432074 162765948368130978))) (.seq (.seq (.w4 109847767943415626 277079509388953434 277047962904500689 68194810089243558) (.w4 125049826216708450 162342709366687866 125471093839961546 106757788131856538)) (.seq (.w4 21575118712278450 174308750203225842 150241845137572850 275951715450818730) (.seq (.w4 176702593195251949 220332112432399846 154040984347935954 66923688775717142) (.w4 162342709366687866 125471093839961546 119138048571805850 124490728849343102)))))) (.seq (.seq (.seq (.seq (.w4 260719609696263887 124203691972566734 74805791355903650 124767522257569626) (.w4 245520347590893186 65515304523729882 118717519843627526 277502907342720494)) (.seq (.w4 123781200199878957 164737020623789730 162486260195201614 125053726079388614) (.w4 66219464397228110 65515304523728726 162342726547082154 125471093839961546))) (.seq (.seq (.w4 124490711664627866 158232590000131034 158544017085371030 123785718520683334) (.w4 81137698331496606 66783144479229786 178533692485076838 118998109924035886)) (.seq (.w4 277467542557630098 71028041226707 174307182540165618 149956796960670706) (.w4 119137915427426478 111823889928520318 162487265224495514 93663025639265714)))) (.seq (.seq (.seq (.w4 117452531542986186 16258931673865934 98731164174975406 76352331622844270) (.w4 66501553538402138 274793753616385886 106756877603905170 162342692186295034)) (.seq (.w4 125471093839961546 213823897896030362 162452721868674526 113371213276452734) (.w4 109847853851416554 196541901856639738 162342709366688498 125471093839961546))) (.seq (.seq (.w4 228913301343015066 123362406702586838 150241969740650382 66220426484322474) (.w4 216813022261610326 65938534971411866 65515304523728718 118717519843627526)) (.seq (.w4 124624371075321326 124344450845580518 106753183932554958 213823081997733338) (.seq (.w4 219065028311321750 123361367290746550 100698130487121726 43425166756353990) (.w4 260300601226367990 124345112373693050 74805791249735374 109847720706246542))))))) (.seq (.seq (.seq (.seq (.seq (.w4 66220426486679674 65515304523728726 99010856787184554 66501553538139986) (.w4 178533692485076830 122094334667853102 119001932444274074 277502400513253010)) (.seq (.w4 19214388863110189 211765528691282 204702880830128130 209350791356154498) (.w4 260302009975638830 149959335254362746 65657854535995566 66220074307487558))) (.seq (.seq (.w4 66641238796076886 162342700776491774 125471093839961546 277467589801087130) (.w4 122935547102036026 106753184072011226 254805882201086255 124201037588398082)) (.seq (.w4 123778747967018682 47500317689416751 775419884935382 150518947813851138) (.w4 82971876043493842 109852226160629070 122515709558982490 274793753543515794)))) (.seq (.seq (.seq (.w4 98871343453638098 268320975855224650 149537410451444690 96337037790186543) (.w4 261387233358058046 82968539724710906 222861160844303434 76352370324346378)) (.seq (.w4 179795772832159686 98870093528238846 101122958493419338 268320975855748954) (.w4 149537410451444690 123778743529966858 154044832494846070 226802257110572750))) (.seq (.seq (.w4 44270343193169326 106753184072011226 38178392833199526 124061296674934090) (.w4 261420964804758870 174307169816609342 109708533719829122 205695490721251442)) (.seq (.w4 150241845250428374 66782616216866274 65796788090505062 118717519843627526) (.seq (.w4 277467589826645486 274793753543508026 124342303353277906 122942599296653614) (.w4 50038282573089839 20336569215419526 111822683152024118 121816252714126438)))))) (.seq (.seq (.seq (.seq (.w4 174303965702849446 23999089803990582 2042044559592910 125049843420958118) (.w4 119001932444274074 106756877603905170 162342692186295034 125471093839961546)) (.seq (.w4 109743817047347354 124204241634269325 107316129717355430 125048920105749730) (.w4 106756877744410010 162342692186295034 125471093839961546 151371072694620314))) (.seq (.seq (.w4 151398978202304534 149960417516126749 221138407590138030 93668755031395434) (.w4 122520172134731054 123077306794155251 125193771963719118 179940328598867126)) (.seq (.w4 261140499245765890 775265462062538 125048975839272130 122091787697065010) (.seq (.w4 65515304523733826 118717519843627526 109707915296574958 120687015664356670) (.w4 166289728531668686 275356527501708718 189261322442837458 185425276661732405))))) (.seq (.seq (.seq (.w4 120685984849403134 260719472333198391 161924036008675942 493833360839650) (.w4 782296085102994 151931339453566386 151650418304158982 166285961891482942)) (.seq (.w4 149960494796704530 70724404120195246 274793753563826010 98875578396511542) (.w4 268320975855224650 149537410451444690 277467216141160630 87297502832168366))) (.seq (.seq (.w4 222858983342411094 86772729813208394 255512691943344518 123503775429100490) (.w4 84518181190178414 149959433907014010 87048543993401518 66641238779955406)) (.seq (.w4 245520347590888758 179798418570813134 65796788090507894 65515304523729882) (.seq (.w4 118717519843627526 123218529495092718 207911256864260678 35966204428618850) (.w4 66219808029082638 189264925972170582 0 0))))))))
def a0 : List (Nat × Nat) := [(758,9335137981520593616931),(1745,181107914970589572045982538979612601884823060811399172),(1968,64306292941180053237644232030608826510),(1960,23274220370049413413101582),(1507,5642698363271696827279369568949814020365607057),(1396,191585238089652659402958230494777199092079726611800099),(1971,76473450322075065273049121),(1611,626470505038601111039963103267),(1781,82513910068644999955324960),(589,1025079339190969654858489118750),(1421,745278592855055274778491641888),(779,626470505038380418710471204892),(1075,745278592855046267029481087008),(1077,11068411278130772549667),(1852,626471413282686006478100471843),(1181,626470505296887037321537675292),(1583,88731100765020410515359894963394732060),(1344,189335346949128545444555090229488916640839641678077987)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 125471093839959297 21010845905916058 123925133100126706 215117936160736202) (.w4 150101116348206526 162342709366688002 125471093839961546 22166779444531354)) (.seq (.w4 125186891508258787 119703545489721734 262974274315291734 66641238796080522) (.w4 65938534971414286 65515304523728718 66359755225894370 118717519843627526))) (.seq (.seq (.w4 206852567929261550 19669234394530889 203017608699383269 245519939424032502) (.w4 105066455914583766 179798478660241258 98870093528238846 101264439011116874)) (.seq (.w4 268320975856011106 149537410451444690 189260231639471863 36665880326773573) (.w4 206814338462325834 149678113669844282 277467757447548386 194012904908590126)))) (.seq (.seq (.seq (.w4 65938534958830582 65657055631705934 178533692485076806 93665362020076846) (.w4 220435312779922862 78186248447007718 222863033455414498 109848618348251894)) (.seq (.w4 98870102118435858 109708632477861706 268320975949075850 149537410451444690) (.w4 46378827670064090 50315037422323014 196509939872108726 78186291377674126))) (.seq (.seq (.w4 112663368161102458 268320975855748954 149537410451444690 68194495550295450) (.w4 120120535200368770 66078271636050078 118717519843627526 247177364110118382)) (.seq (.w4 30754897226958706 19636532684328422 119275740903184898 32869679083883966) (.seq (.w4 222861603302346190 171066440737293414 194012114763454222 109709946792908502) (.w4 149960494799068878 80433697357107374 66641238796078166 101262630830279422)))))) (.seq (.seq (.seq (.seq (.w4 274793753564088162 245520347590888758 65515304523729882 118717519843627526) (.w4 169491589092937198 156149701719952726 167408760821453670 123357780849000458)) (.seq (.w4 10066370517473494 11897637311152422 20478298877527690 122934219701289326) (.w4 15841383587716650 153901032828768538 76352623727415470 118995554363050750))) (.seq (.seq (.w4 160512542137847990 180921848885347538 162342709366687786 149537410451444690) (.w4 124201862368136482 14425899800892115 265085352620295506 112945178236359242)) (.seq (.w4 122093209371872398 85501565621308826 42578384010255727 20337183395741710) (.w4 150241845250425374 43417581869796662 113226296713319031 95919081668941954)))) (.seq (.seq (.seq (.w4 219347465371847470 123361483160751242 169522099435670574 124207230995858366) (.w4 81138514327309454 66501553581787962 118997285287167838 43425918263171906)) (.seq (.w4 105066455914581462 257764526063290218 65796788090508278 47078689223281402) (.w4 277467568328478170 162342709366688634 125471093839961546 169556747084697754))) (.seq (.seq (.w4 212481964331571289 96342947740194165 109180742398314386 10203470094866645) (.w4 118152452336327850 83109303091659090 162342709366687866 125471093839961546)) (.seq (.w4 47080299915055258 171066440730218962 34558933725941206 122934219901045090) (.seq (.w4 154037664445567742 194015031059742782 65796788090508278 162342692186295034) (.w4 125471093839961546 124486111684268186 169526690763836378 173460318258372255))))))) (.seq (.seq (.seq (.seq (.seq (.w4 494090929766402 150519184281638194 215153760470107450 119278798808744109) (.w4 15699203026000854 123362419464669998 111542235604391906 92963594513747334)) (.seq (.w4 169526720828214498 194012114558983326 98590426814811606 103374771233295502) (.w4 105062551606070254 65938534866028394 118997285287167822 65515304523733826))) (.seq (.seq (.w4 118717519843627526 2185041128787438 124772250998873746 169556746944716418) (.w4 106085720227254673 187958637307692521 153760402714334482 53239747921774318)) (.seq (.w4 261140297392393222 122658513054401414 120686122292023574 203332391174083066) (.w4 221313362009461593 203303078074195174 494090940121090 225257434896866538)))) (.seq (.seq (.seq (.w4 154042539182591346 153760291045445790 122514000162130994 162766141680979254) (.w4 162342726547082154 149537410507152842 21501334421703982 162766141647428773)) (.seq (.w4 36945684737330359 31317731387051350 159671999971791894 119982443382903222) (.w4 150382582837746522 122514227873648802 151371571940496430 120690301152723870))) (.seq (.seq (.w4 257764204115987446 124765220237024270 103380152835182034 106756877645848194) (.w4 101262622240082682 66783144479491938 66078271670257510 149537410507149830)) (.seq (.w4 92292231043812834 68195454388473285 23577306837749174 34556372876985002) (.seq (.w4 116041587580407270 150241858131528254 275356527439450282 775265245925582) (.w4 114497722927750338 47081390931909790 277467568328478170 245521721979898746)))))) (.seq (.seq (.seq (.seq (.w4 65515304523729882 105062560196266814 66220439339468650 125472919185983318) (.w4 118720259899330714 152353276988787263 53552124166995970 48061867546444942)) (.seq (.w4 254808038133276154 21470178828029110 103375136319672602 66783144479229786) (.w4 66359755225892710 245524951650209178 162342692186295034 125471093839961546))) (.seq (.seq (.w4 47080299915055258 124490694490136270 21502824746781658 34558997041319373) (.w4 106757788137491794 249565567808773838 118571817238990050 44266568029507790)) (.seq (.w4 122091787697065322 181766265365401050 275356527620459810 162766141653191642) (.seq (.w4 66641238796079826 125472919284683270 92257046538293402 99716051932711487) (.w4 15692713249934798 106048512846794026 118295406070796818 66078271681404622))))) (.seq (.seq (.seq (.w4 162342726547082154 125471093839961546 274793753615995034 277502400653757750) (.w4 232007693124439525 206676495754402890 221317725736472934 171491204546104362)) (.seq (.w4 92960901610540038 66220340598475066 66501553550722902 124767522309736286) (.w4 245524951650213506 260295984081603322 106048955466845602 66641238796079634))) (.seq (.seq (.w4 125472919284683270 92995918352158874 174304236232311349 162203741454271242) (.w4 232149852355104086 211322297411115266 246367280671690098 125189292471557286)) (.seq (.w4 124343527380294730 260297221082778194 154040864090821138 150241858131529886) (.seq (.w4 113086388111741202 66078271671307314 101262656600869802 124767522257831778) (.w4 124490711664631426 7944715180866 0 0))))))))
def a1 : List (Nat × Nat) := [(139,792339658304644129069868621856),(1469,4178681518341500341201183233744931),(1344,4315541325971760373816182348178176150036824210),(1215,162000782708306868192256032),(1396,2821373700993043292508265795009475450831511587),(779,304914270376714958620021898369938535718924),(1883,1846954653401562368876256822652556012472421925764669736371091391258762),(1181,33897910308368990024561513226796556317),(1509,1257823553475133589830405464251),(775,21595767963451669868450398184346697341706283210104245221113860),(1834,10948528352514895670323467006331680115156842913504720073236492),(1528,277691681367880464024775680413970926379020),(753,145684896406067729466704034),(1348,85410322408046819298784888144842522659),(813,5665045422262905242699323882809211706443841682),(1971,9335137978766982709283),(1849,41291736797285108565812950345282036689500499410979)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 65515304523734245 118717519843627526 277467705790762478 15692249524640999) (.w4 85503343607349826 150241845250428222 119982512165948726 124344450852257854)) (.seq (.w4 262975236275898174 66641238796080522 101264439117551374 111115994477299554) (.w4 65515304523733826 65938535046387414 178533692485076814 124768346946604334))) (.seq (.seq (.w4 106753184074505858 50173903601507986 123356849014644042 92962967340391790) (.w4 263108801157467542 154040842552413614 103374771270914226 160519508686867854)) (.seq (.w4 124204632488215762 124343514671946158 262975236275898174 66641238796080522) (.w4 101264439117551374 111115994477299554 65938535046387414 277472344332371790)))) (.seq (.seq (.seq (.w4 245518564984687758 65515304523729882 118717519843627526 226766726036786670) (.w4 125187986725213650 105066455914584662 179798478660241258 66359755225894370)) (.seq (.w4 106756877591448994 205689838599736058 65796788090510566 118717519843627526) (.w4 274793753641553390 164738204948864718 92960557871993174 123217107961714778))) (.seq (.seq (.w4 113089630787933650 66078271661214770 65235620572237198 237216857055632458) (.w4 66783144598379826 125050745417828198 122795483729038142 98871343530970198)) (.seq (.w4 260300261868898122 162342700776491774 125471093839961546 277472344332374170) (.seq (.w4 42578383982987859 20336569215419638 2182459731935798 230039215208467886) (.w4 92960828451656266 65233769441205322 262974334437101030 205693760011178450)))))) (.seq (.seq (.seq (.seq (.w4 277467705893916118 106753184044748982 274793753758731574 125049843420959002) (.w4 98870102118436014 105062534425676886 65938534866028394 66359755225892686)) (.seq (.w4 118717519843627526 104189312891686382 114071211201071222 194011603612537418) (.w4 114211910018995926 65938534865504090 187640583262504782 95776707844578282))) (.seq (.seq (.w4 115477435163939710 66220473714544098 120268445425141590 162486200012836298) (.w4 65515304523731354 118717519843627526 189755047226969582 31173669559144914)) (.seq (.w4 71341595887086 154038218486122158 58337623945973938 76775879822450023) (.w4 118154024294355778 31315042636203038 31878284740592822 60167129550356494)))) (.seq (.seq (.seq (.w4 149819645666199206 66219271189500078 178533692485076822 46940515886107950) (.w4 120268105925856722 123219495839139450 211601156761755283 66219271156334890)) (.seq (.w4 178533692485076822 106789132809211182 190913982919678101 71663722894146) (.w4 45811459104243726 66219271084772314 178533692485076822 259594860791008558))) (.seq (.seq (.w4 106789338966723930 123360164581283873 240168981307395526 353362050356530) (.w4 125189253833098494 160512563712429290 205695954665804362 262972826723880406)) (.seq (.w4 260015754698756990 33569664216926574 123224074270344130 254807157604425062) (.seq (.w4 156856696184181974 124487267130213686 74804476995768602 66078271659117618) (.w4 105062534425676538 99010856787184062 268320975855486802 149537410451444690))))))) (.seq (.seq (.seq (.seq (.seq (.w4 259598683311771022 158544571052924430 62559648773541254 149819645761494022) (.w4 97322237750513838 248619033271536342 58343465069123266 74805585012133270)) (.seq (.w4 66078271671307314 101262656600869802 268320975856011106 149537410451444690) (.w4 33604771307785614 4014795843509669 122937900599542046 204991738964154950))) (.seq (.seq (.w4 254811809107220170 125049950769448570 66078271671307314 101262656600869802) (.w4 125330459326351202 205691509522636418 162342700776491774 125471093839961546)) (.seq (.w4 153618664606339322 149541499265814994 267088328882458906 248616550637837385) (.w4 19355070514533742 493554038145914 251992309055291394 160519203661356454)))) (.seq (.seq (.seq (.w4 205688872283738698 167133792715738582 155452473775822662 106894883522153418) (.w4 158544498101259618 150241858131530010 81137698331496718 105062551606070446)) (.seq (.w4 65938534866028394 178533692485076814 125331296900025646 251538804591369858) (.w4 211038228320162858 120123210851749286 20196785446257182 60728228373267338))) (.seq (.seq (.w4 251994272040421038 150241858131529910 99010839606791218 268320975855486802) (.w4 149537410451444690 124204593749103830 155483371911319018 265368142940412037)) (.seq (.w4 125472176117715930 160657136713111687 634562132247738 19070537428959234) (.seq (.w4 149679019823530046 118998238796124326 220891184040149947 149538282250505570) (.w4 178530192075459886 267085605877390794 20485548746147221 122934778158973374)))))) (.seq (.seq (.seq (.seq (.w4 261567539155243786 267054282680507598 155452637106736338 109850194678582582) (.w4 268320975855748954 149537410451444690 259591738407718286 124204593749101914)) (.seq (.w4 242671359417716202 171491552449729062 109848146083126218 268320975855748954) (.w4 149537410451444690 215089706359655822 123358369305265490 158262232792374094))) (.seq (.seq (.w4 164317333601458774 262974390244151830 245522469215733878 112663711793876322) (.w4 98870102118436014 105062534425676886 66501553538926442 259598683311769438)) (.seq (.w4 115477701320318478 254812861458222550 99012639252092118 268320975855486802) (.w4 149537410451444690 265364230319020879 124627944577895890 264805360486390730)))) (.seq (.seq (.seq (.w4 150240891763495194 125053446925127950 259598683311771022 220928399800339802) (.w4 118571813054647717 47781504983829950 123362995113101066 50033132977589590)) (.seq (.w4 205687841379386250 259451395938258390 220892081675898322 154041924911434094) (.w4 114212288018714802 66783144479229786 65796788090505062 162342717956885310))) (.seq (.seq (.w4 125471093839961546 120268445410988186 125330523803812806 55100329932463746) (.w4 150525703838959294 60768098697548022 52003728214263249 153619665225846970)) (.seq (.w4 46233796110747091 150378322163860342 68191063864479918 118571812898803134) (.seq (.w4 31319917394068506 44965638296896902 195277029807954134 47785864219530262) (.w4 150382707298864486 76352331650502830 180956242928928602 0))))))))
def a2 : List (Nat × Nat) := [(1952,1139543210298245155),(541,35352925695456516103935988161559960303917216514182),(1881,2810147086199877705667526570314022093515415581),(1956,23021104147637205352599626061555562168606328643612),(1333,72846525289298386932531235),(238,277703644298120832639942543411535438700573),(1897,23386869814553924260634836765760367481474196463645),(1778,42374051305526710349783337260357738531),(1747,328065436326644921165593034295195935727645),(1104,4888555948833300412111144169832483),(431,321247824556901759843381279904620037373987),(372,584341552487417251592933834787),(1343,296757131082128445787264214198564057014301),(1285,2477232742751697393972733945261540959809722866054720406579924433548719468261825189209510971593634098102640652)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 99010822426399765 268320975855486802 149537410451444690 123219461615852754) (.w4 165688730532781130 123361349916754206 221174733472209154 125049950794879258)) (.seq (.w4 162342709366688058 125471093839961546 120268445410988186 189119790402182410) (.w4 49470861392024849 225258070499983374 152072377524489586 60729826241745094))) (.seq (.seq (.w4 149679019944904458 187681702205133074 33991773729129790 274793770797829550) (.w4 123323078638637378 211741511972490286 76216589264817638 179800166715430670)) (.seq (.w4 151508547138427714 112664175646281058 98870102118436014 105062534425676886) (.w4 66501553538926442 259591738485049182 125330523720715610 124626570073546370)))) (.seq (.seq (.seq (.w4 65796788090509014 118717519843627526 254493188063825390 52147003974550410) (.w4 151507705161521142 123639737031661270 153619553560760498 66078271671307746)) (.seq (.w4 99010856787184554 66501553538139986 178533692485076830 122094334667853102) (.w4 124204593749103830 60768154644712938 12741924716609877 32440963876585474))) (.seq (.seq (.w4 150378446551194690 254559969341280430 118571813048487333 10347983064997578) (.w4 31315042606187546 774062658749826 63403696827079334 254527512430451786)) (.seq (.w4 259453363168154066 155446409215020498 150241858131267866 114210801936568590) (.seq (.w4 66783144479229786 65796788090505062 162342717956885310 125471093839961546) (.w4 120268445410988186 125330523803812806 60447134719254146 10071193661670786)))))) (.seq (.seq (.seq (.seq (.w4 123361075070042522 205692737842519414 154040980145114582 66220473753604366) (.w4 66641238796076886 101262630830279422 268320975856011106 149537410451444690)) (.seq (.w4 120268105910787598 274793770796909510 151511544928961479 125047060174144958) (.w4 254807007340991702 125330523833828986 163332122722410114 109853591958655754))) (.seq (.seq (.w4 162342709366688942 125471093839961546 254808746801696922 115478410098284239) (.w4 70422646260679 186551219568971194 218639328224414062 104219453772595486)) (.seq (.w4 120122373484776882 114071211239869818 109848798817754542 120268445410987406) (.w4 33991880969096622 99014550588167894 58343465022850898 122379632165326282)))) (.seq (.seq (.seq (.w4 66078271671308610 118717519843627526 123609746254925294 124486902146866598) (.w4 164736513791562382 205410167597636002 58343465069119118 118715831816359318)) (.seq (.w4 125471287197111250 259598683311771802 155485467715112282 212366847187157) (.w4 4293126922770790 95917191822118322 167132229316185430 107598785736413758))) (.seq (.seq (.w4 150241969814441354 120268105983266986 123782424351542686 65938534995526598) (.w4 66078271671306062 118717519843627526 74210823417695726 157417850786222406)) (.seq (.w4 104219453962785134 179655108384199238 267334340308046362 109848798744222054) (.seq (.w4 122091787697065134 118295586413551118 205691363366211906 162342700776491774) (.w4 125471093839961546 155587558044569754 157701838318537430 192465879278883186))))))) (.seq (.seq (.seq (.seq (.seq (.w4 115478719229268318 248652667075630806 186689264049652333 123638916480828282) (.w4 122940928554893426 249039858397022882 123363995758828462 150241858135332854)) (.seq (.w4 109847892512804322 105062551606070446 66501553538926442 274793770795861854) (.w4 115479853161713098 65938534995529174 178533692485076814 122375809644563758))) (.seq (.seq (.w4 179798533560045934 66078271669867914 99010822426397434 158231709478225746) (.w4 154325242467388402 105064351281912730 268320975856273258 149537410451444690)) (.seq (.w4 159672595929079426 206959710289072678 261566890691725986 125049001575256430) (.w4 66078271667243322 162342726547082154 125471093839961546 187677231144177818)))) (.seq (.seq (.seq (.w4 112386596170010991 259877847594470523 165301160202408958 122093123468858122) (.w4 162625850788091094 120268105910520838 259452989558032734 125330523926365818)) (.seq (.w4 66220426648424814 125472919185983318 118720259899330714 199076949493387546) (.w4 163188869569649882 66078271663573778 118717519843627526 120684331286728174))) (.seq (.seq (.w4 125334651196349706 33855768131247746 120545449201698238 188772560579793258) (.w4 260020436213112026 163191261955165626 156857164297997798 74804477026439690)) (.seq (.w4 187675440090254074 120684331292232994 46939631106855442 261563197053279442) (.seq (.w4 254807003172899962 274794737166519754 162342709366688898 125049821923316690) (.w4 171528514885328330 37085837920900317 122941070288426562 221174359689598962)))))) (.seq (.seq (.seq (.seq (.w4 261562054639686526 149679019819998414 76353439771201810 268320975855748954) (.w4 149537410451444690 259592232298946062 157000444352990554 171532199973424586)) (.seq (.w4 183875454875796877 47781509034477282 193164825002809331 16118477653084166) (.w4 128145505503481534 128849162881011346 129834290940677754 255090681346593758))) (.seq (.seq (.w4 82122839279734354 123358751537174702 84377379275085810 109850190383878322) (.w4 86063428770924410 105068560262697282 101266960157968234 128710212041246562)) (.seq (.w4 128286797071322694 127441689212554806 126878722078740002 126315754944925202) (.w4 159951988891389438 223425334874279414 132086142295412134 134056535853960890)))) (.seq (.seq (.seq (.w4 135745437255405294 137152850794844622 139263977546649418 43420601185406826) (.w4 141515846081777538 144049202478780362 145315908595421194 146864033860489606)) (.seq (.w4 148412197766238294 165159997536669826 58339127149269142 125049959383371210) (.w4 153901011426021446 47783566491717602 142501498233097686 99014310130813810))) (.seq (.seq (.w4 98873319048546130 103375363897493322 268320975855748954 149537410451444690) (.w4 125330403671737654 150523457652858498 225813932630314798 123779748486905974)) (.seq (.w4 150241969775513478 125328668378861738 124624504229535362 259595088544731914) (.seq (.w4 123325492435291482 120120578145195434 71341583434614 123638916645193390) (.w4 157841360482666670 74804477019230386 139859659376103746 0))))))))
def a3 : List (Nat × Nat) := [(241,154147450966377974594019503),(1104,72845160198707884730155043),(1625,5172633491797417751544126935466019),(1766,7849916514262020618529478389743750),(1115,77077913231902178720415779),(1956,343040020608653566361432341621499236737052),(1218,72845418484653964359434275),(1532,345748155015774147815141960819219632480273),(993,15130461454492400698937184865529653066777900563848256353223053861544484899)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 125328165882236361 120547145778929282 98870093528238846 47788638727243594) (.w4 120268106104114646 66220177444114798 178533692485076822 139862442572713262)) (.seq (.w4 84943009268307305 162486260253396410 120548597336444806 74804476995768478) (.w4 66078271659117618 105062534425676538 268320975856273258 149537410451444690))) (.seq (.seq (.w4 270716481174572430 155448165983259994 171492432900725834 262265342538190727) (.w4 70375421707726 152635134074357122 150382569853885814 153619553560760482)) (.seq (.w4 123921521252015763 188803096692460998 9503398987897514 45677589271354394) (.w4 494486083667334 40181783433641994 46520077265994862 43988868327346406)))) (.seq (.seq (.seq (.w4 72835466445394202 66501553537877834 178533692485076830 122094334667853102) (.w4 155448165983264270 125330523743389450 124624504229535362 259595088544731914)) (.seq (.w4 123744857327078746 37085455725434450 194991813768971130 164317947699725250) (.w4 70021876352749970 67630803531008382 154320075582802718 58340922471157202))) (.seq (.seq (.w4 155449347161786122 150241858107544790 109847767958752738 105625501559490682) (.w4 66783144478705482 65796788090505062 118717519843627526 125330459403816430)) (.seq (.w4 187712295385243266 214838247886096689 223142923565599738 70021730329368762) (.seq (.w4 78182284199009214 122937252010596206 65937512662896098 83107769714804558) (.w4 66220340557581210 66641238796076886 162342717956885310 125471093839961546)))))) (.seq (.seq (.seq (.seq (.w4 187677111023505562 37647910794006818 150101116323825126 166710764206856391) (.w4 223142923555768970 235805784159887002 69175011821292978 66783144479229786)) (.seq (.w4 178533692485076838 270713122371079470 274793770741208278 43984053672153378) (.w4 259453363088596178 192601866507424471 163049158612947270 76774526926919782))) (.seq (.seq (.w4 125052630873083174 66219318393243726 65796788090505046 162342717956885310) (.w4 125471093839961546 154181661670969498 259453363021090258 187676273364770002)) (.seq (.w4 122936539141020371 106191535470483414 125052630860370250 162342709366687822) (.w4 125471093839961546 241614882207371418 123780242362533053 1765899541224094)))) (.seq (.seq (.seq (.w4 264095161806556422 49473893780619266 169664653844221222 153901015523853538) (.w4 178533692485078498 119842534854167854 160514904426878166 47225345231488334)) (.seq (.w4 274793770907143598 42683822112578770 71633651963982 166852717069668582) (.w4 160519023384793250 123644311144537427 66078271641292258 118717519843627526))) (.seq (.seq (.w4 210654563173993966 20905274482688613 150241845217657466 123888927719624974) (.w4 57634825479722262 211117185637030 37367317180648902 277183872757073266)) (.seq (.w4 123081086121741798 155729799761433886 117449009788945386 150101116274018246) (.seq (.w4 66078271630805746 65515304535133002 154179853628149134 65796788090509014) (.w4 160515668988858886 241579659049764174 120268106122726890 243127788607048478))))))) (.seq (.seq (.seq (.seq (.seq (.w4 178531231406165294 154040980019939482 169662793945914826 264485678688439766) (.w4 124067163436288538 20759460319530422 241435163441168978 35261447682329886)) (.seq (.w4 192603026094887978 53133154344699782 95070537989950910 150101116352007462) (.w4 76353439746559458 66782616198252378 274793770795861862 124626845012004186))) (.seq (.seq (.w4 65938535045600982 178533692485076814 123220234574695726 169662793945914066) (.w4 119134415097073995 124062001054128327 244672125769813398 80999619499199422)) (.seq (.w4 158260381697772538 192607097687183898 117309431808725330 83109303095333142) (.w4 66078271667243970 105062534425676886 187677166668023658 65938534995530018)))) (.seq (.seq (.seq (.w4 178533692485076814 100139286484421934 169662793945910738 14434051702328766) (.w4 123224057095456522 259595195726109394 155729795516014094 268851633203908054)) (.seq (.w4 123079763330534394 230179879506876270 70375199544182 265368997573100930) (.w4 153619669416484442 70722587266977250 105062551606070322 268320975856273258))) (.seq (.seq (.w4 149537410451444690 223143065255088418 47782312192843462 120268445410988498) (.w4 259453363121622450 85505869129778154 124487486147857182 241579659261709802)) (.seq (.w4 261984679308073359 211043962063101642 109850710082391410 66783144479229786) (.seq (.w4 270712387966011238 211072489266154842 117452901047537093 236231166496934142) (.w4 257063449932404590 14434051702328766 100137332302482866 241579659163798950)))))) (.seq (.seq (.seq (.seq (.w4 259453363126076750 125049946503974354 66219524510385994 178533692485076822) (.w4 270713122371079470 274793770741208278 236200063329443026 66219524654303130)) (.seq (.w4 178533692485076822 169698790104042798 33535460220408701 150522422483682282) (.w4 119136648501042887 277189078353222795 73538157426447310 268320975855748954))) (.seq (.seq (.w4 149537410451444690 210162850594626770 123078719622807782 123926241431325122) (.w4 780646820675866 98591311593937130 268320975855748954 149537410451444690)) (.seq (.w4 46940545893080590 118293529253971154 57773556283575626 55527529807808186) (.seq (.w4 123083104857424866 90709131814568354 123644959696686410 123363003707885742) (.w4 179797039979502730 149679496594001366 81983403185475750 112663711720082162))))) (.seq (.seq (.seq (.w4 65657055593826138 65796788090505030 118717519843627526 120545401979604462) (.w4 120268106091791670 94930010984484330 29767719480693974 125189781948139058)) (.seq (.w4 167696785579772294 266213130482421162 34973989673700790 51721089265375934) (.w4 153760291045444918 98588609961333006 268320975855748954 149537410451444690))) (.seq (.seq (.w4 94930010840829326 50877218543045198 150523444889190414 166845810716509798) (.w4 125328668306899370 169662793907510914 120268105911573202 29766225773626019)) (.seq (.w4 150101120619054122 119418376898249551 58200236448056919 179095280783523954) (.seq (.w4 30330666236976526 153619660935071274 264341114256429238 30332710541134214) (.w4 28279630 0 0 0))))))))
def a4 : List (Nat × Nat) := [(1956,11852541288207059764696680565942366670640240152383923006234652),(1333,8892231469568832897059),(1876,11693239771678321190356637532859733847292451725326),(1585,747776234705179236176167723039),(1716,72845160198675443768426531),(1106,82417044678546696558019646801075904650),(1969,4056791435059779742310367314075677),(1826,22107899776684294533312293878993794078142629986308),(1205,596747552347765446069906374691),(168,40047050332839072466926539161571975199),(211,6288042208158542793969096903090201),(405,1337036905024555452009417203893),(215,20293151184674686699183800031837640994618269849736757708920287232860383527854990770232191469553462170698318553105)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 65515304474051421 118717519843627526 187677166745226734 225680824156360034) (.w4 270004886489465998 44685009538978074 353602556067842 46936409935906182)) (.seq (.w4 44270326128117514 259591764227722662 915327362239834 167692370329013686) (.w4 41028798474161386 66219997035565222 178533692485076822 122094334667853102))) (.seq (.seq (.w4 187676273341172062 270004886489465358 122935546889306538 125328668406649558) (.w4 259597669722955394 181628129335807322 206539499256746414 188524434985261642)) (.seq (.w4 41028733877034426 23718039991686510 92396697375280610 86062990678101122) (.w4 162342726547081422 125471093839961546 119841641640038554 92819270604361118)))) (.seq (.seq (.seq (.w4 212590664520668374 219766546811785570 123358751516072990 98731164269871778) (.w4 66219318393243502 65515304523728726 162342717956885310 125471093839961546)) (.seq (.w4 94934808319299738 273066636715168982 123639157017483754 252982737159520270) (.w4 154040877059610694 178530200665001262 120546222295948746 120268105908031670))) (.seq (.seq (.w4 221171056947141655 215014272778701830 277186256519633957 149678122271183314) (.w4 66219524525723106 66641238796076886 118717519843627526 19041848241491438)) (.seq (.w4 253680089460311018 225673346593128622 123356432275149350 214984418491046458) (.seq (.w4 232713120030857358 176977870497455126 122935546867682734 119136858814091990) (.w4 125049843420959002 83107988753286986 162342709366687630 125471093839961546)))))) (.seq (.seq (.seq (.seq (.w4 63407965956673690 259597669626482018 84415694681476442 166850337669973373) (.w4 153760273767137390 118996374834288127 264236775662225626 159812462568478298)) (.seq (.w4 65660152351756726 99433855234934598 162342709366688818 125471093839961546) (.w4 162625825072943258 99715798444347922 10208418065322423 149679019891556734))) (.seq (.seq (.w4 197560689557704978 197527674208719285 774488014654886 48062292542561474) (.w4 104501349808804610 162342709366687786 187681702230691310 46939631065042334)) (.seq (.w4 125330403671743186 120684971212873346 118720259988853262 197563859365072354) (.w4 270153496649865473 270185485661311258 224829419750752593 160657634862897642)))) (.seq (.seq (.seq (.w4 41448433763419314 49470741132935174 149675669634883070 120546351171440802) (.w4 774449185885474 224864754450373826 216673757910735281 92678103639725854)) (.seq (.w4 68330415209909558 65515304511277842 162342709366688498 95072994636402010) (.w4 122934675176594403 118295887059557346 125330459403816430 120268445410991746))) (.seq (.seq (.w4 241579577576197454 118720259988852070 211569658596756962 275109437965010970) (.w4 176103828558779901 20622648606262902 49469641861960850 774642449056146)) (.seq (.w4 154045086033188022 153760291045445790 48063284703989150 200305045887976494) (.seq (.w4 250589242031935910 13581616565000950 73964007723306270 99720445524643258) (.w4 37653323416013182 275075185688773974 156717221385013838 178811800156574058))))))) (.seq (.seq (.seq (.seq (.seq (.w4 120687359250995342 99434224605923610 98870308276733786 65937693051389770) (.w4 122658448692676430 241577331245778698 274793770794163410 125051595706535358)) (.seq (.w4 162342717956885310 125471093839961546 60447564171546778 37367690820781814) (.w4 124061798972458538 89304505630526914 98308891676576274 149959412366904046))) (.seq (.seq (.w4 66078271656759474 118717519843627526 63405981707341294 75754954327661778) (.w4 4155361646020762 41314770079124746 44685555067979382 190911912635073730)) (.seq (.w4 123640475619232490 95074970284531398 53134361334451634 124627944393344210) (.w4 150101116352007158 74803983019478498 66078271636048794 162342717956885310)))) (.seq (.seq (.seq (.w4 125471093839961546 122658448692678810 241577331273697034 274793770794163410) (.w4 123183775632788926 122937814659832054 76353701881387094 259598683311771022)) (.seq (.w4 187677097998491150 156293939556322662 109847609029757690 268320975855748954) (.w4 125472919135131718 241579577511973018 215258823926126491 118575094297856590))) (.seq (.seq (.w4 28364258462866934 62839307878335886 121952854189999874 99718852179332330) (.w4 37653323416013182 161923417615699378 120689481023033858 156292676841574922)) (.seq (.w4 46938527314676726 122654656209423714 153760295340151066 66220340584976554) (.seq (.w4 65515304523728726 118717519843627526 125330459403816430 187677111013154434) (.w4 123222244616996619 98590229116289450 268320975855748954 149537410451444690)))))) (.seq (.seq (.seq (.seq (.w4 254810950118218962 103800929797900042 6827612892338583 2041383114054334) (.w4 150241845148188782 35262401021903491 66078271656758610 118717519843627526)) (.seq (.w4 274793770821422574 187675375841905298 213712262036620267 259451718113361982) (.w4 163612520796199914 153899675568114846 115482142410476654 66078271671309526))) (.seq (.seq (.w4 268320585069040134 108021470595190062 17774630945496138 123500932072407674) (.w4 59749134845809958 152350291955486182 55662232992420046 212349680289478)) (.seq (.w4 20477916588605462 35261262758609462 22592118726135170 170085032216298942) (.seq (.w4 251432507408718394 178810395708034206 150520176382253198 154040984440081406) (.w4 150241965505712286 125049839129399570 114211824120957242 65657429255980890))))) (.seq (.seq (.seq (.w4 178533692485076806 122094334667853102 120268106122726890 254808128320245070) (.w4 215440483922151178 120546252405414101 19914356791382482 251463327942247610)) (.seq (.w4 250027507589910929 19042105907810594 150241845250431978 95211743637049899) (.w4 216386016666225231 123221527501147578 207242383403192614 85505383718261750))) (.seq (.seq (.w4 104500593804774882 66078271671307314 105062534425676538 65938534866028394) (.w4 125472919185983310 270716944891841934 63410014631038162 190351136084530390)) (.seq (.w4 47925678437633326 120268105981695978 250027576422205823 66078271671307746) (.seq (.w4 187677269851443718 120684331384769746 149541769843250466 123782261206588355) (.w4 154463115159868750 100703997453864090 196318198 0))))))))
def a5 : List (Nat × Nat) := [(1919,479154793605026229558110741611866388455456),(1597,167628301845401945451873642126257380252730419310731281),(1784,1483636042636327652793093464320648874462787346913251377286),(1954,15201076489572723187869),(1407,1427379737884620330480327826253214895682347025),(450,8892231469564873474083),(1637,1262776220732454671377889763515),(160,28580937450759788903822824300012101649),(1530,72845160198648505464807455),(1786,90975874270091742546599948),(1713,3126662098660797232993237748538090076591627478321993957502),(1162,3488841876195939013086868704354316),(659,135409100721789685057429649),(607,72845160198692490829168675),(1776,72845344697677662340579363),(1497,6133408848595077741521018569686236737233719883579192684151510901376455881365014723332960100293200933489532778477790144458647258381180959)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 43988095316725201 190348915516575142 154040945744350566 125049839126253846) (.w4 66220473731320730 65515304523728726 99010856787184554 268320975855486802)) (.seq (.w4 149537410451444690 120268445410987406 63410014631038162 212732505994138838) (.w4 123640475619234690 113230106282368710 125050285875990930 66219271138117914))) (.seq (.seq (.w4 66641238796076886 125328758519434046 115478779486871170 187675375841905298) (.w4 179796709283403754 120543666734959358 162342692186295034 125471093839961546)) (.seq (.w4 228807775036706970 92682128018836513 123224130108328302 228772251402837642) (.w4 227366310888676658 98590426810748374 114211557836654670 66783144479229786)))) (.seq (.seq (.seq (.w4 66359755225892710 118717519843627526 125330459403816430 120268445410991746) (.w4 63410014631038162 228807650533774550 228772083805916313 162342709366688942)) (.seq (.w4 125471093839961546 254808128320245914 228810545315907338 230461105472215181) (.w4 95212434993646478 250027129648482963 215401631589275350 125050985801653322))) (.seq (.seq (.w4 99010839606791342 268320975855486802 149537410451444690 243411716157773015) (.w4 63440371485446430 71431784825917 91128183102314230 75654163254806554)) (.seq (.w4 204562066047571562 69177056249187750 162342709366687866 125471093839961546) (.seq (.w4 124349957002301594 164455369474249942 69741585737551294 85081668076898230) (.w4 66219464390936858 98873044223067990 268320975855224650 149537410451444690)))))) (.seq (.seq (.seq (.seq (.w4 123218009895900479 124769622550191814 108158724949220982 237216500630621578) (.w4 125330124328209318 160516832923950722 245520347444743638 66783144598379826)) (.seq (.w4 98873572583737190 96622747595245386 66923688837713310 65938534995527434) (.w4 66359755225892686 162342709366688942 118717519843626466 123609273808522734))) (.seq (.seq (.w4 277185264392279838 76633660615755878 162342709366687866 125471093839961546) (.w4 68789246442541210 123224130187103673 219769162326542886 162342709366687866)) (.seq (.w4 125471093839961546 124485257055637658 91270926341150823 123503775384280158) (.w4 83671020365354678 66078271636047790 66641238779955406 99015100327464398)))) (.seq (.seq (.seq (.w4 268320975855486802 149537410451444690 240839611555712294 119277604919115834) (.w4 777395542099046 68755483708820270 124765108629081386 215402473394211854)) (.seq (.w4 220329376448713282 150241845250429450 101123237667605238 122091770516671226) (.w4 124627944604765674 63408159361404370 105062560196266814 211743367371097962))) (.seq (.seq (.w4 66078271671306938 65796788090509014 118717519843627526 215437653503184366) (.w4 123638942251946841 274793770822078630 258291790319914446 38214014213620570)) (.seq (.w4 65515304512724302 118717519843627526 219800567181807086 6125677887948901) (.seq (.w4 123078513464383318 123223150808602122 34838839937800458 74808681764029394) (.w4 125328749929236602 98875578250370690 268320975855224650 149537410451444690))))))) (.seq (.seq (.seq (.seq (.seq (.w4 43422297749786806 39617905774631894 171066440737295374 124628773393334738) (.w4 245133319355961626 123784520221138053 108586452062765714 16401137926865478)) (.seq (.w4 83110054715002278 124343587510749102 163048179274290390 65796788090507606) (.w4 118717519843627526 8909127037029870 34836284526888206 206821528097327602))) (.seq (.seq (.w4 186269847643687102 7951970924172698 154042401538375726 65515304506560670) (.w4 118717519843627526 274793770821422574 150522547164351950 198475286807514578)) (.seq (.w4 7924325343627134 39483572096402014 34833011804798994 154039777551912366) (.w4 125328749929236558 245522275890568834 156853930140437242 65938534949392922)))) (.seq (.seq (.seq (.w4 178533692485076814 43422078677224750 117589970535517658 20478517940754263) (.w4 51721712180201126 123785035657315290 125187428491926290 122796978422746586)) (.seq (.w4 154464369343007898 211743285905264982 105063071375364262 274793770744219498) (.w4 96620028994719182 99015100211727826 66501553538139986 66078271671306078))) (.seq (.seq (.w4 125049821923316230 215437533271104970 72976139437541445 163611090566185018) (.w4 123638942277770950 162342709366687822 125471093839961546 124349957002301594)) (.seq (.w4 220156097068602582 162344509012905154 125471093839961546 210195215272743066) (.seq (.w4 164315993451862866 125332460835112754 156856713446366850 215401889287444138) (.w4 179794239581523410 194008627066243834 66359755225892618 125047274952527022)))))) (.seq (.seq (.seq (.seq (.w4 65796788090509014 118717519843627526 192992696653909486 123183071254612298) (.w4 117304754637968906 4152462434310246 775265298091454 122934696675578622)) (.seq (.w4 43424994907199318 124768570314000178 164314181088383514 245522469215737834) (.w4 154040129559006674 114211008048205282 65657055593826138 66359755225892678))) (.seq (.seq (.w4 187677235581357546 65938534995529174 178533692485076814 215438473819524398) (.w4 271840156032893549 154037681372463762 43422108736098770 38491726724374063)) (.seq (.w4 62559000286958334 123926954308600714 198512501598391582 118571817237940094) (.seq (.w4 66219271189764918 178533692485076822 33148242027285806 187677235385798090) (.w4 156715980280630762 74522800104837971 123219427066840946 70724206423245262))))) (.seq (.seq (.seq (.w4 162342709366687822 125471093839961546 122938978670547098 260576823550318423) (.w4 775565897302018 123503560724779654 122936792548180618 160515806424014382)) (.seq (.w4 64813403729363886 46940546008813006 210227948484103658 171072067126101093) (.w4 123499192649423967 174024178557847642 122937952090130802 15833467818806702))) (.seq (.seq (.w4 97042284472634666 156856713413859202 179799728638855074 98731164303166818) (.w4 114210754641332078 65657055593826138 205691642539083590 162342700776491774)) (.seq (.w4 125471093839961546 124201917983690906 64814584959539178 274793770856943054) (.seq (.w4 43988876978329431 122934696445936274 64816028037223370 66078271667244414) (.w4 118717519843627526 195792366 0 0))))))))
def a6 : List (Nat × Nat) := [(1333,1085477474311667747),(450,5687324354331381968030020008289892951523475594),(771,742836868731332237303008747537),(1561,239474718390600318173065548882228419466241901106323488),(56,99153250925538653493252645123095499545370269295873781282313076752),(1825,124527218575550454009405585),(488,42374132435164520899433149798915047459),(601,129968417979652144362807469),(1530,631422265417135102715146862627),(1931,20771155060627471237833344222555824145),(1741,261358127755648177656875980268221686480928),(1815,174244678749391619208863289933411700367392),(1493,7040593540038895853819948042555145101284928085893169858456526084515323908)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 274793770821424981 124201918063775190 164598220086253546 229620798433497674) (.w4 115337535056846430 158123595622190554 66220473742069218 205691582551230294)) (.seq (.w4 162342700776491774 125471093839961546 124453539886207130 114072327879725710) (.w4 31322043404982486 21743948423169274 122934322801480890 150382707256794742))) (.seq (.seq (.w4 66220473734860974 99015100266907478 124627944410122066 119142669933151150) (.w4 124348144525050866 101264439143503062 268320975856011106 149537410451444690)) (.seq (.w4 43988876978331255 119134784260342418 26671448432221791 29344945326981126) (.w4 114915120738667974 150382582701561730 162342709366688942 125471093839961546)))) (.seq (.seq (.seq (.w4 124349957002301594 159670462372058326 99153260756538546 176418197751136718) (.w4 274936973555992434 100137319438550918 167129051179191718 65657854508469214)) (.seq (.w4 109848639837112134 124625062487460730 119137915318507222 156154816893354994) (.w4 164319390809786162 65796788090507802 210196981763871238 178530067498339630))) (.seq (.seq (.w4 274793770856943054 67486222160140003 15833467918421414 211742512726088798) (.w4 248617731880454050 64815903483172234 156153257960082906 119140698595594778)) (.seq (.w4 81137663971758362 98870102118436014 124626789063657290 65796788090509014) (.seq (.w4 118717519843627526 124201845077642734 124349957002303466 47506999602812118) (.w4 43981979340706926 218498702325776850 154322334848195238 154043642897177498)))))) (.seq (.seq (.seq (.seq (.w4 114211008094998798 66783144479229786 99015100266907494 268320975855486802) (.w4 149537410451444690 124201845054443986 64813322182399978 274793770856943054)) (.seq (.w4 87330233781885715 16403715022067666 75509461465238950 154182744042571666) (.w4 103940865152324982 154039159064433214 87752450478510238 66501553538926442))) (.seq (.seq (.w4 99015100268742494 268320975855486802 149537410451444690 125333306943538094) (.w4 97184963164053122 75547261523659082 75509470087681873 114214886449285834)) (.seq (.w4 205691582356850522 162342700776491774 125471093839961546 97185645070094490) (.w4 21570325510688158 4157126999475954 168818235906657710 120544706246023778)))) (.seq (.seq (.seq (.w4 22456002635041622 103655464538932210 104924378267716814 124625062487461038) (.w4 65796788090509014 118717519843627526 124201845077642734 124349957002303466)) (.seq (.w4 274409332569609430 50040468694435185 39484963645100270 246931398753977982) (.w4 149538282447510790 160515793565978802 35538193755341742 161637646643462782))) (.seq (.seq (.w4 119138864615326298 260583313269365611 21743948423168310 22455607309179754) (.w4 261456080596435954 75373384188235181 237920523186276434 204144702722609550)) (.seq (.w4 123781586910515774 210195212242984198 125048872819297738 81137698276050762) (.seq (.w4 65938534865504090 66359755225892686 118717519843627526 274793770821422574) (.w4 124627944523632078 634845713831915 43987888998784590 277327817719514930))))))) (.seq (.seq (.seq (.seq (.seq (.w4 153619531989189758 114917271581199742 188240159716216294 260576059091918198) (.w4 39478422461679214 100143053054477210 109850297761336674 122656447047337818)) (.seq (.w4 65796788090509014 118717519843627526 108161658350538222 243268500336477146) (.w4 123357497331746130 187677235441506282 56264512067669482 124490217890713005))) (.seq (.seq (.w4 124349957002298942 123360211886478550 64392671973578730 68758640408592670) (.w4 259173571839724974 150382574117656894 66078271665017006 205689838599736058)) (.seq (.w4 162342700776491774 125471093839961546 125327792200683674 124342659847757442) (.w4 115340945269527766 27380307105318511 125192032624640786 56371314789779238)))) (.seq (.seq (.seq (.w4 633342320115954 31315081179366286 262548741725818310 154180965959538514) (.w4 124767303206637010 154040838202787390 150101223722651826 66220473739447778)) (.seq (.w4 66359755225892694 99015100266909070 268320975855486802 149537410451444690) (.w4 215402490582733266 274793770714467330 60976233917910478 174309231240086634))) (.seq (.seq (.w4 51724787470108454 124490217845229474 113934605505465750 149959313792506378) (.w4 114211751124340910 205691582356850522 162342700776491774 125471093839961546)) (.seq (.w4 108163333363404954 274793770714467638 124203777848446414 259171844200695358) (.seq (.w4 274793770794426054 124627944523632078 228037074345070002 169948615492178162) (.w4 58900496643067250 272967786811692930 15130742652997074 96482894925334322)))))) (.seq (.seq (.seq (.seq (.w4 154038239766711754 104501401325342998 125328749929237678 122658448556367490) (.w4 65796788090509014 118717519843627526 124627944488111598 211706083972287922)) (.seq (.w4 84661027560822530 114211660890966710 205691582356850522 162342700776491774) (.w4 152775201557224123 149538282381450614 124201845100613902 52708047010863802))) (.seq (.seq (.w4 124490638638907410 178530192078867758 149537410457345482 56228399876214158) (.w4 274793770742517118 47926842239680942 240773231766212054 124201844971609325)) (.seq (.w4 41314774440810982 53551978143357142 49469242219626498 171072243470499862) (.w4 240736067343025362 154039158851437906 66219524592570646 178533692485076822)))) (.seq (.seq (.seq (.w4 122094334667853102 187677235581357546 123360211886476702 123640436978948074) (.w4 124032259343713854 96898772449170574 14854924151360970 121811356450232878)) (.seq (.w4 158262649389385510 227366899503663010 125049826244889954 98870561682688314) (.w4 66783144478705482 124349957002299238 65938534995530966 123360211886475086))) (.seq (.seq (.w4 124767303330371562 83672162812107450 109849387137437114 268320975855748954) (.w4 149537410451444690 106893169870277635 240735281421028818 123780336963094858)) (.seq (.w4 162342709366688818 125471093839961546 220994758116839578 109849129480034638) (.seq (.w4 227963272709211994 180642255161724353 39480372573310438 640923000310558) (.w4 47929462308146598 227928169940320686 81981586335403490 7605430062478))))))))
def a7 : List (Nat × Nat) := [(1943,304914270376682770969816426970778528145425),(536,154147450948360826231578783),(1754,11142189238979213516835),(1530,77077913258927622963396643),(1728,20771499869022907097553364129331544081),(1939,1312255130847822489977562095648),(1666,5172611198297170356073436658638883),(1237,4237484613616858204046436088621474251255799843),(399,77077913258927617124712483),(1619,7849923939182136428759005787431074),(1770,68139157398608330864275676024765562044103124615414263653669770149072755636388979164864543)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 36384444189318057 230742876872183246 66219099299974458 178533692485076822) (.w4 215403289447435566 249214706503322934 125330540929293917 240772385658576514)) (.seq (.w4 34836009552905889 102672827560692722 99859374948948098 152775201725942990) (.w4 40041411157755334 122934859651024562 249179363197131626 153619665197403102))) (.seq (.seq (.w4 66220473739447778 66641238796076886 122091796287261502 124626789258563050) (.w4 65796788090509014 118717519843627526 56225736986267118 215402490641452494)) (.seq (.w4 249214706547495198 12040483409694153 107596943132528046 180500658694065450) (.w4 99859374964544498 109848811675913422 105062551606070446 66501553538926442)))) (.seq (.seq (.seq (.w4 205691582409017182 162342700776491774 125471093839961546 12599804250099998) (.w4 149956405893467526 150245654859678682 40044413341733114 22455164933046278)) (.seq (.w4 124342681443044794 56231200160290006 220786622953491926 64810075141250761) (.w4 50036775078399450 22025423370650738 123638568797405802 125331421476494250))) (.seq (.seq (.w4 56225736963071618 215402490641452494 158265664469375915 223706028056845462) (.w4 21182355897647754 85076243375652866 273245585296524670 46944248255155642)) (.seq (.w4 154037642758527498 81983403185213614 66783144479229786 36384276579157862) (.seq (.w4 123360211789348986 68752228149303274 98873572529740094 249179401833613130) (.w4 65796788090509014 118717519843627526 187677235464703470 163016354780220906)))))) (.seq (.seq (.seq (.seq (.w4 237357109306397258 119275728017754914 66220340554172234 65796788090505046) (.w4 118717519843627526 124345296985329134 224694453671138518 100279211248682050)) (.seq (.w4 231164943147408682 14003639973124310 211125559952634 246924586912383590) (.w4 234542831940078626 262970095276853030 120546252455613430 56225736851004330))) (.seq (.seq (.w4 205692737842122162 125049826244890070 98870102118435750 66783144478705482) (.w4 65796788090505062 162342717956885310 125471093839961546 124349957002301594)) (.seq (.w4 198091778525861078 113649273612733114 66220473739451954 64812909889259350) (.w4 124765215973379534 125472425225821374 175578402763640986 119142266205178994)))) (.seq (.seq (.seq (.w4 121111482975718278 125048881458518158 259453242856903634 103833774429378538) (.w4 259028513402324069 123922977038861146 263392870269129510 96622730422720618)) (.seq (.w4 81137492142656946 110410576163572910 162625850791102314 124343548894974482) (.w4 258890417361851606 149537410492075362 112105795515391182 125048881458518158))) (.seq (.seq (.w4 215406708240225234 85360625055272422 122935130326633910 15130390431735302) (.w4 103797404619443314 121109447220204026 154045206357283710 109849425882976414)) (.seq (.w4 66783144479229786 108019705360877414 46941679821195058 162344371698470362) (.seq (.w4 125471093839961546 125333307069501594 195663461909077634 34837469869709542) (.w4 40885415190402074 352185183962214 36388545869447190 153760278160277934))))))) (.seq (.seq (.seq (.seq (.seq (.w4 221838577453827890 123640110667368698 92395224141991342 268320975855748954) (.w4 149537410451444690 187677235581357546 87189181749627578 170083722288630314)) (.seq (.w4 76353319481708822 268320975855748954 149537410451444690 16261229481069099) (.w4 123643202978123050 76354672450013738 258890417378495846 187677235567070562))) (.seq (.seq (.w4 108023656873004522 211743367460622862 114215045344725690 268320975855748954) (.w4 149537410451444690 123364347904724078 219765407563746762 11892384453170442)) (.seq (.w4 259027370952295526 118151348529594818 104078321376106370 162486217081163186) (.w4 114211639485860974 122656447047337818 98875578240666982 124343548855387978)))) (.seq (.seq (.seq (.w4 258890417361851606 178533692485078370 259454123302653230 261564412672937450) (.w4 39585587412667706 15838652070429802 247070233642601922 175573338997065978)) (.seq (.w4 177827071615372482 122937969322167058 23152001903034974 261564412513684798) (.w4 109848111596244282 120686122210363226 187677235385797630 120549559484876086))) (.seq (.seq (.w4 118717519843627526 215406643839307246 123605868016111082 243694393642648234) (.w4 109848841701625314 268320975855748954 149537410451444690 123785194630745550)) (.seq (.w4 181767977954675590 68472552637799622 122937965005052694 125049031554826910) (.seq (.w4 99433571762243402 125328749929237554 124769510881697410 162348610702351550) (.w4 125471093839961546 103797675286401178 39759123459575102 118853270648331458)))))) (.seq (.seq (.seq (.seq (.w4 243973832892157362 125048846941753674 99433571762243402 122091787697065010) (.w4 187677235385797990 120549559484876086 118717519843627526 215406643839307246)) (.seq (.w4 103797675341712874 180679659969252670 185143952035354345 175573227286498790) (.w4 83109303112635946 122091787697065010 119278189034802174 259175521657881518))) (.seq (.seq (.w4 775265241992630 180640317973273794 120688123719386930 120549559484876086) (.w4 118717519843627526 215406643839307246 27346167624961514 260582544448229890)) (.seq (.w4 163474145540244462 774930242149574 16396662811463094 124201845106609574) (.w4 149679019818687246 83110067599642802 108019705308710746 46941679821195058)))) (.seq (.seq (.seq (.w4 162344371698470362 125471093839961546 125333307069501594 243725313113005698) (.w4 247490693674765749 35680739426639346 33144853216828750 108586404784967114)) (.seq (.w4 99717494961540518 109848841701625314 108018038861532334 151370605558697406) (.w4 64817518275658854 46939635475746254 162344371698470362 125471093839961546))) (.seq (.seq (.w4 125333307069501594 34697109274992258 125331318397668794 259455287237746306) (.w4 216638411556460522 172197675049621226 120123232517196106 124201844974230862)) (.seq (.w4 39622587532778250 125049877882273814 105907496226588490 120684412813511730) (.seq (.w4 187677235385797630 120549559484876086 118717519843627526 215406643839307246) (.w4 103797675341712874 226990862 0 0))))))))
def a8 : List (Nat × Nat) := [(1710,40047537127971703448721043226120970257),(1642,1961808328311827371882978023209390875403456309710580465670),(1530,9408924958365187637283),(1576,1094416072420102097009351303322),(737,9408924955058062614563),(1466,222168025414122268244914908753885061418028213240869483965997727790),(1731,9408924955058062516256)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 15133031879347633 103797675312742866 259453238663646682 99433571817691114) (.w4 162342709366688818 125471093839961546 215439637754613914 236934080718248521)) (.seq (.w4 84521316567683498 123077976696096666 125045758782541222 66220340570556378) (.w4 66641238772090710 118717519843627526 187677235464703470 118574639027655186))) (.seq (.seq (.w4 82544953060007103 269168901270870606 177684843601005994 155728120445473698) (.w4 70722587266977250 66078271667243322 162342726547081422 125471093839961546)) (.seq (.w4 162768632737632410 108301133220875618 258890417410870570 73114184158188051) (.w4 123644418408126302 176278525460027534 123360164556245886 15551945597193646)))) (.seq (.seq (.seq (.w4 124766822267948454 65657854506638526 76353439718115142 268320975855748954) (.w4 149537410451444690 187677235581357546 125158713427692898 39339673526403942)) (.seq (.w4 151366937560419802 119277587656409662 172199444616121358 66078271667246886) (.w4 118717519843627526 63546702015827438 274793770882767946 259453242892291534))) (.seq (.seq (.w4 125157175828876294 221735681845822310 38212699938560810 39339918419496370) (.w4 493674312172562 23995804060422990 123641197119735230 66078271642341542)) (.seq (.w4 63547539512037894 274793770882767946 259453238597324238 175577917416475962) (.seq (.w4 178529320307070758 163753562255887662 124067979568159246 83109139770835802) (.w4 66078271669865410 187677235581356458 108301133207902186 162486217190743054)))))) (.seq (.seq (.seq (.seq (.w4 65657055773920610 149537410492073798 268321379620161782 234718569175780834) (.w4 120120552457571781 83107486242246114 162342709366688818 125471093839961546)) (.seq (.w4 254810950122016922 180112105811023850 62421978840371885 153901011252217326) (.w4 124167280352629010 186267077418488906 53409879014573130 269586479536608254))) (.seq (.seq (.w4 233556415382755342 109848111540799306 125472425175091034 254807161958764698) (.w4 124349957002303466 108301133091640534 268322384707001534 233592669268938210)) (.seq (.w4 151366482392454689 208507947187637722 162342709366689250 125471093839961546) (.w4 254807161958764698 124349957002303466 258894527714235606 120121905256896295)))) (.seq (.seq (.seq (.w4 75713880722890 775565944882078 151371073865059342 99576761732105526) (.w4 150241858186055018 162342709366688058 125471093839961546 254807161958764698)) (.seq (.w4 124349957002303466 119142201777394902 184266920938114054 124060866968093382) (.w4 183032868145008042 177682709099388386 256499568013416462 70722587266977078))) (.seq (.seq (.w4 254807161958762810 124349957002303466 259453238534935766 99720411192954170) (.w4 84514951375425866 109851972769878946 268320975855748954 149537410451444690)) (.seq (.w4 2189293121868799 70976499813638 177684843621582318 65515304571572390) (.seq (.w4 254807161958762458 119137962644674538 176839233310100486 66220340687343014) (.w4 178533692485076822 34696354399194414 123639462095424974 259457945823417342))))))) (.seq (.seq (.seq (.seq (.seq (.w4 171209446177674147 19076043634969862 244536005402759594 34693369444765146) (.w4 84520573538864570 122937239207741338 119137589111232294 125049843420959002)) (.seq (.w4 83107645155903306 66220340585761690 178533692485076822 63547539512036654) (.w4 274793770882767946 162625850903825870 15137252623883470 20055098649287930))) (.seq (.seq (.w4 36527101422801402 493781821361510 176699500839502398 174303987066012262) (.w4 274793770714464894 123783206127734950 123643610974849802 123467685977988170)) (.seq (.w4 122939446843086050 70725168624242854 268320975855748954 149537410451444690) (.w4 104748813961727374 121247573255066790 212027561114799538 117586646128590994)))) (.seq (.seq (.seq (.w4 187536412030472694 233416742955978154 58200481241435402 42573135361282974) (.w4 212371120526558 20055094238707726 174303987084886590 149678092026970750)) (.seq (.w4 150241965505581222 76353289394260046 268320975855748954 149537410451444690) (.w4 120690782305060622 123779735794158946 215406502140906958 42611309237571018))) (.seq (.seq (.w4 102248982959949889 103519472944878554 123360164560308834 15551945597193646) (.w4 104922080460475690 162342709366687866 125471093839961546 39167257510613146)) (.seq (.w4 29344631793713162 215542399141876798 191478174124808334 150101120599921554) (.seq (.w4 104921796937321954 162342709366687866 125471093839961546 274793770741338266) (.w4 254806337452969314 123779327643817962 124202132793924006 187677235418045706)))))) (.seq (.seq (.seq (.seq (.w4 22026948121761775 3877215328343066 153760273869381058 157980070710247535) (.w4 125051836310298046 66219318351955786 65796788064814934 118717519843627526)) (.seq (.w4 120546621750316526 3874045565013374 124202132793924006 124342685527514378) (.w4 259452594292724950 215581221473029478 72144723187937 186830203520486686))) (.seq (.seq (.w4 34833973626213062 123362986357493166 149815763091521646 120690782305060622) (.w4 124345348419689678 124207407158334678 99573072331611402 179511364444395943)) (.seq (.w4 73401508881695318 172197773872270706 77619883941893126 125049839126253850) (.w4 104921955850979146 66078271636048946 162342700776490990 125471093839961546)))) (.seq (.seq (.seq (.w4 274793770741338266 259454153362838030 187677235440714766 261564412617628746) (.w4 122936792478845706 225220129688721830 633630091843078 194289041161655150)) (.seq (.w4 153760273869376938 123779735664920334 34839102052698890 259457945823413570) (.w4 187677235440189846 18368005350921071 22870776029847114 14290196027084214))) (.seq (.seq (.w4 117306756095738846 149962436074999042 66078271630807210 118717519843627526) (.w4 125328672697421294 99434812980797058 215406502140906958 217687009455704434)) (.seq (.w4 11477228559336617 263532722955687350 44543713618760150 40749238981428402) (.seq (.w4 492600537318554 39478074517028870 30752328800470110 123075996615251346) (.w4 118573724161871278 202741802 0 0))))))))
def a9 : List (Nat × Nat) := [(1530,1148550409552986147),(379,85408051050518320816847958078866702371),(706,8892262998613776990243),(302,8892262998613575663651),(27,1940337708676094932777563601853651405240524817),(1641,596755108650759459903841263633),(1155,596755108650759469254388023331),(1546,9545582648725626057177591847010218551395299671991112536224721901354276155909681641841441560195696463564480004102)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 162625932583049257 122939622877760998 149819624195430822 162344509039513878) (.w4 125471093839961546 125328672671862938 259453238534938242 124344605471605774)) (.seq (.w4 42579663912244438 123891225480072574 216668982003047878 175578179407644922) (.w4 85077897115143602 65515304548110494 66078271667243290 120690782305060622))) (.seq (.seq (.w4 187677235440714766 261564412617628746 117449142776433418 164036309507313126) (.w4 118717519843627526 259453238561803758 99609996288004658 102249545566458565)) (.seq (.w4 122376436798919654 63262688723803382 633342319985810 186688950486368870) (.w4 99575524869866130 231024171438248494 125049950798811294 66219099346242386)))) (.seq (.seq (.seq (.w4 178533692485076822 63547539512036654 36525061418585578 254810950122016190) (.w4 99439017835436010 62559717533385914 15840915334563198 225254110470148602)) (.seq (.w4 121110967589214662 85083639494677374 153760273869376274 81981586335403490) (.w4 162342709366688818 125471093839961546 274793770741338266 123779735794158950))) (.seq (.seq (.w4 215406502140906958 42576124865482186 124027955886362074 181062560540984074) (.w4 187956781893881162 168675050259547270 39621363215958614 224829647349285678)) (.seq (.w4 259027465681174550 122934902615770346 231024394667494162 261561736768062650) (.seq (.w4 259453238515142078 150241858131266918 65515304571441426 118717519843627526) (.w4 63546702015827438 274793770882767946 158232040304217550 62000273245410078)))))) (.seq (.seq (.seq (.seq (.w4 223706028103633138 32582092264510322 49469250857140226 190915623580536254) (.w4 150525682568856886 150241858131266914 109847720715161058 105062551606070074)) (.seq (.w4 268320975856273258 149537410451444690 43984053705705230 254806681035279802) (.w4 124626853442426858 125332460835118286 59856913869643394 122374907699332414))) (.seq (.seq (.w4 155590484031247558 158262597975740718 52006292330976174 32441599587849074) (.w4 154321918087200786 124490716072975950 16403341359521326 154040988537914594)) (.seq (.w4 153619553560760498 81981586335403490 66219099346241850 66641238796076886) (.w4 118717519843627526 63546702015827438 274793770882767946 259453363151375822)))) (.seq (.seq (.seq (.w4 57773934085508366 123924922800472870 244677696342396358 221031517754563354) (.w4 150381783809329394 65515304548110506 66220340570556698 178533692485076822)) (.seq (.w4 63547539512036654 274793770882767946 182645337715576270 67909602741917133) (.w4 224268948150094694 38496348184052702 40040242822582458 211125559951670))) (.seq (.seq (.w4 275212822071804518 119843544165581458 66219271189368994 178533692485076822) (.w4 63547539512036654 274793770882767946 259453363151375822 182643417806342934)) (.seq (.w4 58336683245245861 182610681480549234 63547561010073754 274793770882767946) (.seq (.w4 253368237380275662 62140241971584546 38633911741253346 63262688782523978) (.w4 71749632984642 31877056145457174 58336674648490910 149679019738469234))))))) (.seq (.seq (.seq (.seq (.seq (.w4 254807161984979122 43703583711367634 109426478937316899 121950655125326154) (.w4 48204417328024966 45389770790733106 66220340636616390 254807161958762326)) (.seq (.w4 124349957002303466 150522547139056854 149682236849855794 162342726547082154) (.w4 149537410507152842 177086027552329006 177261720736699302 119136837325887222))) (.seq (.seq (.w4 22167363705570378 68049111874342370 105062551606069166 268320975856273258) (.w4 63547539512038354 227365091187039306 271416036741287214 215406643816109126)) (.seq (.w4 274793770856943054 100980924072233571 154040035011396874 215406502222040554) (.w4 43988382999318994 182715299506884790 235810491646415258 83670895891518382)))) (.seq (.seq (.seq (.w4 150100252969602494 92396697359814114 105062551606069166 162342726547081422) (.w4 125471093839961546 124629619623399578 158684014786747598 80577621742129562)) (.seq (.w4 81983403160701258 66078271629363514 162342726547082154 125471093839961546) (.w4 81877665487196314 218784824495380717 81842485172306578 34836310201407946))) (.seq (.seq (.w4 124203687591085010 43704477150420514 182610569920715070 153760402714333466) (.w4 66078271669865954 99010822426397434 268320975855486802 149537410451444690)) (.seq (.w4 187677235581357546 124627944549456970 224517052202163406 4158432663110806) (.seq (.w4 153901144469210598 43703583751344402 32581941976537327 124201845101495930) (.w4 209776079129220942 149677997717132278 92397977323638962 98870102118435970)))))) (.seq (.seq (.seq (.seq (.w4 65938534864979786 178533692485076814 125331296900025646 124629619623403138) (.w4 123215870812036302 182607344374972858 218178492287356366 157561500344715594)) (.seq (.w4 99152758301331810 102670070265879222 124487013686512406 123219435708547258) (.w4 118571808547078598 104922080460477510 66219318393244422 65796788090505046))) (.seq (.seq (.w4 162342717956885310 125471093839961546 187677235439145114 43984173924818126) (.w4 61292926494479431 188241899010591974 5704522079341866 181200699634419346)) (.seq (.w4 19351999642142326 43137811902563410 41588539879135910 211125560606722) (.w4 21744614133924454 123787019866538102 150241965505581222 65796788141363474)))) (.seq (.seq (.seq (.w4 118717519843627526 63546702015827438 259453363177200714 24004127804949466) (.w4 187677235495505338 275248685144148758 18507574576611837 39336134438224442)) (.seq (.w4 123498080223298646 63547556714975398 125327792290470986 182610664292163202) (.w4 266456780847648206 254951838057961398 125188227296332118 240596579798290786))) (.seq (.seq (.w4 123360164587968134 15551945597193646 104922080460475690 67344904726842418) (.w4 65515304506558658 101262630830279422 268320975856011106 149537410451444690)) (.seq (.w4 121530409881636238 125332306215633882 154183645947960962 43984264102613282) (.seq (.w4 182329201282621070 187677235465228466 214524647670357066 192882465281609034) (.w4 179412366 0 0 0))))))))
def a10 : List (Nat × Nat) := [(1843,1085481323072127011),(312,72846045673885941708906513),(1595,4178490839001348609148803944308753),(1297,72845160108573213711425553),(1955,596747551646343274769296941073),(1360,596747548030763416424345247761),(1287,93700643251597278196596771),(1368,4138937343725992856743015480331239644718562643540354704000976241459090030615594831689424279502888)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 118855375232636257 66220340636225810 66641238779955030 215406502025301390) (.w4 187677235581357546 65938535045600982 178533692485076814 122235072156208430)) (.seq (.w4 61293042381788515 17945775674032282 96059213580272486 150101107732452382) (.w4 125333307065173774 124628773393342082 201471196212075726 102673875534548198))) (.seq (.seq (.w4 1763872405392814 58198741857011346 175148394834366650 240028351225595506) (.w4 31878348948702322 492604870165278 39337337028673542 191474527617221718)) (.seq (.w4 149959592834178702 150241965505581234 104921805527519502 268320975855748954) (.w4 149537410451444690 215406502025301390 125327792130825422 182610664292163202)))) (.seq (.seq (.seq (.w4 124166992527297998 123219435757051318 118571808547079050 179792749273743362) (.w4 120544972391776314 123638942251943138 150241858131530822 73537414352014818)) (.seq (.w4 66078271636047790 99010822426397434 66501553538139986 178533692485076830) (.w4 63547539512036654 274793770882767946 117594089467874766 223983770940380231))) (.seq (.seq (.w4 48203850377268510 45957616842114678 149819757205980406 43703583751341838) (.w4 83673837984711899 43669207952853234 108580550685165298 179798543187512762)) (.seq (.w4 125049826213697854 68049395343231258 98870102118435970 66783144478705482) (.w4 65796788090505062 118717519843627526 274793770821422574 120123034998083030))))) (.seq (.seq (.seq (.seq (.w4 36525155685305802 124347143716146610 68088333676647638 189646456435711325) (.w4 147849256403931262 146160359297323102 143767744683773994 141375142955257830)) (.seq (.w4 165018461178236846 154886268264190190 148974997395537946 188098881101959106) (.w4 58196826245629654 20061038473055638 154041701597778198 66782616239279042))) (.seq (.seq (.w4 205689778522752870 154181584363917778 207662852168814606 101265719003384778) (.w4 65938534865766242 158123002962577230 34695559736135954 140675505651518906)) (.seq (.w4 138419561207500682 136308434455826258 135041754132057878 133352852708069106) (.w4 131100988468170434 129130599204720258 78889527768452682 124067562846881610)))) (.seq (.seq (.seq (.w4 66078271642338310 128286797024006662 127441689212554806 126878722078740002) (.w4 126315754944925202 159951988891389438 149678882385497590 129977888896257538)) (.seq (.w4 178529126939298046 268318098282057186 36525155685305802 254810950122017862) (.w4 136765827009943530 272961524749370465 124767539420398434 195136146186242174))) (.seq (.seq (.w4 240872265121990682 149959567003684654 274793770741338286 36665880367271382) (.w4 101265719003386254 65938534865766242 123497891450259278 36243689340607274)) (.seq (.w4 66219524482731466 149537410492073814 178529126939298810 268318098282057186) (.seq (.w4 254810795421404606 24458866056435690 171776214215366665 24420507787792710) (.w4 106189727131966250 83107988808733326 65656445708470106 178533692485076806))))))) (.seq (.seq (.seq (.seq (.seq (.w4 124205396993183022 124061210644513786 215406502136185862 124487018056715726) (.w4 5278820845979534 20197025902566078 26669769076047878 25826241818854138)) (.seq (.w4 150241858131529154 152913220389507242 153618664606339318 68051276577575378) (.w4 24004127804949466 24423496963788218 35821481206947022 254810795421404606))) (.seq (.seq (.w4 66078271642343402 118717519843627526 187677235464703470 55099290580782518) (.w4 915959774643294 217372806728581986 150101107733632226 63545009721641406)) (.seq (.w4 65796788090509014 36665880289152454 124627746959596934 68050374662099294) (.w4 274793770714467810 181624312260526762 124204499469796022 182608005800330234)))) (.seq (.seq (.seq (.w4 66219524649983050 178533692485076822 124346134481538350 88038313743979734) (.w4 84098429865105442 265926067692571954 156435591843880242 68050374662095542)) (.seq (.w4 124204611012857266 35818805364196370 154040769620151638 66078271642340834) (.w4 65656492965037946 66782616234559302 254810950122014566 259455836993820650))) (.seq (.seq (.w4 162342700776491774 125471093839961546 24982086542921882 62139421531768390) (.w4 203019902396204770 262974334259758426 227368905175931094 194992977787031734)) (.seq (.w4 25404497536943878 492600537317378 32300243597853578 33149023627839098) (.seq (.w4 150241858131267866 65657429286522338 66641238796076870 122091796287261502) (.w4 125333307065173774 205693566686011010 162342700776491774 125471093839961546)))))) (.seq (.seq (.seq (.seq (.w4 259453363126079642 182610642874469682 230605231767979591 61996570924228194) (.w4 56367294922032862 14003639990945198 211125560607030 223139951380333174)) (.seq (.w4 123780100628743654 120122382010879410 56509891963198814 149679019818944966) (.w4 153760291045314738 66641238779957518 215406502025301390 187677235581357546))) (.seq (.seq (.w4 65796788090509014 118717519843627526 124627944488111598 79974506291600590) (.w4 125189751938942834 65656492918899518 178533692485076806 124346134481538350)) (.seq (.w4 122936801086739670 62559000313566278 22455164948906598 80861496405361626) (.w4 80298762458041290 273664731269367998 66078271641292258 105062534425676014)))) (.seq (.seq (.seq (.w4 124631431979009806 122936801086741710 254809008714748998 223004277753714666) (.w4 66782358451719482 178533692485076838 223037357615287790 62847051854448349)) (.seq (.w4 28358618936312430 125191525714428714 119135905450625526 125328672697946286) (.w4 36247821139779202 215406501979164102 223673859992915406 266212138444457590))) (.seq (.seq (.w4 44826442730374770 211121265246230 28218736172532526 119699972004451358) (.w4 122094459248251162 160519491509618446 36243530593013206 215406501979164102)) (.seq (.w4 223668757571767758 266212138444457590 44826442730374770 211121265246230) (.seq (.w4 28218736172532526 153760407038657346 125328672671863054 259453363126083202) (.w4 215406502081659910 245629281838501326 273702995134056606 0))))))))
def a11 : List (Nat × Nat) := [(1257,1624518636545263939337708646324994378966875669162181702340308307673226),(1297,1085477466191192081),(401,72845160158166136597733411),(99,72845160153669140549795875),(159,31904068356776136868144075894493126691),(1584,596747552126431551973604319267),(396,72845160162676339804536867),(1671,72845160149132549063770147),(1944,12153946435084859590252041628324554692668428657892908901384196)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 149535061038276193 268321469854846254 124629619623398882 123784193843076302) (.w4 77618221740236387 118716635059260714 125053446925127838 125333307065173774)) (.seq (.w4 122939923533078146 152638157800543302 241299523030847726 167833262460441526) (.w4 124485364365200818 66220340609618102 178533692485076822 122094334667853102))) (.seq (.seq (.w4 215406502140906958 123784193843076302 203019313966646643 109393632190733122) (.w4 109462307551382522 49052364129895809 265361593116856562 158263001590077078)) (.seq (.w4 123781960501237898 109850297761601730 66783144479229786 215406502025299814) (.w4 187677235581357546 154321260995350994 105206690740112738 118853236484410854)))) (.seq (.seq (.seq (.w4 66501553718494770 65796788090505054 65515304523730006 125471093839958534) (.w4 122942384549990554 56509890822640710 24947423891227022 48208665050678758)) (.seq (.w4 150519927267853618 61011631971435602 774058357097734 31880693982625810) (.w4 56507087299871646 154042526125065850 122094356165890202 160517679154005774))) (.seq (.seq (.w4 85360914029022678 123920408786439590 124349957002298930 11336202231977174) (.w4 38914716749464650 71182650638958 62981930857201678 176134858719823606)) (.seq (.w4 46796990892016790 63547548125171878 125328436450362322 124342685558578818) (.seq (.w4 215406502015603926 99012501864910294 98876003403106130 268320975855224650) (.w4 149537410451444690 42010494781789071 26248338349819542 62840098187970274)))))) (.seq (.seq (.seq (.seq (.w4 160933423200535642 351846018781670 44966991418556430 176139793738040578) (.w4 149538282331508918 150241840952053926 34415888772436138 53132037595925954)) (.seq (.w4 259453363010601598 124348144646686478 176176537089152214 274933151034840001) (.w4 100136791091124362 22451402685484498 81983403156374542 268320975855748954))) (.seq (.seq (.w4 149537410451444690 125333307065173774 124628773393342082 182610642874473678) (.w4 274969520796536266 221033656522312741 125049031607520222 66078271667243290)) (.seq (.w4 118717519843627526 124203438510509550 100143113298708038 125156243749932454) (.w4 81001891576486430 109848145938418682 268320975855748954 149537410451444690)))) (.seq (.seq (.seq (.w4 56509891962801458 182610642888232382 39055771893533643 152635155516686342) (.w4 265364298946252202 121112062834972286 118996787112907154 154040980047205314)) (.seq (.w4 65515304548110606 66219464422132026 66641238796076886 118717519843627526) (.w4 254807161984323054 259453363126081514 34415888737438074 274793770734128578))) (.seq (.seq (.w4 123782274052984270 109009543977082502 235246476441360498 164878995095360410) (.w4 158547749364107506 107455608653943066 66783144479229786 205691642680772454)) (.seq (.w4 182610642874469682 274934460978499018 120547145736460606 65796788090508226) (.seq (.w4 65515304523734222 118717519843627526 39589388397383150 15130459126039658) (.w4 100283687718001451 154038300071759322 162342709366688818 125471093839961546))))))) (.seq (.seq (.seq (.seq (.seq (.w4 215406502025302170 122936801217678806 55806195883643974 187677235581357546) (.w4 124209223947062602 228388727978788422 123219478652853417 209913582464212006)) (.seq (.w4 228350339624143538 92396697359812850 63545009721641898 182610642874473546) (.w4 125328436450362322 56509892058090958 179798543278738878 65796788090506594))) (.seq (.seq (.w4 125047257772133114 149682236803848510 66220426648426474 178533692485076822) (.w4 228386322748214574 77620485329980889 245660226009368886 125049826216314770)) (.seq (.w4 162342709366687866 125471093839961546 160519491509620890 122936801217678806) (.w4 123780345553556550 228350348151037574 100283820828039515 36667220513066458)))) (.seq (.seq (.seq (.w4 120547145809726758 119705624319693762 66078271662264602 99010822426397434) (.w4 268320975855486802 149537410451444690 215406502025301390 122936801217678806)) (.seq (.w4 55806195883643974 187677235581357546 257170966942256586 80296516132997478) (.w4 123781552397293522 125193174958019470 120548597540918198 66219524565831838))) (.seq (.seq (.w4 98870540216895318 105062534425676886 101262656600869310 187677235387238242) (.w4 65938535045600982 178533692485076814 118857372435680558 123924931331426682)) (.seq (.w4 274932408047175218 221036074752443975 65656492965040530 66641238796076870) (.seq (.w4 105207467181314338 150667605397506991 775286741468786 26107626601512974) (.w4 105205092947133994 189650944775100174 124487013730683678 123920408872420934)))))) (.seq (.seq (.seq (.seq (.w4 154040808184284722 153619660931666086 65657429297008098 66359755225892678) (.w4 215406502025301390 187677235581357546 99016741021748694 268320975855486802)) (.seq (.w4 149537410451444690 228032521649196454 150525570690123382 61432633248482867) (.w4 59604072336131526 194996388020949230 60588684939429426 775419875624406))) (.seq (.seq (.w4 27232706144698378 26107613716349690 149538282335831594 153619665226633382) (.w4 215406502025301390 34418233791156690 123920271433338346 85361055696096718)) (.seq (.w4 121809015626958379 60595522528805370 352408556471766 26248364089475086) (.w4 149960460466852082 150101219431092402 110797141440005074 121110946143079350)))) (.seq (.seq (.seq (.w4 154183706009083254 125049946503974354 65515304535133242 122091796287261502) (.w4 125333307065173774 205693566686011010 162342700776491774 125471093839961546)) (.seq (.w4 259453363126079642 122234290434805174 262973414066849322 55522491899124030) (.w4 111115264387518622 66783144478705482 65796788090505062 162342717956885310))) (.seq (.seq (.w4 125471093839961546 123604253094121626 121809874751654258 162342709366688818) (.w4 125471093839961546 274793770795864218 202698747248053670 124203451496732270)) (.seq (.w4 28078101905740658 87048544016863410 268320975855224650 149537410451444690) (.seq (.w4 187677235581357546 119418363967773770 67491466288729015 124204593832593586) (.w4 59889090726003674 73537620534166974 124343510201206618 173358974116238550))))))))
def a12 : List (Nat × Nat) := [(1944,72845160171636253549510691),(348,58491082731275159800112061313884471331),(1261,46042498267582584319713371862806369049454390165638),(777,1228109365422743678227714539695),(1738,261358127755648177656875980268221686546463),(747,1247918824308831422844268642473),(606,1085477472701055011),(394,9150670538033376854051),(361,72846193247900111955623971),(367,596756922076382351853416415267),(749,85407848233871687857404122742089383971),(1231,717070562956465283673966998704847261018514804344111712777295490936663762054742051)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 99012501864911677 98876003403106130 268320975855224650 149537410451444690) (.w4 58196379657507178 274793770882767946 38071223831794495 185004679204372978)) (.seq (.w4 124765108579796346 46796990892020542 254807161984848038 124631431979014122) (.w4 123498080357260494 1201996105714042 173355237426266626 85787382753203841))) (.seq (.seq (.w4 28223211670801866 44824900778787730 75658204742910 156857348989848502) (.w4 245521507220525458 154040859784583486 125049843421352094 111115264352127170)) (.seq (.w4 66783144478705482 65796788090505062 162342717956885310 125471093839961546) (.w4 124349957002301594 160517679154009302 119418364008795606 61433095955121574)))) (.seq (.seq (.seq (.w4 63544034723830098 221033089750828755 123640479927440330 195978698552313554) (.w4 150664143613530350 38915133207021230 109848111596245262 268320975855748954)) (.seq (.w4 149537410451444690 125333307065173774 122937995070217858 123500966433723462) (.w4 57532175819934074 96057100549164477 124203451502496430 28078101905740658))) (.seq (.seq (.w4 125187750386270822 66782616276635826 124349957002299238 124629619623400662) (.w4 65938535045600982 178533692485076814 50881165560057134 223143064190684086)) (.seq (.w4 264519045063445938 66641238779955590 99016741021748694 268320975855486802) (.seq (.w4 149537410451444690 31882386314953318 187677235465359538 274793770882767946) (.w4 175290386481187503 121809355023123826 121110495097593206 214840876395468938)))))) (.seq (.seq (.seq (.seq (.w4 153619669496826210 109847609029758434 66783144479229786 178533692485076838) (.w4 122094334667853102 125333307065173774 160516832923950722 100137328104115670)) (.seq (.w4 192921484997627346 36245789525482345 175151594656435654 150241858011988874) (.w4 187677235581357546 259453363177200714 105484300232494518 1060780733859418))) (.seq (.seq (.w4 153619545003196922 188694339416821930 123782394337368201 188662243146400414) (.w4 50876604235062586 124485364372802962 65515304548109238 118717519843627526)) (.seq (.w4 124345296985329134 123502718866363606 70868945830906234 185003047067782570) (.w4 47781809823618598 72835337546698202 125333307065173774 124628773393342082)))) (.seq (.seq (.seq (.w4 189366089650736550 125191482906186118 154323490132657706 66501553718496182) (.w4 65796788090505054 65515304523730006 125471093839958534 57253161860141210)) (.seq (.w4 67209772175136805 65656261026059806 178533692485076806 121531384714431790) (.w4 67204519429441399 116750106859472786 117025379931984898 63546701938100058))) (.seq (.seq (.w4 274793770882767946 85361090055835086 157842872184934810 220329552562034446) (.w4 55522981505077542 105487457101484982 66359755225898190 111114255015152382)) (.seq (.w4 162342692186295034 149537410451444690 122936775456132578 96199602155394118) (.seq (.w4 177542036041433886 259452779004760470 99010848196987710 98871476507576146) (.w4 178530458284525386 125049821923314990 85079583855451594 179371043473789726))))))) (.seq (.seq (.seq (.seq (.seq (.w4 49470973228944830 125186930137038850 157982647632204726 109849425838018850) (.w4 98870102118435858 99010822426397782 66501553538139986 178533692485076830)) (.seq (.w4 63547539512036654 274793770882767946 259453363151375822 85361055691378086) (.w4 48204520407206839 22173062871582326 36522999599661654 150101116352007614))) (.seq (.seq (.w4 125333307065173774 124628773393342082 53166191238913230 124204593935093177) (.w4 33144741544398122 268320975830320194 149537410451444690 125333307065173774)) (.seq (.w4 122939923533078146 120544877965808710 203126289737647590 74804476967323518) (.w4 65657055593826138 51722853552588614 240594526803920506 15836732095011654)))) (.seq (.seq (.seq (.w4 34833973808136598 149679140081441278 66220143022378466 215406502025299798) (.w4 179793977728372202 65796788090506594 65515304523734222 118717519843627526)) (.seq (.w4 84516497586458094 182610642935154150 57498172470005178 85361055557551658) (.w4 273213558973205966 76635370012869942 118577353450784946 124349957002303778))) (.seq (.seq (.w4 124629619623400662 123502718866365646 57492773710399866 116747601915774506) (.w4 245663185134096726 36665906140088210 149681227432657914 117025220935880162)) (.seq (.w4 268320975855748954 149537410451444690 215406502025301390 187677235581357546) (.seq (.w4 84516497559461070 55522693790500326 123609608846773670 123221037763855006) (.w4 166850380733680938 100279267986179382 53130981192830314 55522693762584758)))))) (.seq (.seq (.seq (.seq (.w4 162345273540152722 125471093839961546 215406502025302170 187677235581357546) (.w4 182610643036605910 105486400471502262 16260270568605054 124767582370071862)) (.seq (.w4 63546663315245854 274793770882767946 259453363151375822 17527067943832998) (.w4 122091315242540346 85357838705823914 1200845036916042 273952239579665478))) (.seq (.seq (.w4 123360207622706166 70159774754867078 66219146608709914 65515304523728726) (.w4 259455836993822338 162342700776491774 125471093839961546 119278841869045914)) (.seq (.w4 18089347852602626 123783197394406730 188659322662486666 182608435235331386) (.w4 124344175974616462 166812169404486870 116182604169544914 120548597463455858)))) (.seq (.seq (.seq (.w4 124202330524553402 23576589574151014 263255229483385482 49470771251187174) (.w4 149675089848763502 65657055648747790 254807161958762310 124349957002303466)) (.seq (.w4 259455836993819862 162342700776491774 125471093839961546 85361055691378842) (.w4 123077676018732431 27803120758358994 55946697228094938 150101223696570966))) (.seq (.seq (.w4 105486400583568470 262975489614611230 66641238796080522 66359755225896718) (.w4 109145686792537830 45952050563583262 182610642873681202 65796788090508278)) (.seq (.w4 53130401222560506 150378979280883146 66219524520480942 125472919185983318) (.seq (.w4 118716639375330786 223704013754667162 154038544772960438 63550893880709586) (.w4 124349957002304586 57906390 0 0))))))))
def a13 : List (Nat × Nat) := [(1370,5050916747324352746733630319345699),(1340,10466139337191222022791660449325072),(749,1085477473707687971),(377,8892231459116627329059),(1122,7849797656602194384034539595079825),(867,2323989912296685603),(441,10426104399242949737996243847151651)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 72273762780901 96056137252834702 55526469013408138 187395726046858726) (.w4 45813658186354098 46796990892016790 209770847952111970 124488229230153910)) (.seq (.w4 83109303091663130 66220426463611458 65515304523728726 162342700776491774) (.w4 125471093839961546 259453363126079642 28080348174945702 175151594609640694))) (.seq (.seq (.w4 150381732191863690 254810950122016942 209812796806076394 156434750020192689) (.w4 214838707445240210 118437406236936546 105062534425677282 71426309069539774)) (.seq (.w4 99016741021748694 268320975855486802 149537410451444690 175151594586966394) (.w4 124346155979572106 125333307065177302 209772282406575746 85923885385715110)))) (.seq (.seq (.seq (.w4 28080949469055434 105484442000621570 123779735573399083 63545572378873274) (.w4 274793770882767946 259453363151375822 105486400562072998 36522076390329271)) (.seq (.w4 158266759686161035 123784507461273130 120544714743808650 175151594762211618) (.w4 122089773315851146 182610642874469814 215406502207753686 274793770856943054))) (.seq (.seq (.w4 65657854536126642 81138514336220998 66783144479229786 178533692485076838) (.w4 109885357553028398 226518445690133841 76633931198696922 52851825431088426)) (.seq (.w4 70130840672734686 118014463577887046 124060982921861402 274797365681654462) (.seq (.w4 154040795283390590 150101103463698590 66078271630806498 162342692186294138) (.w4 125471093839961546 123500781871108250 8377232895444762 120543022454603906)))))) (.seq (.seq (.seq (.seq (.w4 60447362434174222 14293181112714326 67628136398259158 150241845216216966) (.w4 150769783663037918 153901015621374214 38359252871319815 634523483440674)) (.seq (.w4 154037642968106206 55916255574298894 17808542921457894 492622028669438) (.w4 13447295678874718 8374303634296154 57773934254065210 149956341487043082))) (.seq (.seq (.w4 55910109476098218 119980849892623162 227788450454510974 14286991929052418) (.w4 256216181910605098 155593580632410906 123357527427581662 149960494793825022)) (.seq (.w4 66502279466127634 66078271630804830 162342692186294138 120687294791750610) (.seq (.w4 149541769843250466 123497895552814494 56087241447900954 72240936640382702) (.w4 124765958899960642 61855605792902578 125189751956506166 119698168029971258))))) (.seq (.seq (.seq (.w4 65656261106536730 125472919185983302 268319644531626450 63966801331949722) (.w4 62418787732360670 89019555975956423 65656261077960682 178533692485076806)) (.seq (.w4 187713188613524782 198622604180527313 152493735224869318 50460374806074895) (.w4 123077293826051558 149678105087776270 123359760881746618 7078045042806234))) (.seq (.seq (.w4 38351148149573150 27802553830015002 47788475640122694 149538282369647962) (.w4 150101219427815582 24562361816781266 44122059453171482 70020252795080102)) (.seq (.w4 39337809492219335 15973732881334782 18545834280161446 150101120614859541) (.seq (.w4 54819014815553515 24560231657570810 196154354194093851 215400029454145817) (.w4 61856018117366022 70017465438770630 153760282455249178 190351136084529322))))))) (.seq (.seq (.seq (.seq (.seq (.w4 123497895552814494 28077384516044570 178949621314028738 162342692186294138) (.w4 125471093839961546 124908272610381978 30616752817933362 72412055766472475)) (.seq (.w4 71146556395429214 87751823357970454 65938534866028394 125472919185983310) (.w4 268319644531625318 180781900548640922 211125597176086 915341299614226))) (.seq (.seq (.w4 164454287093861658 235389348522299962 150101219427422366 162342709366687866) (.w4 125471093839961546 123500781834014874 235422398297477406 17944242419991049)) (.seq (.w4 149956281322242218 76493033760985258 164879510456964922 123077109050578586) (.w4 65515304499482082 101262656600869310 178530458285311842 118717880483384814)))) (.seq (.seq (.seq (.w4 209245246965226954 30474676417665569 123362758769186618 36241022206152134) (.w4 44123339457496058 149963213513102302 65515304494370986 118717519843627526)) (.seq (.w4 24560304617491950 109849421504384438 150631717654303006 634540624909330) (.w4 17944585980936198 118008871493107738 124204598129006394 35818796774659866))) (.seq (.seq (.w4 178949853231123798 150101219427421606 162342692186294138 125471093839961546) (.w4 123497895552815258 154181270831564570 121387386220547426 191195573946095694)) (.seq (.w4 124204598016548482 149819624085324818 76352331669639446 66501553538402138) (.seq (.w4 178533692485076830 120686959784299822 124906473027210554 42854704829238322) (.w4 191163117865469174 274792898994051678 48485522994695642 124061803292332526)))))) (.seq (.seq (.seq (.seq (.w4 125049950795403546 81137492125092154 65938534865504090 66359755225892686) (.w4 160514934598865414 268319644531625318 124906133789806746 62418787671673906)) (.seq (.w4 191194117826976351 153334796080351922 124201836377605838 123356544090834982) (.w4 215399569998676198 208086799878131014 149819645666463902 73539153883893934))) (.seq (.seq (.w4 101262639420475514 268320975856011106 149537410451444690 63966801328672102) (.w4 4575233341722078 44685460400046878 117589850304090398 70019449635014566)) (.seq (.w4 210511867069668094 202879259329893673 66220190285766274 65515304526350166) (.seq (.w4 162342717956885310 125471093839961546 117589850303959194 14573195607578247) (.w4 124769974737241106 120828040794018270 149960494794217310 190352351550574866))))) (.seq (.seq (.seq (.w4 123501709684444462 124906473027210654 117588076380490802 210515517828695974) (.w4 63966122639956573 245347875508784606 123219452890516326 70158692391388122)) (.seq (.w4 78604036986706526 61862413387762458 70721706782691654 162342709366687822) (.w4 125471093839961546 24560304592457882 109849421504384438 154323361176421946))) (.seq (.seq (.w4 123639986016161122 123082353187948870 190072481823037278 29068863917496230) (.w4 77060275423085574 123079681767971102 243126147944224606 76353903650607390)) (.seq (.w4 66501553538402138 178533692485076830 123501709551406382 39589839255830766) (.seq (.w4 124764953964905578 125333306935673202 269303071660246582 118717880514184210) (.w4 120263927002897866 65242906 0 0))))))))
def a14 : List (Nat × Nat) := [(162,91278585209719332761051171),(780,132504573509667),(1952,3769098191199150739030021350366811943575248910),(1089,1486255502098260003),(498,27916384220863446415959192818455699464),(1333,41376785406197658144050112826588815384),(1588,10256777044239291965446),(1411,2596358898721424546142814178820113),(131,27916384220863446268349207583066890257),(1530,11437260579666835824662),(1478,27916384359528146464904373236996030500),(1166,228693678297548493357073284775462689710094),(1486,22746983382210687405492433474396658850677293080600),(1513,5196637179070703462541947802078596319524536350),(1727,85407057118378505843944772150195920931),(497,4289050590935860143383031436984841523593385020874214278662379752897579420813782949783828420616207)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 62418787656206277 120683656877379046 44688746228680026 42856178113909018) (.w4 70055437167166678 36246476716185881 779275709157534 17947562393406938)) (.seq (.w4 58195438914571754 55945868246060458 70017035812408774 42719245926468938) (.w4 48203850451196018 43566278000711450 124488229230153910 44685864155421438))) (.seq (.seq (.w4 8374020169729218 149819632781299994 98871901787853074 105062534425676886) (.w4 65938534866028394 66359755225892686 160514934598865414 268319644531625318)) (.seq (.w4 52850670052380826 124906473093006010 16261005180898354 115760340237354318) (.w4 177544166369987042 197954452282087538 149677997717128406 111115264387518738)))) (.seq (.seq (.seq (.w4 65938534864979786 66359755225892686 120686225394307590 149541769843250466) (.w4 109849421504382430 197986282168059262 150382582619508161 125334007053320931)) (.seq (.w4 33149912840736174 38352148950745438 264518727262077946 152915943309248974) (.w4 197951076410659102 17807005323169254 150101219427684518 76352623680622050))) (.seq (.seq (.w4 87751840538364162 65938534866028394 66359755225892686 120686225394307590) (.w4 149541769843250466 63968957314174298 26529568560582110 243124013318472786)) (.seq (.w4 199919909870209726 181626704595195498 85781674755953230 29914788781166018) (.seq (.w4 96763257500795746 87751840538364026 65938534866028394 125472919185983310) (.w4 268319644531625318 204319413373702298 124204190021389801 125051595806021258)))))) (.seq (.seq (.seq (.seq (.w4 66078271636047914 101262622240083030 268320975856011106 149537410451444690) (.w4 123074961598485819 73119750384584578 152771336209238882 154181597273067770)) (.seq (.w4 74805791282369462 111115264332597082 65938534864979786 66359755225892686) (.w4 120686225394307590 149541769843250466 217058227317574994 66219271249921922))) (.seq (.seq (.w4 178533692485076822 217127323679788334 124204606798240241 115760408871502810) (.w4 124770408607455830 123074961499164070 70724404060686758 65657429255980890)) (.seq (.w4 66359755225892678 120686225394307590 149541769843250466 12318290586701098) (.w4 80574439109724583 34132631349955250 86909180958933922 50458149935846714)))) (.seq (.seq (.seq (.w4 118571709860744578 167976847420621306 204284250395181882 92397977323507878) (.w4 66782564658644826 178533692485076838 24563255237610798 109849421504384438)) (.seq (.w4 39900265531900418 204319413485109250 123640342456896057 194148363797859786) (.w4 66219808033672642 66641238778382166 118717519843627526 92151532099538414))) (.seq (.seq (.w4 92115428531177473 187676535361312822 16399673457053146 65656260978213306) (.w4 178533692485076806 124909084434959662 209210065849912370 124483401553219870)) (.seq (.w4 17381107870794818 24562361773135338 124908272610379546 118577060388375602) (.seq (.w4 196685723186959850 122939657170392858 204284048561473450 67347468900306354) (.w4 268320975855224650 149537410451444690 63968957314172382 38914119643499998))))))) (.seq (.seq (.seq (.seq (.seq (.w4 204323068275918350 186125403530005945 70867366321392486 123923144623854518) (.w4 29063448855514598 124767436325192530 123219427167769370 14285299611274662)) (.seq (.w4 150241840951656870 66219271162761386 65657429286520662 65796788090505030) (.w4 162342717956885310 125471093839961546 124905270499545242 3025892621880370))) (.seq (.seq (.w4 238866795545166338 34695551238605670 203017183586223070 150664603149077314) (.w4 125049946544870326 98870102118434894 99010822426397782 66501553538139986)) (.seq (.w4 125472919185983326 268319644531625318 125187505610231962 164596205728860995) (.w4 101405141152534934 30470579025022378 167978518257664870 105628318999184450)))) (.seq (.seq (.seq (.w4 268320975855224650 149537410451444690 63968957314174298 36663303377325534) (.w4 5981873838653527 78605638941474930 197951875290566106 30611333693246890)) (.seq (.w4 3029474545308326 49470891646977042 70572791366766 120260933331000062) (.w4 105628319111385358 268320975855224650 149537410451444690 243162547844220382))) (.seq (.seq (.w4 54542152874922169 124172026091341182 122376690172631790 62281881360466974) (.w4 166709750550169310 119559406280705590 83109303095464218 66078271633427010)) (.seq (.w4 65515304535133242 160514934598865414 268319644531625318 52850670052380826) (.seq (.w4 125189610209349086 215365430411333918 124060995815801062 78464905884141278) (.w4 4014770150508718 158403812072426762 162342692186295226 125471093839961546)))))) (.seq (.seq (.seq (.seq (.w4 62418787656207822 63828069673664514 259598558685496542 109849421494033150) (.w4 154182482039214350 62277483258087135 153478910560115502 61861069058937022)) (.seq (.w4 153901015652699602 118717880483385810 42855830186302922 208924803669100090) (.w4 47781715238391082 52854346675199502 153760394087304670 98029077724631194))) (.seq (.seq (.w4 120548597463455858 125049826218018526 65938534907448058 66359755225892686) (.w4 109850443824303462 162342692186295226 125471093839961546 61896730176065690)) (.seq (.w4 257764152557377469 270575756402953482 122937913513939142 196685723187088826) (.w4 179797679916653094 227368282431494978 125049826244889954 113085108141361434)))) (.seq (.seq (.seq (.w4 66220426493758330 65515304523728726 162342700776491774 125471093839961546) (.w4 52850670053822618 50456337383884110 124170260924927454 67766683561826866)) (.seq (.w4 196684413219835270 55241390654691878 124490638539949530 153900062084108486) (.w4 268320975910670606 149537410451444690 124343183836384694 63825788895960590))) (.seq (.seq (.w4 109849421671242962 239753512041613023 122937913435686338 195843402857385402) (.w4 153898052033251074 268320975910670606 149537410451444690 43841185813302686)) (.seq (.w4 124485660788590358 40467355949370083 149536572822848910 63825788895957262) (.seq (.w4 272646691937127902 151222433623903498 184441621763788038 260016282913276582) (.w4 14429344325110106 120546269517644202 150241845250427618 91326746))))))))
def a15 : List (Nat × Nat) := [(184,762631517132125304474986373140),(1542,4442357794949129076684242088501283),(1125,2197888575190139048),(1727,495228912417438259340670148643),(1484,3163250406130840158681877646371679071391068790128829005828),(1073,20463253259879560618703660530935458731088920469536),(439,4056915250524908815292412981436447),(696,4572819897318487166859630811751551631784298920538834337460840006721713537246783343222229467160607)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 101122168224287457 98870140773009242 268320975855224650 149537410451444690) (.w4 124343183837171046 259592245079907854 98062197349882622 179798860934747061)) (.seq (.w4 111115264383326526 65938534864979786 66359755225892686 215398728101434491) (.w4 14708212149458738 90285802576481734 153619660930878794 125189348230366998))) (.seq (.seq (.w4 93804433035921879 235950172472150338 639320973182390 98591311688834590) (.w4 268320975855748954 149537410451444690 270712353504300446 259592245079901518)) (.seq (.w4 202279639976578526 14710827891623902 125332520991785370 167131963015236830) (.w4 111115608011904782 123499171170814782 124487018025518814 105628319112959098)))) (.seq (.seq (.seq (.w4 120688205268977482 149537410507149830 118716639375330786 47781715270240726) (.w4 243131933316816398 88632785630070238 209635689528755649 84236474257837514)) (.seq (.w4 117445556661849510 218923165393292678 42856470070887962 70375187088538) (.w4 174586364031993226 181629844310397990 88599022888621406 125191624562643234))) (.seq (.seq (.w4 149819624195427042 83109303095333142 66078271666194690 119140092948451794) (.w4 65657261838241206 178533692485076806 122657284621274414 47788638782031326)) (.seq (.w4 243131933260448990 237884532313361886 42717545119422526 42856242592814550) (.seq (.w4 49891441769907354 181629827045983614 149819757308745054 113085108214763798) (.w4 162342709366688002 125471093839961546 43843410706632858 125330532381298142)))))) (.seq (.seq (.seq (.seq (.w4 272961889838340159 24699457138655742 90289234255351206 156573829645274442) (.w4 115903985495774638 104502165826113002 111114263605348474 123499171170814782)) (.seq (.w4 47788638715448734 95634935362684694 124487013678255538 243127805854028922) (.w4 65657261793022358 162344375929603910 125049821923316690 115936128977018314))) (.seq (.seq (.w4 110552683768124685 77201704400227399 93808921276779782 121809866097232194) (.w4 154045459725882838 66078271656757530 118717519843627526 43847989131546094)) (.seq (.w4 24703223899036882 123042612966395358 93805154513782790 110552065398609166) (.w4 164457890618479582 207663264523817314 66078271636048794 111115607936272250)))) (.seq (.seq (.seq (.w4 123499171170814782 47788638715448734 123360220568684310 124487018025519842) (.w4 243127805854028922 65657261793022358 162344375929603910 125049821923316690)) (.seq (.w4 122515606557629898 234405546508782814 42715397635771834 42856242592814550) (.w4 49891441769907354 265366072816895358 90709007243613226 154041001550089438))) (.seq (.seq (.w4 153619665226109086 108722185880538594 120687294736435034 105628319111386402) (.w4 268320975855224650 149537410451444690 47788638715448734 124912443041973470)) (.seq (.w4 98027425267387442 4401584716844494 218924350804266250 41447329946994202) (.seq (.w4 49470749722869774 218639367046632290 149677941814267250 178530192078868642) (.w4 120687294814162414 90743847955399902 40041342460563641 54678200000905234))))))) (.seq (.seq (.seq (.seq (.seq (.w4 164457890618481190 153618767582007650 66078271636049378 162342717956885310) (.w4 125471093839961546 123359760881750170 41306605557552723 44684713254388214)) (.seq (.w4 54537449627516938 236513100858071590 201048095723818282 115898861490869678) (.w4 63827442528750238 124349832376026334 122654334088322258 150101107758010650))) (.seq (.seq (.w4 66078271636048794 118717519843627526 109849421584076270 123500781834015186) (.w4 24699581694122751 23862939343421583 172052019764989358 9499933049815166)) (.seq (.w4 272680376442096906 18373069119358246 4575332070260778 70388071989258) (.w4 54537462563538454 149819632781299994 66219271122653354 65515304523728726)))) (.seq (.seq (.seq (.w4 118717519843627526 120687294814162414 124905858910850486 5035958788492338) (.w4 94227251239786585 121812928410492126 196686973020999078 74804477061700134)) (.seq (.w4 66078271661214862 124906503155942810 98871764437765170 268320975855224650) (.w4 149537410451444690 161501183731733951 195837879350919170 149960494878100942))) (.seq (.seq (.w4 123498685889974442 109849421505299678 173459394805011903 17670313761899174) (.w4 149678070680066626 76354668154917030 268320975855748954 149537410451444690)) (.seq (.w4 123500829068561886 254808145502997858 71287323028724478 123360061440722950) (.seq (.w4 24699886787035642 67347468900306190 162342692186294294 125471093839961546) (.w4 124908289796149402 178986656875220018 254242811755171277 48906567280431898)))))) (.seq (.seq (.seq (.seq (.w4 18373069124083226 3167884172263466 633333730313462 54959662092582918) (.w4 154038845355656738 50459288125378726 64951688871480758 161360123969211870)) (.seq (.w4 122936745386220603 174731456681414062 351867389547262 18366815725227450) (.w4 17804857933891002 154037930505213650 74804477019099302 65657055593826138))) (.seq (.seq (.w4 178533692485076806 50458953094991150 124906503083593142 54225391374634034) (.w4 260014075367195302 14431874060848618 118578551746795266 104499867955302558)) (.seq (.w4 66078271671306362 162342692186295034 190351136051893202 123501709684444462) (.w4 109849421485641086 243131787261316450 205834969969365863 253540666258822914)))) (.seq (.seq (.seq (.w4 123645638192864370 81983403067639290 112663548519057370 65515304494369966) (.w4 124906554644564906 149681257500579106 66220074317450034 178533692485076822)) (.seq (.w4 109850173180939566 95776785119382886 84269141917113418 17803831324119833) (.w4 42256971110617254 166846863029372598 123645818586989882 1619054510670502))) (.seq (.seq (.w4 122939528439595030 66219271122653466 65515304523728726 43843436441961882) (.w4 120545011114641206 254248545629441418 66501553593325326 178533692485076830)) (.seq (.w4 161360093918989614 119141703686100414 204144509509735271 205831452353305490) (.seq (.w4 51584114265754814 174731224756192690 254248545629440674 245522524996440554) (.w4 114211660918885730 195874416694593370 0 0))))))))
def a16 : List (Nat × Nat) := [(1310,289610527789846481303452136555735144625873712157663238),(785,46042877110714094039038798553789890674926615535736),(1727,60452748097831818767171619),(1271,402930215647175238626322946522906521436177),(125,49186790816161678381610951099141087248),(1391,4506072331398049379453087309918097809359583928739407653417972943144330209649752460304247043727395)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 120684395633120701 254808991612081442 101264439143504638 268320975856011106) (.w4 149537410451444690 124906503083593086 918548731890738 15694585912688810)) (.seq (.w4 236372372046943846 65796788075960994 158120584716028186 154182696797409934) (.w4 66359755225894354 118717519843627526 117589987738586606 83425498560922302))) (.seq (.seq (.w4 83390735010828977 124909105932599998 168357975401237554 216246924008948674) (.w4 159670505230503334 149958716758759274 66220473713496238 65515304505116502)) (.seq (.w4 124905858912687394 105065244680719410 156575470231684970 66359755225895198) (.w4 124205396993184262 120690584775498342 124486124755164234 150625051919060270)))) (.seq (.seq (.seq (.w4 353065685422946 17803848492318726 24703223832839014 149960357395632626) (.w4 123498685917368590 124906503083593086 168363820918443058 82546310160253890)) (.seq (.w4 159670264806054634 95778116468676458 124207432884620750 156576741701390910) (.w4 124487013730685582 149957131785409982 83109303092056238 105062551606070446))) (.seq (.seq (.w4 66501553538926442 125472919185983326 268319644531625318 243131787283075226) (.w4 109849421559825818 123356728561145279 205832053592231318 162342709366688942)) (.seq (.w4 125471093839961546 103696120690839706 14288516740222381 97180406124055986) (.seq (.w4 233839127307554134 51303446744468666 54258023500418438 43559513447536410) (.w4 150666308247165246 54818447916864962 775419880866930 18788456843116554)))))) (.seq (.seq (.seq (.seq (.w4 17803844197220874 120260933332042598 154043157568101586 150101219427422366) (.w4 66078271670259170 162342692186295034 120687294791750610 149541769843250466)) (.seq (.w4 123498686004010058 58025007197523422 17809273036407914 50455139107799910) (.w4 56085648105833319 49470745427902474 18755030329397530 16116132652974102))) (.seq (.seq (.w4 123363626350484006 174588472965006674 101543856678307174 124349832392018594) (.w4 152634459746933970 121111281073724790 50460366168068442 149960361683783058)) (.seq (.w4 66219318430732558 65515304526350166 124908350044967430 190351136084528178) (.w4 123501709684444462 113475577733651530 115201242973802870 66078271671306914)))) (.seq (.seq (.seq (.w4 66783144561415902 104185696541149030 164314722254262646 225391571019927927) (.w4 33150458325958658 124205633291226602 150382707263347462 104501401322197154)) (.seq (.w4 101262639420476590 178530458285311842 118717880483384814 124487013726232010) (.w4 109849421485641086 218675530565882102 123188478576631057 51440615113431522))) (.seq (.seq (.w4 124206019890846374 635111883218194 50032638819368966 123360233257895298) (.w4 204142907389186914 216950315228794234 92398857795475526 66078271671307162)) (.seq (.w4 154179943632276286 66783144561415902 124342320584918886 195840035535786330) (.seq (.w4 120688205434395722 268319837767142894 121530590139192274 152210945994589406) (.w4 634522565841138 47921576748188738 97183021837910842 24565364061571778))))))) (.seq (.seq (.seq (.seq (.seq (.w4 125189794936196558 190354872793896382 125049821923315046 124908143886540234) (.w4 31004105230715954 153197426880742274 45676571554287050 497681512596870)) (.seq (.w4 121106058281287690 265361751954621562 43841722838618298 153619553557483802) (.w4 124346469474438622 195840035535786330 120688205434395722 268319837767142894))) (.seq (.seq (.w4 31004105226261458 39899397923865482 149538282359561590 10524815351287986) (.w4 28078840655577873 150101223722783002 125329999941108499 113090485401619898)) (.seq (.w4 65657055593826138 178533692485076806 154323219501223214 14848249710812363) (.w4 17944822428277750 1196820579026002 152915943310819330 124063860551123242)))) (.seq (.seq (.seq (.w4 120122403486764490 114071198317091590 218639495835487430 205974083885007546) (.w4 149959592884769058 66220473753604266 66641238796076886 162342717956885310)) (.seq (.w4 109849421561664466 118717880483385810 254808991640395210 218676849095678718) (.w4 270322542475019341 39482116081778729 38775319098229202 38323262107491126))) (.seq (.seq (.w4 27655412530611282 88315516395130282 160518585186848194 101266041084382626) (.w4 24562082656487266 105628319168138702 125330502316527070 220187311783873714)) (.seq (.w4 120547145736460606 120684404223314686 162342692186295034 268321830609556434) (.seq (.w4 125189618813440154 177403354880384074 17945131425271218 18792176400141738) (.w4 779302570756602 171074695760776634 37789065775222218 150101107762070402)))))) (.seq (.seq (.seq (.seq (.w4 119136300441602362 101266041084382626 24562082656487266 105628319168138702) (.w4 51302325757480374 227368132020866538 99012501864911006 98871768565352274)) (.seq (.w4 178530458284525386 149541769909964270 125193772040916450 218643167947853278) (.w4 39589899585656254 37828420563828758 56090793453749005 74154765648670))) (.seq (.seq (.w4 16399673506073058 245095489184661934 115056549623041498 220189218748960162) (.w4 120548597467780086 254811199230908486 154040949986237182 153760295340413086)) (.seq (.w4 105626502341660842 99010822426397782 66501553538139986 125472919185983326) (.w4 120687294777200094 149541769843250466 120260679903517439 54959670719059391)))) (.seq (.seq (.seq (.w4 36241468817736782 115764360327267806 154043157568097478 109849421485378906) (.w4 99014310072096342 66501553538139986 105066344114358110 111115264333121386)) (.seq (.w4 268320975855224650 120546222295946194 125049826213828926 177403367588334894) (.w4 27800999044517322 242138850888975242 125328346174391730 115056429578392614))) (.seq (.seq (.w4 83110067596366002 124906537464171538 207664303834991666 124065905042330614) (.w4 177543101191358942 105065102966725938 120686074966247274 99010848196987710)) (.seq (.w4 98871476507576146 178530458284525386 125049821923314990 233666805833342410) (.seq (.w4 123360198966839426 26255090016256214 25685422737923538 124764279655038998) (.w4 24140231022025442 123076615157514946 89722908458552770 55138612070255070))))))))
def a17 : List (Nat × Nat) := [(217,415984427375278117262205435940),(409,7160299695278643418916073759219747),(1110,23295459122616544697212282076935658964118993420414),(1117,79430824982449314144377850051845275794),(1860,792319408243763260170101325855),(74,30907025568922016552331942677335793695),(196,10425609184536849400111116310732835),(1920,23020791833746123264946372007519836331975700316208),(268,261358127755648177656875980267121906417696),(1727,7379485851782889406499),(1391,21269960367437717004281759523920019481),(391,18940785182440220279283223788479299766720972938797529125231978268132908696628697129689320115853571857127013908515)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 98872674881832477 99010822426397782 66501553538139986 119137636231087966) (.w4 120545329052323122 149678002012101938 162342726547082154 149537410507152842)) (.seq (.w4 123182169352899886 253540812321922218 124204598087453726 81983403217847298) (.w4 66078271636048186 227363446167243690 99012501864911006 65657055593563986))) (.seq (.seq (.w4 178533692485076806 120124009830878510 158261421139860651 80579722004601894) (.w4 223563911909805514 263679460712451526 194577774604782934 8655658352968806)) (.seq (.w4 777807955034158 171070057103819438 118009773423007166 83107988808732954) (.w4 65656492953110362 66641238796076870 125472919284683270 160514457807556762)))) (.seq (.seq (.seq (.w4 120267603466325306 149677941783206206 122904989278342630 119275779517384562) (.w4 203580541458908210 154040829662267590 87751823357970670 118858617961647582)) (.seq (.w4 227369437696432894 66783144557088102 178533692485076838 125048881347890670) (.w4 244636989781904810 232400245633123330 37755183891416978 77057526551609810))) (.seq (.seq (.w4 1622267357629874 121529898721283498 66220074271052058 178533692485076822) (.w4 120686959784299822 43561931397470974 54365832500284894 5845736246809074)) (.seq (.w4 1337223086412898 43566307893772302 195097522570595598 124208996126888326) (.seq (.w4 254808888454876054 28084033256626154 150101120642908398 104922157897813274) (.w4 179798478659716954 65796788090506594 124765782795422458 66359755225894322)))))) (.seq (.seq (.seq (.seq (.w4 125471093839958534 124063912313557146 248198289713437987 35403254475327514) (.w4 71556338746374 5841080475393314 65515304571047366 120262513881713398)) (.seq (.w4 43561841184801474 101123568420064734 268320975855748954 149537410451444690) (.w4 123358768737881442 79030311380028890 87752184185424346 178530458285573994))) (.seq (.seq (.w4 268319644531625454 125193415558762650 77374198944564766 150241845269302713) (.w4 81281957691298651 177259667601950986 88036257653394882 79031115754047718)) (.seq (.w4 65796788138348710 66219099325007950 119137301182220118 227369437696691506) (.w4 66641238796079262 67349886941859298 268320975855224650 149537410451444690)))) (.seq (.seq (.seq (.w4 78745387686005054 65796788212402406 229335364459497710 162342692186294138) (.w4 125471093839961546 35403429593714842 257904211392794058 158264071069438366)) (.seq (.w4 124067111967855130 223707557135325554 31878404789436986 38915107383738374) (.w4 123081932230820926 154040769473218710 67344904726841626 99010822426397206))) (.seq (.seq (.w4 109849421506086738 120545329052324306 120689335029272758 66641238796079262) (.w4 125472919284683270 55102542880116890 260582285551308210 28217872887514362)) (.seq (.w4 254809013091505214 120122412075911870 83951992787900062 154040945628351910) (.seq (.w4 76354668155441310 268320975855748954 149537410451444690 150526163464425938) (.w4 195840022586265062 28360367046167063 122654334031696714 123645015428076607))))))) (.seq (.seq (.seq (.seq (.seq (.w4 38774357032894870 118717519843627526 109849421584076270 26251322440912218) (.w4 247207612435205394 117867893572831090 38913917703881494 150101120643176946)) (.seq (.w4 65657055607195670 178533692485076806 118857372435680558 72589145666554194) (.w4 8092407754069993 78609573205050450 120263536137932074 57773934117749762))) (.seq (.seq (.w4 36101380036428538 256357158701469126 123216974822442490 24136915204246970) (.w4 28219049714713366 212418401862738 32017793633943554 260576445415228298)) (.seq (.w4 185850680262198622 36101564569947594 150241858135330246 66219271122653354) (.w4 150522413995067222 207661516406588630 65938534916232182 65657055644682062)))) (.seq (.seq (.seq (.w4 66501553593321286 178533692485076830 125190559411670318 90852025296553502) (.w4 247176191671208274 72835406235240922 65515304523729134 118717519843627526)) (.seq (.w4 88773798019272174 31878405007284437 14569037021155610 24141797563796778) (.w4 185882390083603898 82827596160894141 96059007381869662 223706028087903582))) (.seq (.seq (.w4 42855928929518138 38915107383738374 66219524592835574 178533692485076822) (.w4 160515668988857646 150522413956533606 79027452049818838 69320189160692478)) (.seq (.w4 246085097115292050 79026661770201330 38210243157460915 123643555046949438) (.seq (.w4 35684729452038066 72551650680308754 81983403123611070 80433491143887162) (.w4 66783144478705482 178533692485076838 109849421584076270 227365091189529342)))))) (.seq (.seq (.seq (.seq (.w4 90850616541646182 52854046022997439 185852217899552138 20055309037669834) (.w4 70375187094930 38211415683302494 235806419804815782 90849663130733990)) (.seq (.w4 83110187766844902 162342709366687662 125471093839961546 120267603468030106) (.w4 109849421485379766 65097228136646175 111115264387517858 66783144478705482))) (.seq (.seq (.w4 178533692485076838 124909084434959662 117445568310905906 8093163680636482) (.w4 44685000844581078 4715579922646210 171072792975572994 16256792699012430)) (.seq (.w4 115760073949387850 123923114477817322 88878462022258118 154041001481671606) (.seq (.w4 153619660931141810 119139182406471850 43562846225505022 262975489664683486) (.w4 55100760420322218 99014310072092474 65657055593563986 66501553593321286))))) (.seq (.seq (.seq (.w4 125472919185983326 120546226586458430 149541769843250466 123642704736324691) (.w4 33003943924665774 77622941882846666 66219318430336914 178533692485076822)) (.seq (.w4 77656472719658286 123219444256805257 268320975824946086 149537410451444690) (.w4 150383570553309663 89758685536915626 88911906931150273 122372433741684197))) (.seq (.seq (.w4 251712771157328430 124203764865894642 89722560518228446 77620489400943970) (.w4 181484558318635894 154040924118125810 107456643729918266 124906537464171538)) (.seq (.w4 150522413956533298 65092769955781442 65938534971414286 65515304523728718) (.seq (.w4 66359755225894370 227365241567646214 190351131779468646 122235072289246510) (.w4 77659328834243666 123923131698581897 72586409771077038 0))))))))
def a18 : List (Nat × Nat) := [(1738,21269960367437717004281759523920076831),(547,120900256595220434838036625),(1238,742824476208235674512048652323),(1295,247746667067327651844221318662649861783590),(630,33899370827575338443364246357805391896),(558,155350141038796984579219491),(1320,742824476208235674512384294947),(492,2954973206089805394213334498437189201572035698155135975569),(391,33234249633240065048036988838956433443),(462,4990052183726217913822574344151075),(788,4056915236014773488704944389685283),(637,33234391607644104879485977078394241059),(551,349843507444400084973916481231734945808419),(515,4315500483945275232739085617461216441058746396)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 114634508966234125 118717519843627526 182714659525955054 91976778511749530) (.w4 119840430267898706 45536850728290998 54963995714981290 121954176933891334)) (.seq (.w4 263115458404619994 191051877077290358 69320894679157894 149960494774160482) (.w4 81981629315879086 113085391616935898 80434960061107066 66641238778383274))) (.seq (.seq (.w4 207660150719320246 65796788090508278 125047257772133114 227363437577046846) (.w4 243126573259100318 66220074299100634 178533692485076822 120686959784299822)) (.seq (.w4 120545011114640598 192322735368146330 157979890344990258 32725226401631682) (.w4 69317003354375078 77624500933823726 117025504418924882 243127363417343834)))) (.seq (.seq (.seq (.w4 65092769955777882 65938534971414286 65515304523728718 66359755225894370) (.w4 227365241567646214 190351131779468646 122235072289246510 73682402786905170)) (.seq (.w4 253544476057604498 31599356519451182 775265254968662 112523429443867390) (.w4 81984287922785466 66220439363455290 66641238796076886 65092769955777882))) (.seq (.seq (.w4 65938534971414286 65515304523728718 66359755225894370 227365241567646214) (.w4 190351131779468646 24844730347359534 109849421517098406 107139212481857854)) (.seq (.w4 124204615362482586 125328298926867410 66220267555064366 243127363472131926) (.seq (.w4 179798478658799134 98870093528238846 101264439011116874 178530458285311842) (.w4 149678002012098030 268319644531625314 114634490765611162 34692377259351018)))))) (.seq (.seq (.seq (.seq (.w4 91694246840303674 55103311708360986 99014310072092474 65657055593563986) (.w4 66501553593321286 125472919185983326 120546226586458430 149541769843250466)) (.seq (.w4 124906889704309442 2045835816176690 58619054859191738 117450770645058434) (.w4 186971224421237950 44686057579152534 160513641790899394 108725248255003962))) (.seq (.seq (.w4 123640424054851418 24847942782225382 99014310072092474 65657055593563986) (.w4 66501553593321286 125472919185983326 120546226586458430 149541769843250466)) (.seq (.w4 150240621157614806 158229828447703206 80577806443418014 54398756648589246) (.w4 83251930226296334 122515134071639482 254808781156582878 77620476505033262)))) (.seq (.seq (.seq (.w4 83107988832194726 112662470513855630 66783144479229786 120267603466585958) (.w4 245519900774171862 207660150541978962 65796788090508278 125047257772133114)) (.seq (.w4 162342717956885310 120689334901216210 118717880483254430 110975239886544330) (.w4 156716036010576031 121814822578623578 264658506973779986 52852632741545486))) (.seq (.seq (.w4 112663810511015326 43565672263518042 179798478658804546 98870093528238846) (.w4 101264439011116874 178530458285311842 149678002012098030 268319644531625314)) (.seq (.w4 124905279088824474 182751409448520754 125331563103195546 96478007354135918) (.seq (.w4 66219524525723106 66641238796076886 118717519843627526 34448040887389678) (.w4 166143252919556185 79028929559859610 123921761768643662 33003939715943854))))))) (.seq (.seq (.seq (.seq (.seq (.w4 254806272902497198 113085073821471938 80433529798461274 245522357459290538) (.w4 65938534916232182 65515304523728718 149678002012101938 162342726547082154)) (.seq (.w4 149537410507152842 83249885938257198 192322735477725950 262829319169709618) (.w4 33144685794233774 66219271122652618 65515304523728726 118717519843627526))) (.seq (.seq (.w4 262866105474551278 89722560540117297 177403368644871522 80573262440240166) (.w4 83251930340728110 66078271666194746 243127647000923186 120547145736460606)) (.seq (.w4 120684404223314686 162342692186295034 125471093839961546 196825132514250906) (.w4 122937775948761426 213994621818837246 254809030249743838 124204593935228542)))) (.seq (.seq (.seq (.w4 34692793786633706 251712771074753978 55102113345115330 245522035449988922) (.w4 154040859856143574 125049843420958878 66220267572889562 65515304523728726)) (.seq (.w4 101262630830279422 178530458285311842 120685748602998254 149541769843250466) (.w4 69883160604547838 71004706606488662 156014616229251482 111823289783358194))) (.seq (.seq (.w4 262973097412986914 66220439347074434 65656492954290006 66641238796076870) (.w4 193763474710532614 637126232704361 101825258712796062 101968027752007178)) (.seq (.w4 268320975855748954 149537410451444690 118575029861027294 86485830325539127) (.seq (.w4 71009061668850822 113084854885615674 80433529798461274 102813689549358922) (.w4 125049821923317122 73257485660134858 241051957953105326 86485830360307025)))))) (.seq (.seq (.seq (.seq (.w4 101826766202537950 156012241148384290 74805726755887810 66220100083977358) (.w4 65656492954290006 193728290345912134 268319837767142894 254806835538105298)) (.seq (.w4 73257558610611678 102003319458041262 124769317533192501 101966374266935774) (.w4 111820966299635950 167130597225465890 74806663161126194 66078271673928846))) (.seq (.seq (.w4 162342726547082154 193728290338443730 125471269884071342 178533692450345114) (.w4 124912297002863918 96059680637946930 36663595449387510 238483116549278774)) (.seq (.w4 101967559560202494 66220439363460170 178533692485076822 243128574653435182) (.w4 125329870969703770 19600808146963886 637104748037122 15136781412796806)))) (.seq (.seq (.seq (.w4 216950602883208474 96481834199223770 193728264531676286 125330515214798254) (.w4 34692832439763926 114211291562839378 66783144479229786 66359755225892710)) (.seq (.w4 190351282130194950 243128574786473262 124487018025520474 109849421467289402) (.w4 272961889857735807 124767487850382398 265223295248174514 101970222425773790))) (.seq (.seq (.w4 66078271671307746 101262656600869802 178530458285311842 268319644531625454) (.w4 154322326257602714 122515640838589906 244362966478294306 156014616229251042)) (.seq (.w4 121392210654336770 265223200758896558 104499867968804574 71144816912436398) (.seq (.w4 66783144478705482 66359755225892710 118293597875409182 150627701834845034) (.w4 26143210404516086 0 0 0))))))))
def a19 : List (Nat × Nat) := [(462,495228909133692630390240903203),(1376,12857055420663905075767296024032423119335288288907289928106012),(724,1557165144462068458848407955003081474447957231833226436636),(799,33234249633240064863538020705177542691),(1746,189335346949128546275221150771619563126291019560517667),(792,35352914542360660982215501227669720538029824909458),(185,5776312264205136324154359067502719824426205188)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 149960357270192869 213253277163655346 238203299460353130 36665734341401210) (.w4 212298122069054 123922762495754982 125048395964554058 66078271650990158)) (.seq (.w4 120686225394307590 149541769843250466 124487018025520474 77026092850677562) (.w4 123360164606839578 14285321086504410 66078271630803394 118717519843627526))) (.seq (.seq (.w4 123040216411606510 124766835251544318 83953517637737582 152492820468138326) (.w4 1763885228167410 9789465410997510 20056314010076558 633647304212838)) (.seq (.w4 39476867631349774 38211415683302494 149679019822350770 153619553556959398) (.w4 162342709366687706 125471093839961546 120267603466326170 124905257562869202)))) (.seq (.seq (.seq (.w4 59567441625156658 61014299106808050 20477323883775102 125328303208989250) (.w4 153619553557090458 61048658805198302 39342070112126029 70383831292934)) (.seq (.w4 150382707167920702 120264768820547746 254813316648043063 114212287912150006) (.w4 66783144479229786 66359755225892710 118717519843627526 236053746705829358))) (.seq (.seq (.w4 218917238538305650 41869512347550010 260583669558906118 31456033432470074) (.w4 70375216323770 58759084688082006 149959403991535050 150241965505581234)) (.seq (.w4 149541769843250466 24138465791249754 122515417541971422 99999601262369611) (.seq (.w4 4441616973237610 219483693059868562 12596617287242434 123364395039393014) (.w4 70375187225974 39055857766564126 58759067632862290 123215969569541454)))))) (.seq (.seq (.seq (.seq (.w4 112521483922512714 150382582734721306 70725275995279522 178530458285049690) (.w4 118717880520478190 243127646962916810 24138465791249754 112558158650478010)) (.seq (.w4 214276307195597453 125334509610538570 65374536938098138 66220473753603490) (.w4 66641238796076886 162342717956885310 125471093839961546 154181270831567002))) (.seq (.seq (.w4 111258083805073698 114636811235822762 111398821339959582 32729150916496474) (.w4 124206402010549698 207243208025643030 124907710004925070 83249894524128306)) (.seq (.w4 154324941892684926 47929444874650722 123360216046044974 66641238796082546) (.w4 66359755225896226 162342709366688942 124485703761202670 178533692450342714)))) (.seq (.seq (.seq (.w4 67632142607289646 274229399263972782 152915943400735458 102394621120683078) (.w4 111259308997022762 634145509017226 124765245877460558 107038953874984122)) (.seq (.w4 153901032832568810 114210973761867950 80433529798461274 66501553537877834) (.w4 154181601577207646 64672309803158838 254811508578391330 162342726547082154))) (.seq (.seq (.w4 149537410507152842 125047244942020898 634522417073454 15130369026628598) (.w4 216917979452736850 123042922198534858 80152733474160894 25966360880159830)) (.seq (.w4 634836993769482 47921576748195530 65515304506559962 118717519843627526) (.seq (.w4 152914908337212910 42687107792572662 13300094279026174 218918011422049874) (.w4 31878349174146674 211129893454622 38915107420569602 67912865808616806))))))) (.seq (.seq (.seq (.seq (.seq (.w4 14285308301872550 33144887775530282 96901551157874118 216954120523943254) (.w4 277329347670117546 152634459815218610 265368559688028406 156433414305551402)) (.seq (.w4 153901015649292570 65940094020161710 66078271671306062 124906546054368062) (.w4 120263866883574834 64672309803159838 254811508578391330 162342726547082154))) (.seq (.seq (.w4 149537410507152842 125047244942020898 185111109458791726 118571340498404438) (.w4 124766981054467270 124062980248767938 96904128275090866 154745603792374474)) (.seq (.w4 124204061343548334 106611110745939374 207663264487774822 104922299530679882) (.w4 66220473725422530 66359755225892694 120263866836389342 112522162524066078)))) (.seq (.seq (.seq (.w4 205976733941303086 66641238796082250 125472919284683270 65094887406637210) (.w4 58902377756298722 38210702917274247 122939296375180658 247489400924604662)) (.seq (.w4 118152907602856134 31177019458257910 39054994498847610 240033737067397142) (.w4 122378674386568110 205971111765936774 150241840952056906 66078271642340834))) (.seq (.seq (.w4 162342726547082154 109849421561664466 83250933905820986 65094887323143294) (.w4 149541769843250466 62558785365187326 124201626058162930 238346519517007338)) (.seq (.w4 123217743607565154 150241858102297010 71144816912435278 268320975855224650) (.seq (.w4 149537410451444690 222156034511510135 122512995132445554 80575152168272815) (.w4 32723310755350139 78743795228804182 67346640069395138 162342692186294510)))))) (.seq (.seq (.seq (.seq (.w4 125471093839961546 120263536137932954 26108648824538179 123920696550556578) (.w4 67771519641128410 33147503275738178 238340716909364218 265365200918221042)) (.seq (.w4 150382707262166058 70723089860071598 162342709366688058 109849421561664466) (.w4 83249855869424082 65094887323143294 149541769843250466 125298823664048894))) (.seq (.seq (.w4 152915943309251650 31879439876559730 38915107383738374 66219490229555378) (.w4 178533692485076822 35822254306037038 16257226571552603 68189381251106774)) (.seq (.w4 15273769255246154 38774357033553194 66078271630808922 109849421561664006) (.seq (.w4 83249894524129746 167128230732962558 112523438184798838 190349439538890542) (.w4 35822254439075118 67909597334963850 35821352276794078 162342709366688026))))) (.seq (.seq (.seq (.w4 106616067062697454 125050706791699086 65094887323143294 149541769843250466) (.w4 242000183663428603 66219490201371598 178533692485076822 106613210948767022)) (.seq (.w4 24840632734226267 67767173079305646 227822479427046878 124063847702664285) (.w4 251850901529232066 227789335176872370 210332973063668822 124203773548891586))) (.seq (.seq (.w4 167129020934849530 83107988808735350 178530458285049690 120263536137932270) (.w4 124484282092554558 268319644531623738 238375918572081306 168961606099212853)) (.seq (.w4 40041707510501638 42856470025142630 39054655166284954 149815522592752722) (.seq (.w4 118997216680415502 65094887323143294 149541769843250466 109849421494029726) (.w4 3744182895634 0 0 0))))))))
def a20 : List (Nat × Nat) := [(185,1282560285165766014474484359203),(108,4158389197661046520950996032823325),(433,5111662448124468051169749257027619),(141,409721239935984108371006433049491211051036),(417,42041825347076331646178554182428483619),(297,5909870359830506567979414678720657518172913668),(799,4056915251732616933621546451664931),(459,609128464156148175337515655203),(814,46590561110683844237730359979025004373122722381950),(790,631425893854990074316686770314),(738,1262775918316568366226685157535),(1970,95450865781902623492986137833152525678200071558393637462685802527),(418,495228910867695580518193496099),(235,172884213875410967902022887028259188719620),(414,129968048846604589180756127),(272,1416175553606191244736350448371179535956429282392397864992),(1693,495228912085180689383023902755),(871,272254972975220201758451790689266879946781)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 58905912518053297 107032678929567135 152630598716427654 40044413341995254) (.w4 81984274948622002 268320975855748954 149537410451444690 246468346585484754)) (.seq (.w4 122937952143477530 38633198628831662 59602332797305934 162342709366687706) (.w4 125471093839961546 120263536137932954 122656481408781778 124484282092554558))) (.seq (.seq (.w4 268319644531623738 123357527608856730 230285459514006134 14850070731231610) (.w4 74803983019478314 268320975855748954 149537410451444690 265468354193984354)) (.seq (.w4 66500853490326910 66219099313473374 178533692485076822 78360160161434926) (.w4 177260037037166025 265368997596170418 167130597225468494 123217743571131698)))) (.seq (.seq (.seq (.w4 81983403188490522 66078271629363514 162342726547082154 120687294791750610) (.w4 83249855900749114 65094887323143294 149541769843250466 238342701102734078)) (.seq (.w4 58937566424532618 125330515198809161 33004004055649738 64672309839857290) (.w4 66219490150256082 125472919185983318 149541769843250466 93103085246585598))) (.seq (.seq (.w4 189329948515436734 79027031226520942 93101630292561350 66219524525721842) (.w4 66641238779955030 162342700776491774 190351136051893202 119701797498850606)) (.seq (.w4 193064069284955962 172757313531219365 123361431517071586 87474561794905350) (.seq (.w4 123078719654005178 123925253367464754 80435290813436082 87752450423064394) (.w4 65938534866028394 125472919185983310 190351136037342686 118857372568718638)))))) (.seq (.seq (.seq (.seq (.w4 65094741346032382 265330588823913386 774371878048450 105767957154694006) (.w4 31882386436593374 117309431904141314 80718518072970730 78750413805390806)) (.seq (.w4 193025255618712334 150382707260197182 125049946500436246 66078271663573274) (.w4 105062534425676014 178530458285573994 65094741383515630 190349426650321186))) (.seq (.seq (.w4 15274581139197230 209633596793789182 274795299869758506 122936758089875582) (.w4 44692048868874334 70375301513346 172756454550995230 154040971368268870)) (.seq (.w4 149819645666463902 73537873960308910 66078271640504442 162342717956885310) (.w4 119137966944097234 15273627550158170 34552915373660926 268319644531623726)))) (.seq (.seq (.seq (.w4 124908294066606234 38952778640460850 39055243576803897 124063538647338374) (.w4 150241845186857362 162342709366688910 125471093839961546 124908294066606234)) (.seq (.w4 39092687215594546 109989725208518049 29344657644391850 65515304535132586) (.w4 118717519843627526 110728871972507118 110693820694596025 102389935216985174))) (.seq (.seq (.w4 255232535480573070 125050083953021510 65515304506558658 162342726547081662) (.w4 125471093839961546 154322308961996954 123638620167276230 102425385892384222)) (.seq (.w4 121671366212522621 498776807376410 125187196437860962 85783285193579854) (.seq (.w4 113085391626507322 111114263605348394 109849421505824586 207661821344421154) (.w4 66359755225894370 118717519843627526 214521967549418990 28784602455935658))))))) (.seq (.seq (.seq (.seq (.seq (.w4 254806835514510786 237779235794521190 125050801235366290 66641238779956138) (.w4 162342700776491774 119700916897518546 15273627550287674 64669930370571006)) (.seq (.w4 149541769843250466 109849421559956142 81030796591303618 168955975440073065) (.w4 122942294240854570 102391623130353010 34552241025126798 15273249564590766))) (.seq (.seq (.w4 153619553557090586 109849421561271250 268319644531626450 120543645425143962) (.w4 85780287394447795 263956825280547378 149956616365474886 66078271650992306)) (.seq (.w4 118717519843627526 119841641523383790 86630922910728959 74101730234009570) (.w4 19354984617548254 26951244071247326 150241845202323794 66078271670257742)))) (.seq (.seq (.seq (.w4 65515304506558330 119701797365813766 164597524329468190 93664537337727842) (.w4 64670737871736238 109849421559956142 118716896979127650 102429895622202322)) (.seq (.w4 123079694603982765 118571619771683562 122514842018188126 66078271634605766) (.w4 154182482012869126 24138452902678818 102530612605160890 118716896979126306))) (.seq (.seq (.w4 123223859526702034 85780394768763747 96479038014033382 123922770943350146) (.w4 119979767564144106 265365200918219618 158123668553664546 92397977326784794)) (.seq (.w4 178530458285049690 65098508069834222 118717880431218018 15273777869692362) (.seq (.w4 109849421559956142 101968091026656590 120545320268268490 268319644531623726) (.w4 124905257516470426 101971836202224690 61013440058297298 181626558634722266)))))) (.seq (.seq (.seq (.seq (.w4 105064351247304738 178530458285573994 120546368320376302 268319644531623726) (.w4 24136945371648154 73292399399341498 28784602455935413 86064790323139954)) (.seq (.w4 162342726547081662 125471093839961546 229297612797579418 165439187630753962) (.w4 109988982192413294 102812474117657634 39760270088571522 122372201812919198))) (.seq (.seq (.w4 254806702332775834 96759980444162578 119558908181809590 113084854808547506) (.w4 66078271633427710 65657261765625722 66641238779955014 15273777841900890)) (.seq (.w4 61014801574856326 24138452906083238 120545011114642874 154182696797537242) (.w4 162342717956885310 73257678884246482 118717880597415738 240418386961309130)))) (.seq (.seq (.seq (.w4 29206849321765942 117027007738741570 156575474496899714 65515304512720354) (.w4 101262656600869262 178530458285311842 65094741460454894 61010167320744222)) (.seq (.w4 64671111545422758 149541769843250466 109849421559956142 109993684136594786) (.w4 29344657644391850 87049952741757642 66782564658120522 178533692485076838))) (.seq (.seq (.w4 119701797365812526 235812994410449538 66219099325012630 181629917228894038) (.w4 178530067498339630 634596686338711 172756467436290062 44121655722181702)) (.seq (.w4 150382574144654758 124909105936273570 44160177392127026 254806569217758845) (.seq (.w4 203580541667838658 87751823357971738 118857763222914922 15272004020411134) (.w4 64669878830958214 109849421559956142 190349688646733154 58798628528528842))))))))
def a21 : List (Nat × Nat) := [(462,60452747696981214421778467),(661,1059738637976438296927414861993),(1371,4158389201288045795595029500665891),(108,507615868854702893923062538269),(520,4158389201288045791091429873295395),(246,334871083523071968534876927858990461165603),(831,4422072909464919274153037949050915),(672,42040892309187402232050075032682438691),(313,674075189872687362870919451774299400917892861895290813094764761808920),(417,52926898415023734227476853149472478335370917934582994357127729580078501486596)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 265928047766996613 117029095078957406 125048941481628626 190176306181377326) (.w4 109993358872874202 156433474284490214 65657429289142914 154179905027114822)) (.seq (.w4 32864065413516718 190349426606280138 109849421559956142 117029095180143970) (.w4 66783144530088218 178533692485076838 125048881347890670 123079707538394367))) (.seq (.seq (.w4 117027003314144050 24841512202241850 121107050481126822 96902539037056074) (.w4 26390952836928774 125049040302310362 86062973497706734 101262630830279422)) (.seq (.w4 109849421506611042 120546364023704934 118010924473321262 119562709142930422) (.w4 87757243619153186 268320975856273258 149537410451444690 193025255648595274)))) (.seq (.seq (.seq (.w4 106613476225944830 154321059189431382 123041822653353270 28784602410325358) (.w4 117025762103856578 81983403059645870 65656492953110362 66641238796076870)) (.seq (.w4 118717519843627526 119704653541477870 96059732096812858 235810491585335958) (.w4 80292783806417086 262971624202766562 60447362281081030 51580476331196610))) (.seq (.seq (.w4 123637945811009650 119277583406665126 79030312496597182 30191977380515266) (.w4 177544161960985450 124488229103279410 149957780376453554 69175011821293742)) (.seq (.w4 80433491143887106 65515304535132922 66641238779956138 101262630830279422) (.seq (.w4 178530458285311842 120685748602998254 149541769843250466 231732122616699646) (.w4 78744813168432498 264522657115998442 119559406271796890 81137273090673394)))))) (.seq (.seq (.seq (.seq (.w4 80433881985779546 87752450423064394 118854816874695422 66783144662600014) (.w4 119594427512719206 77898395227458989 14988665149004758 72836351180478074)) (.seq (.w4 124483646448404462 125187978186921742 105066455914582966 101264305868179306) (.w4 65938534865766242 65657055635769166 118717519744927558 268319837767142894))) (.seq (.seq (.w4 122942118247861726 95633479218661359 156153652917241838 158686476807770474) (.w4 80011712517965682 66219099325008626 65657055607195478 83812801526433606)) (.seq (.w4 66641238796082482 162346613541636606 190354872617209294 125049821923315046) (.w4 119595303701126602 77200265682951149 66219997006072478 178533692485076822)))) (.seq (.seq (.seq (.w4 83813737835203886 94086770347051518 6407135577182834 123356865961204694) (.w4 117166005722224946 158264071069572258 154040829733179930 43841744171501850)) (.seq (.w4 64955837812640078 124344317758868966 105066455914584830 101264305868179306) (.w4 65938534865766242 65657055635769166 118717519744927558 268319837767142894))) (.seq (.seq (.w4 65099010533821918 2048366558088519 247170277322850994 2044445308159858) (.w4 118011130728877498 72836235241132314 65515304523729134 118717519843627526)) (.seq (.w4 109849421584076270 124344128856722738 119595479854942010 79873556343624081) (.seq (.w4 80052471759177954 169237845753269697 119981713240952266 98588609961332194) (.w4 66782564658644826 178533692485076838 124346134481538350 188943224353362635))))))) (.seq (.seq (.seq (.seq (.seq (.w4 231867522537298450 117309333076120302 98591775443452858 103373929387067354) (.w4 98873572539828198 66078271659117362 119561090077492446 123637945911674298)) (.seq (.w4 109849421686574546 156152944311603374 65796788090507802 158264148305971398) (.w4 262969983530109262 66783144530089354 80435101811410790 268320975855224650))) (.seq (.seq (.w4 149537410451444690 2187994928093950 78183439434974546 122935770299697306) (.w4 259594096285122618 149960378822495710 95352651816997146 66219997007516362)) (.seq (.w4 178533692485076822 124346134481538350 123218538014610123 169241822678027526) (.w4 220332387219083622 80295708678364246 177544161994151906 66219271108627190)))) (.seq (.seq (.seq (.w4 98870540216895318 99010822426397782 66501553538139986 83817096532264798) (.w4 150526163412651470 105064218172398898 268320975856273258 118716634947326930)) (.seq (.w4 124486081627098594 254772446800448990 103092488912313246 123361637706174822) (.w4 117447515098775566 170510753807011246 117309333102198846 73537620506643186))) (.seq (.seq (.w4 179794196582042490 98870093528238846 101122962788386634 268320975855748954) (.w4 149537410451444690 150527005206449510 124486081580961190 45533278464315566)) (.seq (.w4 64956915844844970 243126418546953702 259593649609706958 50174440544634682) (.seq (.w4 37511843019294466 254808987255375202 125329630551284290 163608346005409226) (.w4 123921340824621806 88456232409697734 2044445308553730 154044862669063610)))))) (.seq (.seq (.seq (.seq (.w4 113087156910755998 66078271665014906 43847989108087550 109849421505436882) (.w4 65657055760944594 268320975974893382 149537410451444690 107491905420725606)) (.seq (.w4 1337309115777277 271135991849746454 123217107736002774 149679019817114846) (.w4 66078271634606362 162342692186295034 125471093839961546 43847989102973082))) (.seq (.seq (.w4 119700513169674422 124906503125798338 90146181707402290 65099010547325694) (.w4 124165953081773482 12174812907510426 123217107728662862 162342709366688322)) (.seq (.w4 125471093839961546 270568007127503002 203690588211449190 117445556553976478) (.w4 66078271636050078 118717519843627526 83812857389321710 203760118383054286)))) (.seq (.seq (.seq (.w4 271132053364737205 217795026706337974 184865071173278794 492591986705798) (.w4 223706062451180798 98591311477802294 268320975855748954 149537410451444690)) (.seq (.w4 43847989104677330 107456871398050126 243126762176972598 16117794754989518) (.w4 119560252367379666 46408489694860958 47500163144815425 123218542429898039))) (.seq (.seq (.w4 223703670221635638 49470522089604342 46381276712861710 66219271122654878) (.w4 65515304523728726 118717519843627526 270713457400942062 107457665904870622)) (.seq (.w4 122934688085640462 64953999565324570 124348990601891302 65099010533821918) (.seq (.w4 192284009874394578 80577170694674962 1907693631114670 74804476995767558) (.w4 66078271633426746 105062534425676538 268320975856273258 1938969538794450))))))))
def a22 : List (Nat × Nat) := [(482,5375062226712041451095215742402816726839607453),(462,7379485802854152151075),(14,28580714383874275802414144226609889297),(849,61662596286189624462213155),(568,9777171275262065138486350519222408),(763,61662596286200069822677027),(70,505139989145499400544797130787),(53,1741064609822660932406996520823021395412847416334272897036),(1922,24847133642105386361662075852829830821342469013516),(1447,495228912122074177528429420559),(86,20463297772886406531612878016271058648214520021004),(329,505139989145499408791134339107),(13,96272965119383104583028146695057660526685588139645641910311297028)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 1938939502723125 124205671902026201 4016105979580818 123363604805779686) (.w4 97742243651848326 12877911871916754 122934688011452438 123925283464741146)) (.seq (.w4 88456232409697734 81983403188881922 66078271629363514 66641238778383274) (.w4 259593933063523806 243125997672008014 99014310059380178 98871768565352274))) (.seq (.seq (.w4 268320975855224650 149537410451444690 88491975122292138 181481302784544177) (.w4 122374748713457314 125329608966084698 83110780667760006 245520184226942094)) (.seq (.w4 42435507560062110 41307855391621134 71732604634438 15412191686755710) (.w4 80016261021371822 67345342978263374 66078271641290830 43847989092355534)))) (.seq (.seq (.seq (.w4 64953999565325582 262970696544226790 66641238796080522 66359755225894246) (.w4 111114255015152382 162342692186295034 149537410451444690 109849421694701026)) (.seq (.w4 160515806426894518 125292845075340498 122373030904270014 253541044256576598) (.w4 173607468038163106 42435932736001986 45957616837002566 55239466579330294))) (.seq (.seq (.w4 48624821600191190 123217107736010282 64951740407422174 177542783365749110) (.w4 123078212885088722 179796735086366022 125049959361353098 114211008048204058)) (.seq (.w4 80433529798461274 65515304535132922 99010856787184554 66501553538139986) (.seq (.w4 125472919185983326 118717880483385810 118856444745162186 124912443023367694) (.w4 65094883046001714 94231338846231294 63828069595814986 98588116024756010)))))) (.seq (.seq (.seq (.seq (.w4 268320975855748954 149537410451444690 236475671371124190 76354655219550362) (.w4 268320975855748954 149537410451444690 152634459764328603 775591674581178)) (.seq (.w4 149537212963160170 204882187261513890 64953346699628005 66078271656758690) (.w4 118717519843627526 109849421584076270 25933634345573586 262088502691564006))) (.seq (.seq (.w4 3735309551732150 150659569473622262 26669850717388870 66219997038842018) (.w4 178533692485076822 124909084434959662 3273717597801522 14426818771877898)) (.seq (.w4 49615292707573946 149819619804905478 2429292667670798 40181976707432542) (.w4 154041839037259126 117309384640499866 259593048245830959 10451329646792142)))) (.seq (.seq (.seq (.w4 149538282466379394 10063096617996558 2466515968917914 49609971090653542) (.w4 63826239965434722 95774758018551242 124909093047307606 2499514309217330)) (.seq (.w4 117867893652655557 162342726547081662 125471093839961546 194569858007666842) (.w4 492591947907346 149535082515072390 156296755792154782 45537002177890070))) (.seq (.seq (.w4 125471287113486574 118717880483385810 43843522365562314 109849421505436882) (.w4 150630235889667426 49614631127417970 117873584335683858 78463535727054254)) (.seq (.w4 46654552599629098 123357871170588090 160515793535568026 268319644531625318) (.seq (.w4 43847989102973082 83812526653906130 120549078392966606 246646237768420678) (.w4 225532093636088982 1759401255311578 217935249976131662 6966744296525290))))))) (.seq (.seq (.seq (.seq (.seq (.w4 497681495819654 40324986233225226 150667579482375286 153619669491192058) (.w4 66078271641292258 118717519843627526 124346469511400942 120545011114640606)) (.seq (.w4 47924729109220678 204847165969072242 125291762743581906 270853086758509078) (.w4 13864161046626694 121104610877575822 150667579482375286 92397977326784794))) (.seq (.seq (.w4 268320975855748954 149537410451444690 124346469474438622 47924729111317858) (.w4 193268175777635538 124203275399796094 185421754944654678 42855379304382846)) (.seq (.w4 70375225229706 152490569770141058 13726567443402994 125049955089977502) (.w4 80433491143888046 66783144478705482 178533692485076838 120686959784299822)))) (.seq (.seq (.seq (.w4 124905859049786682 243127805815491634 47924729111317858 65099010445475954) (.w4 117870556453437835 118015382648062182 190349452369004410 122936182616562430)) (.seq (.w4 66219099357911598 118720259934062422 149537410453279698 42859244790913399) (.w4 152629808469705882 52848874699693626 95774758018551242 124346469515201878))) (.seq (.seq (.w4 109849421485645326 4012480965840226 65099010546008490 24284614937578123) (.w4 183599258372742218 42854606013012046 49891441769907354 152634459764229502)) (.seq (.w4 153901015648637158 124905859049786674 4012480966757426 158267227837235626) (.seq (.w4 235809297517580930 83812857314479398 83112906490449358 119561205851031386) (.w4 162342726547082154 149537410507152842 183839867920256302 244817978590301602)))))) (.seq (.seq (.seq (.seq (.w4 66219997150383534 178533692485076822 124344128731811118 14988664961047294) (.w4 160519203690716370 49751919756906778 149538179177447434 273422443570466146)) (.seq (.w4 49899782603604357 158265209161715142 123077680286732930 14995738734041462) (.w4 83109303062560882 105062551606069166 268320975856273258 149537410451444690))) (.seq (.seq (.w4 83817096493731174 154326075598245326 7007941485071686 172334783357978345) (.w4 63829534108484970 123645659561002462 270853121211176810 62418594407581090)) (.seq (.w4 351850318991714 40043511300685826 150667579482375286 125049946503713050) (.w4 66078271671306522 162342717956885310 125471093839961546 243127638383202458)))) (.seq (.seq (.seq (.w4 124912443023367694 119560175140932658 95637374776839430 65094882974436786) (.w4 239746365215507567 266629514780020142 83109303061649054 162342709366687866)) (.seq (.w4 125471093839961546 83812810117812378 117308345262480126 123359327164501414) (.w4 1796389514707142 122373004964071081 204987976574504354 254813316678753198))) (.seq (.seq (.w4 218918466772862430 212371140314802 49189261907394562 114212288022122658) (.w4 66783144479229786 66359755225892710 160514934598865414 268319644531625318)) (.seq (.w4 259591635405836442 119560175099645406 152772530147887774 60345851871564006) (.seq (.w4 119979741987933625 122376093205469522 204987942214897058 237779296095640494) (.w4 1761059042434122 154043028758401598 66220473713495522 155551574))))))))
def a23 : List (Nat × Nat) := [(849,7527172398211540779043),(550,62267059277073832339447843),(640,4056952391144234312481373151559715),(26,6247477392277925495570956791603220),(837,334871083665073594561223977131005020676119),(68,1373229753380661993859249258422622195097530684729830047760),(1455,60452747994222638588518413),(674,495233748379047696082967748639),(49,60452747696981212408307725),(283,495228909318169078324577697805),(1186,148390692399508577923526965403410868143200371462079588046205202221389293430147766366962870850882356209763201623261197)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 66641238796079753 101262630830279422 178530458285311842 118717880483384814) (.w4 259591635292986826 243126568889159134 123359327082974534 152772530147885254)) (.seq (.w4 167021432071065830 209633284312206081 254812504881175290 81138192249324878) (.w4 120684412813511854 158264333070437730 66641238796079394 125472919284683270))) (.seq (.seq (.w4 209596335816904858 200627734340634886 3731156276157514 42855379304383678) (.w4 49609966792934554 117448464177759614 164738639868662402 152494164767347090)) (.seq (.w4 152915943426822386 125049955089974382 81137273090673394 65656492954291374) (.w4 66641238796076870 243126568897811746 117308345231151394 43843410747919142)))) (.seq (.seq (.seq (.w4 66220074321517778 178533692485076822 270713122371079470 6970270301490226) (.w4 60977582423477710 90007389888515410 90146121650083054 118571413411266718)) (.seq (.w4 6970270301489958 66219997086551462 178533692485076822 259594860791008558) (.w4 243125997672008014 60980769339936098 188943082469264722 123080686759251386))) (.seq (.seq (.w4 15692721809329582 66078271656758570 118717519843627526 109849421584076270) (.w4 49155319924202706 150664409901502702 50032398338818222 12562056855621786)) (.seq (.w4 118150635631345670 123223808042802854 77196855436709290 6125665083396738) (.seq (.w4 47785460561941282 265227572893124374 51019025527803370 24278451544982082) (.w4 153760291045445050 76352623727415566 105062551606070446 66501553538926442)))))) (.seq (.seq (.seq (.seq (.w4 125472919185983326 268319644531626450 270712186062311578 109849421686572254) (.w4 122936947195711774 120544577319012506 65094883046001990 194150170911283966)) (.seq (.w4 93102708414155338 80720343544170694 181626558661596538 125048842743648898) (.w4 76352907156195610 86064180383909722 268320975856273258 149537410451444690))) (.seq (.seq (.w4 154185338127322426 122937114620006690 120684382802872474 265227571850347646) (.w4 125047227705658858 105062551606070446 66501553538926442 178533692485076830)) (.seq (.w4 124909084434959662 184155189517323314 50319267897054323 7388724581827698) (.w4 6865640653390018 194432445797832929 80016583016513870 10767231767216234)))) (.seq (.seq (.seq (.w4 49470741132935174 152775188758991982 81983403184951546 65656492953110362) (.w4 66641238796076870 118717519843627526 184052008188972526 167134192223718829)) (.seq (.w4 184022364298216774 265220005117496578 122936947042617742 154040795308951706) (.w4 66219490206093582 125472919185983318 118717880483385810 43847989131550154))) (.seq (.seq (.w4 83812526653906130 120549078392966606 264061632221482310 242283346561145126) (.w4 158263078825958050 272261758634754050 117586294147060850 81983403188490522)) (.seq (.w4 66078271629363514 162342726547082154 125471093839961546 119137966976733338) (.seq (.w4 109849421485645326 154326075653425486 47927366221237602 65099010520583602) (.w4 276058024541585523 217935761073835498 66219490313049898 178533692485076822))))))) (.seq (.seq (.seq (.seq (.seq (.w4 120546222295944494 67065168299920694 185421754834553058 256638394308563190) (.w4 167129463465123190 67772417235557026 83109303095333146 65656492953110362)) (.seq (.w4 66641238796076870 160514934598865414 268319644531625318 124905859049787546) (.w4 243127805815491634 272960378017748670 123357871091158370 122936182742518430))) (.seq (.seq (.w4 117867939706536050 123079600190853358 158263001663610230 125049946503975566) (.w4 66783144478705482 125472919185983334 268319644531626450 43847989102973082)) (.seq (.w4 124344128717262302 119560175141067518 259593215816566098 9610164459210554) (.w4 207097608673758486 152775201643757674 66078271656759546 118717519843627526)))) (.seq (.seq (.seq (.w4 122937823317528046 89164657243361523 270011191566993918 123215686160287618) (.w4 152634404140942458 269023370598225222 4014770149461434 153619553557090586)) (.seq (.w4 66219232461261554 65515304497907542 162342700776491774 120687294791750610) (.w4 149541769843250466 43847989108087550 204848119540157918 272960378017743426))) (.seq (.seq (.w4 123357871091158370 27129137544628894 166567896285781525 117587784442909474) (.w4 95352545553485254 63121590420441762 634098281678370 119138971992792654)) (.seq (.w4 43843522452720946 119560175099645406 259593215816566098 156296755894126394) (.seq (.w4 178527486165585382 109849421561662946 268319644531625318 65094883209711770) (.w4 207660368571632966 80014087704220934 122937952111101810 119137902416691618)))))) (.seq (.seq (.seq (.seq (.w4 83812092860763462 243125997797969358 80433697357107482 66783144478705482) (.w4 65796788090505062 162342717956885310 125471093839961546 70552086780252314)) (.seq (.w4 90003670585378690 66219146602940790 98870540211259222 150631842157102922) (.w4 634540662395746 20900180613726214 247209167151372654 230742863927119278))) (.seq (.seq (.w4 47921572212703642 153901144468553850 69177056252334254 268320975855748954) (.w4 149537410451444690 243127788606917990 109849421485641086 184441075393334570)) (.seq (.w4 161497807796112870 54959524673032830 492604851684466 16959393480376326) (.w4 150241836532564446 120686212482928910 43843436376298786 65515304530022806)))) (.seq (.seq (.seq (.w4 118717519843627526 123497848398220782 109849421671239102 95070366180344283) (.w4 112807056383087354 42013015957507462 98594764697572398 76352331650501774)) (.seq (.w4 257768202605235330 65796788090508278 103373684565412602 252558377159952218) (.w4 2186573324062050 50174599301662138 225992900616722710 74103253046109))) (.seq (.seq (.w4 217792549677636682 51302639278819958 267193701708270982 125049959354798566) (.w4 120265082315148018 79312204178197958 66641238779958562 245521116345339314)) (.seq (.w4 179800007700712242 120684404223314686 121528820563249914 66078271661215010) (.seq (.w4 118717519843627526 84798015512841710 123497848260988346 243127788606915806) (.w4 149960378822495710 272538169862684735 272580007119488150 0))))))))
def a24 : List (Nat × Nat) := [(1308,179602476137358845169453000500488218529549296683024388),(48,5537652457623711132448944115965984),(1727,900816138043719715),(1756,526790338608430889939003089190398499946512),(1639,4056959804274703493417949892714527),(118,5862111609807916383559423279824931),(1605,21923951962843786625657209497743618411341231136780),(15,82284920741096482796081667214948691236777684857819273395450388495),(1936,226750336782867609804034013933109261253940865866784782)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 154037247830721105 150101223722651926 23012196513681874 124911940586638774) (.w4 218918465587612722 637014555690186 21744614371033094 150241965505577554)) (.seq (.w4 123780238176096426 109849421485644542 211180390769855954 21041394857221194) (.w4 174586363985855078 121110482344679802 2185230225841854 150101219427684634))) (.seq (.seq (.w4 66078271671307282 121528438362411474 123782389863744734 223283811391704542) (.w4 190349873441085470 162342726547081662 125471093839961546 118328653369643162)) (.seq (.w4 125189511529569197 95912600625414986 218784201706769874 161497717483700818) (.w4 16537035096526202 154040782542933446 153760291049115814 160513783497822378)))) (.seq (.seq (.seq (.w4 118572951171829094 117593213234646362 66641238772095006 118717519843627526) (.w4 123497848398220782 109849421671239102 95920205790544346 47784197907352778)) (.seq (.w4 150664564540769690 775278150747686 22026093385154578 178530192046097002) (.w4 149537410457345482 43843436376296806 124911940586635918 201853123967913010))) (.seq (.seq (.w4 20900159227759958 67631924590477666 150101116324483358 66219318360608226) (.w4 65515304497907542 162342717956885310 125471093839961546 123779323285016730)) (.seq (.w4 123219023393397502 497217878917475 51586420599226914 150526678863255430) (.seq (.w4 9503540719455586 23011088414343606 149960361683783094 66219271122653358) (.w4 65515304523728726 118717519843627526 123783519557979630 124905858910853886)))))) (.seq (.seq (.seq (.seq (.w4 230742876807826482 178669825871217115 19210669417238730 51586420569212430) (.w4 100846345473824646 149960361683783010 74804133358276782 98870102118435642)) (.seq (.w4 268320975855224650 149537410451444690 123780238176096722 124905858910853886) (.w4 174556137189215282 50032815053279726 211125580006514 54537445383929858))) (.seq (.seq (.w4 150101219427684506 50037503994334590 254805895040008210 124204499317496682) (.w4 247770575367117450 70584589969069210 154040765305522126 76352370273750498)) (.seq (.w4 65656209485268826 66359755225892678 118717519843627526 120687294814162414) (.w4 121534240866108898 123359760881747166 67629068370775310 185601323209788882)))) (.seq (.seq (.seq (.w4 165864397915883205 167130545662400362 3731001813572682 152915943447661850) (.w4 50032699089158614 211125584725106 185563016219394674 125049839129399470)) (.seq (.w4 66220473706810098 65515304497907542 162342717956885310 125471093839961546) (.w4 243127788606918810 109849421485641086 117593213234646362 124484372325665142))) (.seq (.seq (.w4 123219289580574598 165860588405424615 26671280907686754 21744614113476626) (.w4 162342709366688498 125471093839961546 124905858910851226 152775210203679794)) (.seq (.w4 36950211622636891 66078271671307606 118717519843627526 150630918817385966) (.seq (.w4 21747612000650354 73926037025001626 70584589969070882 120260817416685518) (.w4 159390078318483478 164316706577258678 247916642878688214 17100298587540082))))))) (.seq (.seq (.seq (.seq (.seq (.w4 211884087761110914 125049839126252974 66219271112165658 65515304497907542) (.w4 162342717956885310 118717880487842770 123780238202969546 118574686277671678)) (.seq (.w4 85220137859222962 207660368569795034 80014087704220934 15414511007631218) (.w4 154037690037898510 65656492959403490 66641238796076870 101262630830279422))) (.seq (.seq (.w4 268320975856011106 149537410451444690 123886629882760550 152773681311843038) (.w4 150663112736051450 152066927052525010 149819645666462982 66078271634608398)) (.seq (.w4 118717519843627526 152105800923155950 27515027255530997 235530816252612038) (.w4 6268421032840498 226100523907223778 1479433749857066 3167815414120654)))) (.seq (.seq (.seq (.w4 633342320378614 22026093405339654 16115080333951594 122934911194300862) (.w4 154044222718675182 153760291045839006 66782616210575530 125472919185983334)) (.seq (.w4 268319644531626450 243127788606918810 118574686277666014 202313023811914175) (.w4 269021772788993466 29907873934544322 208080924258274634 150241845250428342))) (.seq (.seq (.w4 111115264387518634 65938534864979786 66359755225892686 118717519843627526) (.w4 52991347439504878 243127788579261738 72656277147815390 124063877770315742)) (.seq (.w4 72835303120896858 268320975855224650 149537410451444690 120966969098079658) (.seq (.w4 72693114064015938 101685058048297458 164455446762129375 169380670417209346) (.w4 151793654439839766 154041843244798138 152809436829126810 25969659484117209)))))) (.seq (.seq (.seq (.seq (.w4 122234161572286710 17947656927646498 166564477586706658 55381762905281306) (.w4 7670805185495082 70383801401434 21884685882294294 21744614133924454)) (.seq (.w4 65515304574718226 118717519843627526 121528438389280238 123779331936027870) (.w4 123359760881752830 123216171533271470 124342067145277890 72980506289473982))) (.seq (.seq (.w4 35537313289539014 16403680566381834 16258944558632362 124342281793110466) (.w4 76354668155308478 268320975855748954 149537410451444690 124911940586636770)) (.seq (.w4 249424692834012210 14994798244205850 177544106242673754 196266452871613094) (.w4 98590426759239630 66220473738397774 65657429286520662 66641238796076870)))) (.seq (.seq (.seq (.w4 101262630830279422 178530458285311842 118717880483384814 118578753634639306) (.w4 63832227067530730 124343553205930502 109849421526533954 111259214500891667)) (.seq (.w4 85221383350194462 122937960706542310 108723470012973466 114211480541399558) (.w4 105626502286739290 99010822426397782 66501553538139986 125472919185983326))) (.seq (.seq (.w4 268319644531625318 124345318431330458 125187965251290946 87751771994523446) (.w4 220151840708824542 94371029527106190 16118207070277030 105627240973271478)) (.seq (.w4 124345395746905162 65374532644046614 125048876995382690 124908350044967430) (.seq (.w4 118717880483384370 184404913840528842 149678117945154866 66641238796078562) (.w4 120686225394307590 149541769843250466 180718994 0))))))))
def a25 : List (Nat × Nat) := [(840,1226140867786057037056709337457249928068782160776632975389),(88,149675398810460823566592913251962689933576048533069852),(1505,2230337245923512263897298254196341279570853923),(387,4114724346926156180583515232921885088009281571),(1318,149675398910815536926029027109940948208504083130318863),(1541,619044377362246449985405444131),(1080,29598842835527289094293455018615429696512495681549),(503,735051123160851395416766554866778259914776),(517,89727920307721117715225689288852176920),(842,7379134522083217006625),(1378,75263159443418773270888483)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 115231745718426541 248895831012348537 123641489244488034 32441548040635938) (.w4 20758798880939702 36952002640937558 115201410316567886 164316036531555786)) (.seq (.w4 67631924600312162 122236429392612706 153619660931535126 65796788114755754) (.seq (.w4 71144816912435278 66501553537877834 178533692485076830 120686959784299822) (.w4 121534240866108898 118574686277666014 118156716193451438 173043362855980522)))) (.seq (.seq (.w4 159390078386903842 94086264628517018 113084854744976866 110129255805552474) (.w4 178530458284525386 268319644531625454 154185338164547738 20869043269734690)) (.seq (.w4 154322429131560090 31879641868212410 74137733632354 253969209442245506) (.seq (.w4 150241974068250498 65796788114755754 71144816912435278 66501553537877834) (.w4 178533692485076830 120686959784299822 121534240866108898 123219427114419422))))) (.seq (.seq (.seq (.w4 153759526462098726 17771723295886814 22308431678865942 171070190339686422) (.w4 118434395591743366 154041873373267766 74804477019099302 65657055593826138)) (.seq (.w4 178533692485076806 124909084434959662 118578753610648626 125154568657374634) (.seq (.w4 124488229222025014 118574686277669146 63827378226628891 247773126657381994) (.w4 117307198506208610 633342326669486 4152393729639030 123078685411181210)))) (.seq (.seq (.w4 74805791279091886 66078271636047790 101262622240081894 268320975856011106) (.w4 149537410451444690 243127788606917990 109849421485641086 213395389013232938)) (.seq (.w4 35543991963686570 254390545831756814 150241974068256410 66219318407401642) (.seq (.w4 66359755225892694 118717519843627526 121528438389280238 123779331936027870) (.w4 109849421505698558 211602475374907679 202174180241508222 35539967651679690)))))) (.seq (.seq (.seq (.seq (.w4 246927507473501526 774681124346942 124487795364926206 124342281839907102) (.w4 150101116352006118 101122215472729570 65657055593826138 65796788090505030)) (.seq (.w4 162342717956885310 125471093839961546 123780238176096410 124905858910853886) (.seq (.w4 123254615781477426 65380326707764889 150241965509509782 121528438362411178) (.w4 124026907703182558 37228834618939834 124204473479791238 150243000472633934)))) (.seq (.seq (.w4 66078271656759466 118717519843627526 124906138109808110 243127788561566770) (.w4 152212194701577678 153901015648506042 81948078125289742 43137343815617890)) (.seq (.w4 633342358652018 21744614133923846 47923109913102166 123780238176092282) (.seq (.w4 109849421485644542 201188058907643178 98871901762422582 105062534425676886) (.w4 268320975856273258 149537410451444690 223669088211766750 160512469375321238))))) (.seq (.seq (.seq (.w4 48594212536126822 74189163660558 254386804946048394 123780238203490478) (.w4 124905858910853886 171066440738868274 99014310072092518 65657055593563986)) (.seq (.w4 66501553593321286 125472919185983326 120546226586458430 149541769843250466) (.seq (.w4 133459025391848746 134760206116916958 135604596688096950 136024434059579034) (.w4 137012413954461750 138279008401297446 139264136460832774 140249264520499178)))) (.seq (.seq (.w4 141797342533980106 144049198183944142 146301066719203338 139123265829801890) (.seq (.w4 136871405884739426 135464718193856290 133775078058430206 131663959896952526) (.w4 166563528401391263 45532398016861578 130678758822580142 42014085322313330))) (.seq (.w4 117308632921083186 144607775913084858 252559592705039750 137294185300690306) (.seq (.w4 161220228237692326 154040765305520246 271693740644828706 147708484554000230) (.w4 207662882219167834 262975000176168914 136548422 0)))))))
def a26 : List (Nat × Nat) := [(818,2843683974263676653135975575369058223549137030),(582,1327133384710294878323290472483),(1095,34065524270098072742610746591551168547),(875,4056878109603314983249934771576860),(464,28913001060791379437340778287950200863),(855,12176310296714047717411),(30,60452194375727645188186143),(473,4990052183726217913822576021930019),(1069,155351174173577945354444814),(1041,24051458544984715317366754775166018413781596594814700577648255461231556599227825391165396845570635723245686607980875866996389005502882841159603659047377736771548477205761470698781384351769)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 49).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 39 then (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x27044dfc923114d228044d08969124222e442887f10f221cc437086790c5217842d885810ad2152429885290a01d2e3a547498e7b1c50363c65e8a8014fa29e053b8a6514c425f049708e41156226444a8861108c20d02a685400a7e14f829e853c0a7614e829c85380a6e148c28b844d078c0edc1ca0368 else 0x285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e9) else (if page < 3 then 0x28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a else 0x295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28da51b0a35946a)) else (if page < 6 then (if page < 5 then 0x29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab else 0x2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb) else (if page < 7 then 0x2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b else (if page < 8 then 0x2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b else 0x2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb else 0x2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b) else (if page < 12 then 0x2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b else (if page < 13 then 0x2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab else 0x2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb))) else (if page < 16 then (if page < 15 then 0x2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b else 0x2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b) else (if page < 17 then 0x2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab else (if page < 18 then 0x305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb else 0x30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b30946124c241847308c6114c22184330846104c20183f307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c42988431066208c40988030fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c else 0x31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac) else (if page < 22 then 0x325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910321e6438c86990c32166428c849908320e6418c82990432066408c80990031fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec else (if page < 23 then 0x32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c32966528ca49948328e6518ca2994432866508ca09940327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c else 0x335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c33366668ccc9998332e6658cca999433266648cc89990331e6638cc6998c33166628cc49988330e6618cc2998433066608cc0998032fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c))) else (if page < 26 then (if page < 25 then 0x33d667a8cf499e833ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0339e6738ce699cc33966728ce499c8338e6718ce299c433866708ce099c0337e66f8cde99bc337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac else 0x345668a8d149a28344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18342e6858d0a9a1434266848d089a10341e6838d069a0c34166828d049a08340e6818d029a0434066808d009a0033fe67f8cfe99fc33f667e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b8cf699ec) else (if page < 27 then 0x34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50349e6938d269a4c34966928d249a48348e6918d229a4434866908d209a40347e68f8d1e9a3c347668e8d1c9a38346e68d8d1a9a34346668c8d189a30345e68b8d169a2c else (if page < 28 then 0x35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98352e6a58d4a9a9435266a48d489a90351e6a38d469a8c35166a28d449a88350e6a18d429a8435066a08d409a8034fe69f8d3e9a7c34f669e8d3c9a7834ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c else 0x35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd35986b2cd651ac935906b1cd631ac535886b08d609ac0357e6af8d5e9abc35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aac)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d36186c2cd851b0936106c1cd831b0536086c0cd811b0136006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed else 0x36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4d36986d2cda51b4936906d1cda31b4536886d0cda11b4136806cfcd9f1b3d36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d) else (if page < 32 then 0x37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e3cdc71b8d37186e2cdc51b8937106e1cdc31b8537086e0cdc11b8137006dfcdbf1b7d36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d else (if page < 33 then 0x37da6fb0df59bea37d26f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd137a06f3cde71bcd37986f2cde51bc937906f1cde31bc537886f0cde11bc137806efcddf1bbd37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad else 0x385a70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a38327060e0b9c16382a7050e099c1238227040e079c0e381a7030e059c0a38127020e039c06380a7010e019c0238027000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee))) else (if page < 36 then (if page < 35 then 0x38da71b0e359c6a38d271a0e339c6638ca7190e319c6238c27180e2f9c5e38ba7170e2d9c5a38b27160e2b9c5638aa7150e299c5238a27140e279c4e389a7130e259c4a38927120e239c46388a7110e219c4238827100e1f9c3e387a70f0e1d9c3a387270e0e1b9c36386a70d0e199c32386270c0e179c2e else 0x395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7274e4e1c9b39347264e4c1c97392c7254e4a1c9339247244e481c8f391c7234e461c8b39127220e439c86390a7210e419c8239027200e3f9c7e38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e) else (if page < 37 then 0x39de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc339847304e601cbf397c72f4e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf else (if page < 38 then 0x3a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf0 else 0x3ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d503a9e7538ea69d4c3a967528ea49d483a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d30)))))) else (if page < 59 then (if page < 49 then (if page < 44 then (if page < 41 then (if page < 40 then 0x3b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d943b267648ec89d903b1e7638ec69d8c3b167628ec49d883b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d70 else 0x3be077bcef71ded3bd877acef51de93bd07798ef29de43bc67788ef09de03bbe7778eee9ddc3bb67768eec9dd83bae7758eea9dd43ba67748ee89dd03b9e7738ee69dcc3b967728ee49dc83b8e7718ee29dc43b867708ee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89db0) else (if page < 42 then 0x3c6078bcf171e2d3c5878acf151e293c50789cf131e253c48788cf111e213c40787cf0f1e1d3c38786cf0d1e193c30785cf0b1e153c28784cf091e113c20783cf071e0d3c18782cf051e093c10781cf031e053c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df53be877ccef91df1 else (if page < 43 then 0x3ce079bcf371e6d3cd879acf351e693cd0799cf331e653cc8798cf311e613cc0797cf2f1e5d3cb8796cf2d1e593cb0795cf2b1e553ca8794cf291e513ca0793cf271e4d3c98792cf251e493c90791cf231e453c88790cf211e413c8078fcf1f1e3d3c7878ecf1d1e393c7078dcf1b1e353c6878ccf191e31 else 0x3d627ac0f579eae3d5a7ab0f559eaa3d527aa0f539ea63d4a7a90f519ea23d427a80f4f9e9e3d3a7a70f4d9e9a3d327a60f4b9e963d287a4cf491e913d207a3cf471e8d3d187a2cf451e893d107a1cf431e853d087a0cf411e813d0079fcf3f1e7d3cf879ecf3d1e793cf079dcf3b1e753ce879ccf391e71))) else (if page < 46 then (if page < 45 then 0x3de27bc0f779eee3dda7bb0f759eea3dd27ba0f739ee63dca7b90f719ee23dc27b80f6f9ede3dba7b70f6d9eda3db27b60f6b9ed63daa7b50f699ed23da27b40f679ece3d9a7b30f659eca3d927b20f639ec63d8a7b10f619ec23d827b00f5f9ebe3d7a7af0f5d9eba3d727ae0f5b9eb63d6a7ad0f599eb2 else 0x3e667cc8f989f2f3e5c7cb4f961f2b3e547ca4f941f273e4c7c94f921f233e447c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f173e2c7c54f8a1f133e247c44f881f0f3e1c7c34f861f0b3e147c24f841f073e0c7c14f821f033e047c04f801eff3dfc7bf4f7e1efb3df47be4f7c1ef63dea7bd0f799ef2) else (if page < 47 then 0x3ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f683ece7d98fb29f643ec67d88fb09f603ebe7d78fae9f5c3eb67d68fac9f583eae7d58faa9f543ea67d48fa89f503e9e7d38fa69f4c3e967d28fa49f483e8e7d18fa29f443e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c9f383e6e7cd8f9a9f34 else (if page < 48 then 0x3f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa03f3e7e78fce9f9c3f367e68fcc9f983f2e7e58fca9f943f267e48fc89f903f1e7e38fc69f8c3f167e28fc49f883f0e7e18fc29f843f067e08fc09f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f74 else 0x3fe87fccff91ff03fde7fb8ff69fec3fd67fa8ff49fe83fce7f98ff29fe43fc67f88ff09fe03fbe7f78fee9fdc3fb67f68fec9fd83fae7f58fea9fd43fa67f48fe89fd03f9e7f38fe69fcc3f967f28fe49fc83f8e7f18fe29fc43f867f08fe09fc03f7e7ef8fde9fbc3f767ee8fdc9fb83f6e7ed8fda9fb4)))) else (if page < 54 then (if page < 51 then (if page < 50 then 0x406a80d1019a032406280c1017a02e405a80b1015a02a405280a1013a026404a8091011a0224042808100fa01e403a807100da01a4032806100ba016402a8051009a01240228041007a00e401a802d00520094010801d00320054008800d001200140007ffcfff1ffd3ff87fecffd1ff93ff07fdcffb1ff5 else 0x40ea81d1039a07240e281c1037a06e40da81b1035a06a40d281a1033a06640ca8191031a06240c2818102fa05e40ba817102da05a40b2816102ba05640aa8151029a05240a28141027a04e409a8131025a04a40928121023a046408a8111021a0424082810101fa03e407a80f101da03a407280e101ba036) else (if page < 52 then 0x416a82d1059a0b2416282c1057a0ae415a82b1055a0aa415282a1053a0a6414a8291051a0a24142828104fa09e413a827104da09a4132826104ba096412a8251049a09241228241047a08e411a8231045a08a41128221043a086410a8211041a0824102820103fa07e40fa81f103da07a40f281e103ba076 else (if page < 53 then 0x41ea83d1079a0f241e283c1077a0ee41da83b1075a0ea41d283a1073a0e641ca8391071a0e241c2838106fa0de41ba837106da0da41b2836106ba0d641aa8351069a0d241a28341067a0ce419a8331065a0ca41928321063a0c6418a8311061a0c24182830105fa0be417a82f105da0ba417282e105ba0b6 else 0x426a84d1099a132426284c1097a12e425a84b1095a12a425284a1093a126424a8491091a1224242848108fa11e423a847108da11a4232846108ba116422a8451089a11242228441087a10e421a8431085a10a42128421083a106420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f6))) else (if page < 56 then (if page < 55 then 0x42ea85d10b9a17242e285c10b7a16e42da85b10b5a16a42d285a10b3a16642ca85910b1a16242c285810afa15e42ba85710ada15a42b285610aba15642aa85510a9a15242a285410a7a14e429a85310a5a14a429285210a3a146428a85110a1a1424282850109fa13e427a84f109da13a427284e109ba136 else 0x436a86d10d9a1b2436286c10d7a1ae435a86b10d5a1aa435286a10d3a1a6434a86910d1a1a2434286810cfa19e433a86710cda19a433286610cba196432a86510c9a192432286410c7a18e431a86310c5a18a431286210c3a186430a86110c1a182430286010bfa17e42fa85f10bda17a42f285e10bba176) else (if page < 57 then 0x43ea87d10f9a1f243e287c10f7a1ee43da87b10f5a1ea43d287a10f3a1e643ca87910f1a1e243c287810efa1de43ba87710eda1da43b287610eba1d643aa87510e9a1d243a287410e7a1ce439a87310e5a1ca439287210e3a1c6438a87110e1a1c2438287010dfa1be437a86f10dda1ba437286e10dba1b6 else (if page < 58 then 0x446c88d511a2233446488c1117a22e445a88b1115a22a445288a1113a226444a8891111a2224442888110fa21e443a887110da21a4432886110ba216442a8851109a21244228841107a20e441a8831105a20a44128821103a206440a8811101a202440288010ffa1fe43fa87f10fda1fa43f287e10fba1f6 else 0x44ee89d913aa27444e689c9138a27044de89b9136a26c44d689a9134a26844ce8999132a26444c68989130a26044be897912ea25c44b6896912ca25844ae895912aa25444a68949128a250449e8939126a24c44968929124a248448e8915122224344848905120223f447c88f511e223b447488e511c2237))))) else (if page < 69 then (if page < 64 then (if page < 61 then (if page < 60 then 0x456e8ad915aa2b445668ac9158a2b0455e8ab9156a2ac45568aa9154a2a8454e8a99152a2a445468a89150a2a0453e8a7914ea29c45368a6914ca298452e8a5914aa29445268a49148a290451e8a39146a28c45168a29144a288450e8a19142a28445068a09140a28044fe89f913ea27c44f689e913ca278 else 0x45f08bdd17b22f545e88bcd17922f145e08bbd17722ed45d88bad17522e945d08b9d17322e545c88b8d17122e145c08b7d16f22dd45b88b6d16d22d945b08b5d16b22d545a88b4d168a2d0459e8b39166a2cc45968b29164a2c8458e8b19162a2c445868b09160a2c0457e8af915ea2bc45768ae915ca2b8) else (if page < 62 then 0x46708cdd19b233546688ccd199233146608cbd197232d46588cad195232946508c9d193232546488c8d191232146408c7d18f231d46388c6d18d231946308c5d18b231546288c4d189231146208c3d187230d46188c2d185230946108c1d183230546088c0d181230146008bfd17f22fd45f88bed17d22f9 else (if page < 63 then 0x46fa8df11bda37a46f28ddd1bb237546e88dcd1b9237146e08db91b6a36c46d68da91b4a36846ce8d991b2a36446c28d811afa35e46ba8d711ada35a46b28d611aba35646aa8d511a9a35246a28d411a7a34e469a8d311a5a34a46908d1d1a3234546888d0d1a1234146808cfd19f233d46788ced19d2339 else 0x47808efd1df23bd47788eed1dd23b947708edd1db23b547688ecd1d923b147608ebd1d723ad47588ead1d523a947508e9d1d323a547488e8d1d123a147408e7d1cf239d47388e6d1cd239947308e5d1cb239547288e4d1c9239147208e3d1c7238d47188e2d1c4a388470e8e191c2a38447068e051bfa37e))) else (if page < 66 then (if page < 65 then 0x48008ffd1ff23fd47f88fed1fd23f947f08fdd1fb23f547e88fcd1f923f147e08fbd1f723ed47d88fad1f523e947d08f9d1f323e547c88f8d1f123e147c08f7d1ef23dd47b88f6d1ed23d947b08f5d1eb23d547a88f4d1e923d147a08f3d1e723cd47988f2d1e523c947908f1d1e323c547888f0d1e123c1 else 0x4882910121fa43e487a90f121da43a487290e121ba436486a90d1219a432486290c1217a42e485a90b1215a42a485290a1213a426484a9091211a4224842908120fa41e483a907120da41a4832906120ba416482a9051209a41248229041207a40e481a902d20524094810901d20324054808900d2012401) else (if page < 67 then 0x49069209240a48048fe91f923ea47c48f691e923ca47848ee91d923aa47448e691c9238a47048de91b9236a46c48d691a9234a46848cc9195232246348c49185230245f48bc917522e245b48b4916522c245748aa9151229a45248a29141227a44e489a9131225a44a48929121223a446488a9111221a442 else (if page < 68 then 0x49869309260a4c0497e92f925ea4bc497692e925ca4b8496e92d925aa4b4496692c9258a4b0495e92b9256a4ac495692a9254a4a8494e9299252a4a449469289250a4a0493e927924ea49c4936926924ca498492e925924aa49449269249248a490491e9239246a48c49169229244a488490e9219242a484 else 0x4a069409280a50049fe93f927ea4fc49f693e927ca4f849ee93d927aa4f449e693c9278a4f049de93b9276a4ec49d693a9274a4e849ce9399272a4e449c69389270a4e049be937926ea4dc49b6936926ca4d849ae935926aa4d449a69349268a4d0499e9339266a4cc49969329264a4c8498e9319262a4c4)))) else (if page < 74 then (if page < 71 then (if page < 70 then 0x4a8695092a0a5404a7e94f929ea53c4a7694e929ca5384a6e94d929aa5344a6694c9298a5304a5e94b9296a52c4a5694a9294a5284a4e9499292a5244a469489290a5204a3e947928ea51c4a36946928ca5184a2e945928aa5144a269449288a5104a1e9439286a50c4a169429284a5084a0e9419282a504 else 0x4b0696092c0a5804afe95f92bea57c4af695e92bca5784aee95d92baa5744ae695c92b8a5704ade95b92b6a56c4ad695a92b4a5684ace95992b2a5644ac695892b0a5604abe95792aea55c4ab695692aca5584aae95592aaa5544aa695492a8a5504a9e95392a6a54c4a9695292a4a5484a8e95192a2a544) else (if page < 72 then 0x4b88970d2e125c14b8096fd2df25bd4b7896ed2dd25b94b6e96d92daa5b44b6696c92d8a5b04b5e96b92d6a5ac4b5696a92d4a5a84b4e96992d2a5a44b4696892d0a5a04b3e96792cea59c4b3696692cca5984b2e96592caa5944b2696492c8a5904b1e96392c6a58c4b1696292c4a5884b0e96192c2a584 else (if page < 73 then 0x4c08980d30126014c0097fd2ff25fd4bf897ed2fd25f94bf097dd2fb25f54be897cd2f925f14be097bd2f725ed4bd897ad2f525e94bd0979d2f325e54bc8978d2f125e14bc0977d2ef25dd4bb8976d2ed25d94bb0975d2eb25d54ba8974d2e925d14ba0973d2e725cd4b98972d2e525c94b90971d2e325c5 else 0x4c88990d32126414c8098fd31f263d4c7898ed31d26394c7098dd31b26354c6898cd31926314c6098bd317262d4c5898ad31526294c50989d31326254c48988d31126214c40987d30f261d4c38986d30d26194c30985d30b26154c28984d30926114c20983d307260d4c18982d30526094c10981d3032605))) else (if page < 76 then (if page < 75 then 0x4d089a0d34126814d0099fd33f267d4cf899ed33d26794cf099dd33b26754ce899cd33926714ce099bd337266d4cd899ad33526694cd0999d33326654cc8998d33126614cc0997d32f265d4cb8996d32d26594cb0995d32b26554ca8994d32926514ca0993d327264d4c98992d32526494c90991d3232645 else 0x4d889b0d36126c14d809afd35f26bd4d789aed35d26b94d709add35b26b54d689acd35926b14d609abd35726ad4d589aad35526a94d509a9d35326a54d489a8d35126a14d409a7d34f269d4d389a6d34d26994d309a5d34b26954d289a4d34926914d209a3d347268d4d189a2d34526894d109a1d3432685) else (if page < 77 then 0x5524b2a552b2a6c5a94b0095382c24594ab4893f82ea15734ae6167929b25cb4b521786af155c6c9cd137fa6f94df09bd537a26f34de49bc537726ed4dd69ba9374a6e84dce9b8d37126e04dbe9b7936ea6dc4db69b6536c26d74daa9b4d36926d14da09b3d36726cd4d989b2d36526c94d909b1d36326c5 else (if page < 78 then 0x5784aeed47f283e4fc4a9d9641ad315794b5ad40ead4e57e6b4ad6afa7e859d0b6654abaa71500eaf1d650aa5054dcb1494022c4e5b409e014702d1f5b1ab73d6dc2c3a5df0b8fd4beaefc537cba19493a9f857deb859402adca59c8bc1d72eaee451f4a0e1743abb75b2cbae5784ae4b50aca14d75f2982 else 0x56ecae4949f27835578a4d55682bac5356aa5d663aaaf52d4a5715cea8e8555ab6a9720ae244f2ab2053d4a77f4f76bb9d4cea773528ea8154fd290350a0a91d53daa93511c9fc948b281e598ab2354c9a9db58e8b0ed4c42e2f50e2bb95414aea9)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10085 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-10085)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 52, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5044) : wantedMask i=outRhs i := by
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
  · by_cases he39_59 : i<3776
    · by_cases he39_49 : i<3136
      · by_cases he39_44 : i<2816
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
            · by_cases he47_48 : i<3072
              · have h := outPg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := outPg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
      · by_cases he49_54 : i<3456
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
            · by_cases he52_53 : i<3392
              · have h := outPg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := outPg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
        · by_cases he54_56 : i<3584
          · by_cases he54_55 : i<3520
            · have h := outPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · have h := outPg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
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
    · by_cases he59_69 : i<4416
      · by_cases he59_64 : i<4096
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
      · by_cases he69_74 : i<4736
        · by_cases he69_71 : i<4544
          · by_cases he69_70 : i<4480
            · have h := outPg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
            · have h := outPg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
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
            · by_cases he77_78 : i<4992
              · have h := outPg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := outPg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2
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
