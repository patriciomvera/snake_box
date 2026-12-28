import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 49).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x3200c503100c303000bf02f80bc02e80b302c80af02b80ac029c0a602940a2028409a0254094024c0900228089022008701fc07c01d007101bc06c01a806901a00670190063017c05e0174059015c055014804f012c04a012404800c002f00b802b00a8024006c01a00640180058014 else (if page < 2 then 0x53c14d052c14a0514144050c142050414004fc13e04f413b04e813904e013704d413404c413004b812c04a412704981250490123048811b0460111043c10d043010b042810904201050410103040810103fc0fb03ac0ea03a00e703980e403700d603540d303480d003380cd03300cb else 0x8d823508d023308c423008ac210083820b080c20208041ff07f81fd07f01fb07e81f907e01f707d81f507d01f307c81f107c01ef07b81ed07b01eb07a81e507901e307801cb07281c9071c1c607101c307081c107001be06dc1b6064018f063818c062c189061818506101830600151)) else (if page < 5 then (if page < 4 then 0xae02b60ad42b40acc2b20ac42b00abc2ae0ab42ac0aac2aa0aa42a80a9c2a60a942a40a8c2a20a842a00a7c29e0a7429b0a682980a5c2940a4c28e09c427009bc26e09b426c09a826909a0264098c262098425f097825d096c25909602570954250093823d08f023b08e823908e0237 else 0xd983650d8c3620d7c35e0d483510d4034f0d3834d0d0033e0cf43290c9c3260c943240c543140c4c3060c143040c0c3010c002fd0bf02fb0be82f90bc82f00ba42e70b982e50b842db0b642d70b542d40b4c2d20b402ce0b342cc0b2c2c90b202c70b182c50b102c30b002bf0af02ba) else (if page < 6 then 0x114444d113044b1118445110c44010fc43d10ec43a10e4438108041f107841c106c418105c4160ff03fb0fe83f90fe03f70fd83f50fc83f10fc03cf0f2c3ca0f243c60f103bc0ee43b80edc3b60ecc3b20ec039d0e643950e5038b0e243880e1c3860dd036e0db436c0dac36a0da4368 else 0x135c4d513504cd13304cb13284c913104c312ec4ba12e04b712d84b512d04b312c84b012b84ac12ac4aa129c4a612884a1128049b12604971250493124048f123848d123048b12244881218485121048311f847d11f047b11e847911e047611d047311c8469117845b11684581150452))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x17385cd17205c216ec5b316b45ac16a45a81650590163058b1618585160458015fc57815b456c15a854d1518541150053f14f853d14f053b14e853914e0537148c521148051e1474518145c50f143050a1424508141c506141450413f44ee13b44ec13ac4ea13a44e8139c4e613904e2 else 0x1b646cc1af86bb1ae46b71ac46b01aac6a81a9c69d1a5468a1a246831a0468019f067419a06671994664198c662198465f197865d197065b19686591960657194c64b1928649192063e18c062a18a062718986251888621185460d182860017f45fa17e45f217b85ea17a45de17745d1) else (if page < 10 then 0x1ee87af1e787961e547941e447901e3c78e1e2c7891e207871e147821dd87731dc076f1da075f1d647551d3874c1d287491d0c73b1ce87381cc472a1ca47281c9c7261c947241c887211c8071f1c7871d1c7071b1c647181c5c7131c2c7091c207031bfc6fe1bbc6ec1ba46e81b946e0 else 0x235c8d4234c8ce232c8bb22e48b622ac899224488e222c88321c884620d082b209c824208c82220447fd1ff07fb1fe87f91fe07f71fd87f51fd07f31fc87f11fc07ef1fb87ec1fac7ea1f707db1f687d91f607d71f587d41f4c7d21f447d01f3c7ce1f347cc1f287c91f147bd1ef07bb)) else (if page < 13 then (if page < 12 then 0x28e0a3728d4a3128b0a2b28a8a27283ca0a2824a0728189fe27d09e327889e127809df27789db27509d026e49b0269499c266099625f097525cc97225c497025b096a25989582558954254094d24f492e24689172458911241c8fa23c48f023bc8ed23b08eb23a08e423848da23648d8 else 0x2b5cad52b4cad12b20ac02ae0a8f2a38a8d2a30a8b2a28a892a1ca862a14a832a00a7f29f8a7d29e4a7829dca7629d0a7329c8a7129c0a6f29b8a6c29aca6a29a0a652990a632988a612980a5f2978a5c296ca5a2960a512938a4d2930a4b2928a46290ca412900a3f28f4a3b28e8a39) else (if page < 14 then 0x3838e0c3828e063810e0037e8df637d0df237c0dee37acde9379cd9d366cd97364cd91363cd8d362cd89361cd85360cd8134d0d3234b8d2a34a0d263490d223480d1e3470d1a3460d11332ccc53304cbf32f4cbb32e4cb632d0cb232c0ca83280aed2bacae72b8cae12b7cadd2b6cad9 else 0x42a90a942990a54280ecf3b1cec53b0ceb33ac4ead3a9cea53a84e9d3a6ce993a5ce953a4ce913a3ce8d3a24e873a0ce7f39f4e7b39dce7139b4e6b39a4e67398ce5d3964e573954e533944e4d391ce433904e3f38f4e3638d0e3038b0e2a38a0e263890e223880e1c3868e163848e10)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x45f917d45f117b45d517045b916c45ad1624585160457915c45611544545150453d14d4525144450914044dd13544cd12a44a1126447511b4465111443d10c441910143fd0f643d50f443b90ea43a10e643810de43710d443450cf432d0c8431d0c543050be42f10b742d90b042bd0ad else 0x498d261496125349492504919243490923a48e5224488d221486521348492114821203480920148011fe47d91f247c11ee478d1e1477d1d5474d1d147251c747151bc46ed1ba46e51b846dd1af46ad1a946a11a746951a0467919d466d199465d193464118f463518b46251854609180) else (if page < 18 then 0x4dc536f4d993644d893584d5d3564d5134e4d2d3484d1933f4ced3394cc132c4ca93294c8931f4c793164c513094c213074bfd2fa4be12f64ba52e74b952d94b612d74b512cb4b212c64b112c34ae52b64ad12b24a9d2a44a8d2a24a692984a5d2964a352874a1528349d927449c9266 else 0x527149b5269498525d496523548851f547b51e947951e144c512d449511943b50e143750d943550c943050b942d50b142b50a942950a14275099421508141a5055414504d412500d40250013ba4ed93b14ebd3ac4ead3a84e913a24e7139a4e5d3934e4538a4e213824dfd37d4ded373)) else (if page < 21 then (if page < 20 then 0x54bd52d54ad52a54a5527549952554915235489521548151f5469519545d5165455514544d512543d50b54094fd53f14fb53e94f953e14f753d94f553d14f353c94f153ad4e553594c8531d4c352f14bb52e94b952e14b752d94b552d14b352c54b052a54a652914a352894a0527949d else 0x5b756cb5af96bd5ad96b45ac96ac5a9569f5a756965a456905a3967a59d9668598165c596d63858c9623584d60758055f657c95f057bd5e9578d5df57655d156fd5b656d55955635589561d57b55c556c55ad56a55a155d557154f553954d553154a552554554f953c54e553754d5533) else (if page < 22 then 0x618d862618185d6161857614d84660dd83260b582c60a9826607980d60257fa5fd57ea5f8d7d65f4d7cb5f257b75ed97b45e9d7935e4578c5e297845e0977f5de97785dd97675d8975b5d697545d4174c5cf573a5cb172b5ca17255c7971d5c5d7165c4970a5c197055c116fe5bf16df else 0x6a6da9a6995a646971a5b6909a3f68d5a3368c1a2068299fb67e59ea679d9e666e59aa665d98a660197065b595c656d958653194b64c993164c192f649d922647991d645d915644d9106421906641590364098f363a58db63398b962d18b262a5885620987461bd86e61a58686195864))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x6eedbab6ea9ba86e91ba16e81b9f6e75b9a6de9b776dd5b706db9b6d6db1b676d81b5f6d79b5c6d59b526d2db3f6cf9b3c6cedb3a6ce5b336cc9b316cc1b2f6cb9b2d6ca9b286c9db266c95b226c7db1e6c41b0f6c31b066c05af56bc5aee6b8dae06b75ad56b39ac96ac1aa56a89aa1 else 0x7411ced7375cd172cdc997261c907221c757159c547139c49711dc44710dc2d70b1c297085c1c7059c15704dc12703dc0e7035c0c702dc0a7021c077019c046ffdbfd6fd1bf36fc9bf16fb1bea6f99be56f85bde6f6dbd76f59bd56f35bcc6f2dbc96f21bc66f15bc46f05bbe6ef5bbc) else (if page < 26 then 0x7cf1f3a7cbdf267c89f177c41f067c11f037bf5ef57bd1eeb7b55ebe7aedeb77ab5ea07a75e9479c1e6f79b1e6a79a5e417879e107829e0877d1dea77a1de576f1db876dddb27691da37675d967649d9075f5d6b755dd55751dd46750dd427505d4074edd3a74ddd2a7485d1c7461d0b else 0x87aa1e487761d3871a1bc86be1ad86aa1a6862a17f85ae15b855214184de131847611884260e183820d983620d7835a0d583360cb83220c5827207981b2064818a060813604b80ce0168051fe77f85fdc7ef5fb07e61f907e29f7b7dd1f6b7da9f5e7d75f507d31f477d19f457d09f3e)) else (if page < 29 then (if page < 28 then 0x8dc63708db636c8da63668d923618d4234b8d2a33f8cda31e8c3a30d8c2e2ee8bb62e88b962e38b8a2e18b7e2de8b762d48b4e2d28b3a2cc8b222c18ad22b28ab22aa8aa62a08a722998a622968a462908a02271891223988e223688d223388c623088be22a887e21c884a20b881e1f0 else 0x931649a924248091aa469919e45d914a45190a241b905e413903a408901a40490023fd8ff23f98fde3f18fb63eb8faa3e38f5e3cb8f0a3c18efa3bb8ee63b68ebe3a88e963988e5e3918e3a3898e223878e163838e0a3818e0237f8dfa37d8df237b8dea3798de23778dda3758dce372) else (if page < 30 then 0x9c5a7119c3e70d9c3270a9c267089c167049c0e7009bfe6fc9bee6f89bda6f49bca6f09bbe6ed9ba26e79b9a6e49b8a6e09b666d59aa669099e6663997a62d988a615984e5f997de5ef975a5c997165c397065bf96ae5a19666597964e58895fa568956654c952e54894b2521941e4e0 else 0x9f567c19dc276f9dba76d9db276b9daa7699d9e7669d8e7629d8675f9d7a75d9d7275b9d6a7599d5e7569d527519d4274f9d3a74c9d2e74a9d227469d127439d0673e9cee7399cd67349cce7319cbe72c9caa7289c8671f9c7671a9c66718)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<1974 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 54, refAt (1920+i.val)<10198 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<1974) : refAt i<10198 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5144, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<1974) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5144, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 132224246952828629 277784640135437854 94372846290410081 66080247373437874) (.w4 132367149061048158 97884986946030578 260721589572929422 165159546530370934)) (.seq (.w4 277926537260371630 128394636245539585 182328867256206058 126034228389158534) (.w4 132651952784999850 224831447020539574 169244442771131002 132368764061028962))) (.seq (.seq (.w4 97884986946030262 193308332650727310 201469187224309486 53837129682848874) (.w4 271275544183246374 113369185955549914 8936862922742015 203409250739494538)) (.seq (.w4 38779120149529254 3315725742702794 165864174511398362 266347339700048486) (.w4 1338533000315086 352137973137422 42015214934885782 114491456504791046)))) (.seq (.seq (.seq (.w4 7147579501118722 3308471542947465 24144075154330502 168533359411007114) (.w4 7249262707020406 50313654234710026 165297689800934802 174589911786001002)) (.seq (.w4 277753840786408954 56366212590406982 265219816189920898 201474186526400218) (.w4 45111405404818538 276763765059292846 276202485853654446 168253121416568535))) (.seq (.seq (.w4 169245276059016918 123220999119245910 38352946888285894 218361087510777462) (.w4 276624681004240522 180077320806276426 170370866530682262 48765541862937706)) (.seq (.w4 259169362598366378 132368759769076342 67767392070862718 67907914839295874) (.seq (.w4 174588958326068126 275497522598579362 271275543968681142 131809138415836842) (.w4 111822083002142126 129374215150968050 23861895802979406 117594583330527350)))))) (.seq (.seq (.seq (.seq (.w4 48912666070286430 79314016568416510 176697997605407170 127441268312053110) (.w4 266354142869134998 211941658002670 50454404660004242 223281560726865598)) (.seq (.w4 196541429349156038 123219693550767286 260719609717399238 271275543968682582) (.w4 165438195470769834 84943455035036358 80158415689942942 68331153772840822))) (.seq (.seq (.w4 117594617738626962 110555179249762398 201474195250814426 45114772535051770) (.w4 168255371990732462 123220711324452006 260720236852616902 111821833758642906)) (.seq (.w4 270259604952257226 276623529851946034 266354104229627246 277186243682442970) (.w4 165163399116035678 271275543968685738 71709698723384502 110552752439101538)))) (.seq (.seq (.seq (.w4 130956969733332482 276627146401584938 58336524346656446 70375187087370) (.w4 50033708313150870 277894299022202322 165723454280110810 67626431252205234)) (.seq (.w4 176697989015210718 111822082869237110 127439438684560626 132224246953483926) (.w4 277186243816922654 34700111344017082 218498655200545926 259595801340090490))) (.seq (.seq (.w4 130256494861289462 113224436845582098 24144075154328646 75932932446162570) (.w4 68330732866570118 275497522598578066 277186243812331182 267893832727994042)) (.seq (.w4 96903685837102794 67205103542404990 68049562892830578 134480569425659786) (.seq (.w4 113650566391994762 165163399116035678 259630646598894758 240172331414389261) (.w4 207802490176475882 165578318725447774 75931914538783338 67204377693194118))))))) (.seq (.seq (.seq (.seq (.seq (.w4 67907914839295858 111821833878705054 127439438684557038 111120525729144470) (.w4 89300030413773483 23855745274285326 67204596796820602 68189398409480050)) (.seq (.w4 111821833878705054 271275544080486126 270289801911244923 259598730563098746) (.w4 774105596363402 194153822927789502 276761548709370250 165301345029655982))) (.seq (.seq (.w4 67063464138313394 97884978355833538 193308332650727310 111822082849967854) (.w4 275497522702261490 77057362504162986 127437900935531950 49050774119751318)) (.seq (.w4 266354151614383338 42011504183676062 211125560607946 113786940108767882) (.w4 165163399116035678 114498354294228474 276205599569937666 247460127695904442)))) (.seq (.seq (.seq (.w4 132649001976267622 108441531244940982 88315709793963234 249461173222574614) (.w4 121394293722383434 78041310377217350 124767629679724686 112379612470510258)) (.seq (.w4 276479455171775634 165864174571429562 67626431271342694 96899841707936194) (.w4 193308332650203006 111822082849967854 127439438684560626 132224246953483926))) (.seq (.seq (.w4 56760839564369438 34692866925726922 46936899444344494 276519132217019602) (.w4 52708880291929573 34974324598574658 187955854186450062 58057716749897398)) (.seq (.w4 58619030234662438 51863394451523174 119564590224311450 129410446338887034) (.seq (.w4 36944731116605046 21752190438671410 168960416547017418 67063464202539710) (.w4 174588958326068126 165163399116035678 277183859959465466 276904768645300910)))))) (.seq (.seq (.seq (.seq (.w4 127446224836824714 276944471383809686 22877970084076989 276764267380154046) (.w4 169240323745193642 223956958545120942 201469754120801302 96903685897260714)) (.seq (.w4 96760495788066686 260721589572142966 165159546530370934 130255605883639183) (.w4 107594963080780722 193308332650465158 260719609717395182 132090540338647638))) (.seq (.seq (.w4 181734118610246658 267755466215855894 31036067308178758 223984947558417246) (.w4 132651007880138202 241301474088783358 230604952461185694 165301344877353354)) (.seq (.w4 132368665276650182 103796365185321238 67205103542667142 193310896847521650) (.w4 113791299604647018 22166156601658518 56507744451235006 252272684485115926)))) (.seq (.seq (.seq (.w4 132231277827006122 273812395600485918 97884986946030578 260721589572929422) (.w4 165159546530370934 40463833990075631 115898475104634686 58759488401247382)) (.seq (.w4 41025675788486482 40575620144103426 107174846630792334 249460490457388814) (.w4 99156911577046334 169101257080636890 107597071998587586 68049562832537478))) (.seq (.seq (.w4 134480569425659786 260719609717396322 62137222564613802 183311255040230542) (.w4 56507744451235006 252272684485115926 132231277827006122 167833477258747422)) (.seq (.w4 42015180667556470 240912547526279174 173604985620993417 129378230855997862) (.seq (.w4 108300390073303890 240314555013994610 255090148763307638 67203385530587998) (.w4 107596977476405106 201469187124692870 127445494457109654 90414742))))))))
def a0 : List (Nat × Nat) := [(1597,2854842513639829196868281420558176026511884422),(1954,209534760075026989518007689514683830683611052065849360),(1964,281390586687295315974873389877756464932987148616048665),(1962,900773257090236451),(1379,626468389566022242880648183843),(1591,626469598344083234794966081571),(1902,6146065324610748353112610500272160),(1339,626472017745604830888754921507),(1871,15217202677982099540039590511900755331718849940959294111735840),(1711,6146065324612371671095796079812640),(1232,27120108052294002710149260408586571767929139027959705982337068),(689,26454733696391630279374165420940692457838198459280060479394727488908807302341395944894516411704279044)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 126038699462037165 132368789908559630 68049563026788010 193310896847521674) (.w4 97078722862451818 238061505301513901 224833826385890310 97041953556595750)) (.seq (.w4 169101257189431054 68049562892833474 134480569425659786 111822082849968994) (.w4 61293072529825010 22166156601656966 252272684515396798 168396427212168874))) (.seq (.seq (.w4 267758146256442018 22306898385900118 53839440342356670 275497522801086126) (.w4 267788953901008454 267758962202320189 169242423993768638 201471042644808386)) (.seq (.w4 53837129682848874 276205019648691350 271275544183246374 41025675788486214) (.w4 55493106715000834 64810848249388398 115898475039098678 267788992660571642)))) (.seq (.seq (.seq (.w4 99292675520140901 35117922615365118 101544389245862890 67205150787307398) (.w4 193310896847521650 132087173090839658 186379658217724930 263398127449474074)) (.seq (.w4 115764755579868942 97886962725360330 260721589572929422 174588958250177910) (.w4 276205019648691882 56507998059302438 776068432856518 22166156601655946))) (.seq (.seq (.w4 45391428602629286 166286464363074266 271275544151000318 22306898385900118) (.w4 207665024454202046 40610378325494778 67907914839299438 111821833878705054)) (.seq (.w4 24139939002912494 172762316312908506 107883645233204178 52679362041941214) (.seq (.w4 265084803887729854 64951585739446054 113090927984706610 167837626162552014) (.w4 174867701646299766 58759913618741950 53130298134824390 211129854919850)))))) (.seq (.seq (.seq (.seq (.w4 169237510520898166 106894161979839174 67626431281695622 176697989015210718) (.w4 201469187186955638 53837129682848874 252272684569398954 132231277827006122)) (.seq (.w4 56226337293049374 132648611282229602 183740872233914018 111255228825670658) (.w4 75652741623256646 100277816445044834 123219259732594294 175151259594589210))) (.seq (.seq (.w4 175851596929766270 169237493571456070 75931914538783338 96899824527543282) (.w4 193308332650203006 201469187224309486 53837129682848874 276205019648691882)) (.seq (.w4 271275544183246374 207835458362444579 39759468062906945 115758480557806282) (.w4 42015180573053602 28081077262455486 165299940530263778 67767417932288622)))) (.seq (.seq (.seq (.w4 193310896847521666 174589894574148714 28922247494828246 119559556543086606) (.w4 3448474380305207 111253261817152310 62983472976698618 113791419896108210)) (.seq (.w4 44686048811093142 58759488399933458 111675873467368590 166286464280501954) (.w4 168815298034730154 131805839916207326 22869865532692242 53839788047272738))) (.seq (.seq (.w4 271275544183246374 97891352147463858 260721589572929422 165159546530370934) (.w4 123216145760289995 69175505832974938 33569810243456630 43143305150530538)) (.seq (.w4 183312268862361086 176697980425013334 134478082655067378 131804066024329814) (.seq (.w4 56512443201820230 53832825904103446 218457321705134 276205019719598714) (.w4 43176552716504614 187540685447433689 9079674731564358 263398174728587010))))))) (.seq (.seq (.seq (.seq (.seq (.w4 43139516999208206 165581192149014086 67767276167303782 67907914839295874) (.w4 111821833878705054 113368077859622638 22729123698116374 22166156601655838)) (.seq (.w4 131805839830620862 207803976217203378 24137177185846854 127439438787976194) (.w4 165163721257590422 100276141205685418 18510786326926014 9081216748297482))) (.seq (.seq (.w4 64952457616104698 45393176608836878 55526533399776422 67767276198367842) (.w4 193310896847521666 132087173090839658 22729123698117782 71620744906578)) (.seq (.w4 207802924017844854 100276158386079302 271275543976805038 252278285333496882) (.w4 19113521561411242 165443297982087665 165160517245537382 18231484656751294)))) (.seq (.seq (.seq (.w4 69175505832935943 227650964116147578 112099387353402798 169244795018878318) (.w4 67626431251419742 111821833878705054 2607103253745390 18085147368294166)) (.seq (.w4 58759488399933458 22166156601657170 131804190679698534 274230971087786658) (.w4 166286477318626226 168815298034730154 22869865532692242 127439438553221922))) (.seq (.seq (.w4 132231299418103446 165160508653379102 99297540441080350 35117922615365118) (.w4 119557078358361066 176697980425013334 134478082655067378 240875619499709014)) (.seq (.w4 775780808855202 252272684557206154 275497522598583978 263355608379362990) (.seq (.w4 40888000701863710 16959144386694414 207665776933011998 132369949440152282) (.w4 176697989015210718 134478082655067378 113368077747163734 127446224814015150)))))) (.seq (.seq (.seq (.seq (.w4 56514380247277206 71620748443670 207696408828904054 208261480465766049) (.w4 126032523415591993 211605168269105134 101544389336702514 68049562832537478)) (.seq (.w4 193310896847521674 132227910579194986 275497522654420510 111675894942860870) (.w4 15555252722928910 252272444058700554 207662212168358590 128396075107421866))) (.seq (.seq (.w4 93100685627432538 9081272661511310 21048683617386958 100282811310473222) (.w4 261103503563755194 165581501212204710 276205019648692842 271275544183246374)) (.seq (.w4 42010782374101770 240875619397468166 276092044917803810 168399648303943233) (.w4 165581677441782454 67767392165368430 193310896847521666 27378481754475626)))) (.seq (.seq (.seq (.w4 195977117070623914 212448356228989022 230604299629167090 169240298147611902) (.w4 165864290583907434 24138122183905894 275497522805677058 1477926416486062)) (.seq (.w4 56506795212472834 240875619397992470 9083905346702114 219406513897971) (.w4 100282811393704570 132648117177748806 17530246296573710 73398574349126750))) (.seq (.seq (.w4 74809248618975978 237355953965567486 113083794064874182 169804923080875570) (.w4 99431570369221238 75087489611533406 97884986946030406 260721589572929422)) (.seq (.w4 165159546530370934 27381870593380010 111675877762466986 207662212168358590) (.seq (.w4 202418728103644486 68612203553163670 129412039816579062 112802009625592686) (.w4 180360591241577610 98029100384587446 132366633796573210 202214214))))))))
def a1 : List (Nat × Nat) := [(1945,1718905603919595900850478796278778533251034786086185984837957952028796),(1711,91583510109941831649484832),(712,1360197043930857507),(1476,7464520983145773021101755009081392),(129,79792978235111515399200774),(1475,7379274158960902996003),(1479,653419576927856584799548552319538061000849),(64,7379274133671665491993),(706,7379404764999364182051),(1542,168708178586595113289929270683271515449726685747413512186731132119808660549788693335114771040712993429956922060333080)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 72974451507140633 67063464143030502 96899841707936194 68049562832275326) (.w4 134480569425659786 260719609717394594 24139938972111446 271275544183246374)) (.seq (.w4 111675873467368590 9081216767037114 117586637639582042 240875245827588566) (.w4 96941374212999970 84374218170637949 212450074229015690 44973957833758094))) (.seq (.seq (.w4 117589128728614542 15270522156551598 9081216666242426 132370958828113594) (.w4 80152063413259142 68331153772840822 193310896847521682 113791299604647018)) (.seq (.w4 252272684569396730 132231277827006122 22306898366373406 41025675788486214) (.w4 240910455877074946 111819402898642317 132647120842855002 271275544151000930)))) (.seq (.seq (.seq (.w4 26219378661202946 106752569755372686 168538281449034542 99155313910160998) (.w4 249464218356617846 66781959130255030 42017491218663266 100276141205685002)) (.seq (.w4 275502062451891202 166004920650110558 103797159812993726 97884986946030578) (.w4 260721589572929422 165159546530370934 28045418362244782 71242809415078))) (.seq (.seq (.w4 104505923903357522 107455565693258958 236093542893819466 66221019330317082) (.w4 165723548801238894 107596908766105266 68331153773365126 67907914839295890)) (.seq (.w4 178108722752458414 131949089872878282 67063464138312866 111821833878705054) (.w4 116043266950631150 775607930555534 261138879962225946 2189628059356590))))) (.seq (.seq (.seq (.seq (.w4 126034125458965970 66083073424563122 201473413431493918 165581196447124622) (.w4 67768384245142122 166148883676071810 177404811827550922 131949089872876314)) (.seq (.w4 67063464138312866 111821833878705054 50563485119745774 261144660988069282) (.w4 121387683583827410 211042686430547454 130964279578266650 106895184179043330))) (.seq (.seq (.w4 271275543989651334 170647737466163826 252134678734902194 67205103585660582) (.w4 193310896847521650 116043099418332266 92957912189671635 27658621082207830)) (.seq (.w4 16818655998183018 267471615947374606 169237480454816346 166145756971340386) (.w4 177404816122518218 131949089872876314 67063464138312866 111821833878705054)))) (.seq (.seq (.seq (.w4 223565041606790894 33003908513894070 249464879693496342 251287298751794390) (.w4 166007622191614938 67768362794029674 68189398409480066 241296496170306270)) (.seq (.w4 113790286101941406 176697963244620478 134478082655067378 201504874052784726) (.w4 123219259754351941 10063509982088666 31878280248499586 251709021576561822))) (.seq (.seq (.w4 16819596756452386 106049401980001202 93101003275439094 130256464867825246) (.w4 273244631899507554 165864290584561238 67626431276582890 177404811972382382)) (.seq (.w4 131949089872876314 67063464138312866 111821833878705054 113367588224569070) (.seq (.w4 174692150227441874 775359769941354 31737302234759182 130260428919999702) (.w4 166004912135146338 106894161979970154 115763947956668294 177404811877358446))))))) (.seq (.seq (.seq (.seq (.seq (.w4 131949089872876314 67063464138312866 111821833878705054 106088494831177454) (.w4 130255940679173001 123219375665776718 111675688799372182 273242471693615106)) (.seq (.w4 253260398325205958 132368669571745366 170787005914089558 113650772609667826) (.w4 96760495848233982 260721589572142966 165159546530370934 57108279820094690))) (.seq (.seq (.w4 113930757160766273 114638297264489526 112804294747032474 257480465492020830) (.w4 774071270966422 24982504078377562 67768199579377238 271275544024385410)) (.seq (.w4 131949089872878282 67063464138312866 111821833878705054 113368090735742702) (.w4 187254424880647850 112243767002600890 251294561658673670 91693602668481498)))) (.seq (.seq (.seq (.w4 211043008570919746 132085455194626614 106892650202334806 101825636619979590) (.w4 68331243999398822 178108722752456594 247071118398921418 68049562892833482)) (.seq (.w4 172056993479591818 113790286101941406 176697963244620478 134478082655067378) (.w4 223600728444310102 207103436873996621 47539242954199754 17383349766262029))) (.seq (.seq (.w4 71895649291366 33428681986084218 102531235499672462 75087489608258962) (.w4 241296487580109790 170790107047464154 113650772609667826 176697963244620478)) (.seq (.w4 134478082655067378 45536190417801814 113790286101941930 123182229618626222) (.seq (.w4 75086858109130754 260721589572667270 165159546530370934 226525382132799491) (.w4 117586371245836438 176560558752339018 167548042164240394 50174450242227266)))))) (.seq (.seq (.seq (.seq (.w4 216251309192577598 34974320392080762 126031183227716530 249461194619291222) (.w4 108863735141830314 116044881809841182 165301430836073206 75087489608782434)) (.seq (.w4 67205103542667142 193310896847521650 132227910579194986 252136280703311390) (.w4 116077287338741414 252135056564362837 65344202704228006 107738436661216758))) (.seq (.seq (.w4 91696961447463146 208506293615922290 67770261151489462 241302702457816962) (.w4 67063464138312862 115761624441623454 191478620845444790 114074690175703510)) (.seq (.w4 111823891033299182 252136255007690418 168960519574720166 79024956677981783) (.w4 112804904509966558 166001111155672194 67063464122847846 68189398409485426)))) (.seq (.seq (.seq (.w4 172619569737175966 227929750644659522 111823891134352554 252136255007690418) (.w4 168960519574720166 104505398961736854 123222077099150126 37226197514394546)) (.seq (.w4 67768384268862486 68189398409480066 176697989015210718 134478082655067378) (.w4 254810658114179670 199749496221011622 107742293541850326 113083592184106362))) (.seq (.seq (.w4 130260321749638258 61996862966400598 50595129211814702 66928834196211086) (.w4 67205103585532618 165159546590791538 191478616513252570 116044911875529038)) (.seq (.w4 193306979776929010 45533733748806234 132226342913776638 50737407581462046) (.seq (.w4 48069821829284446 92538744849891390 109008273680042562 165864183118106250) (.w4 67205103585532618 165159546590791538 227930205855092406 66959401494711466))))))))
def a2 : List (Nat × Nat) := [(808,109956464967715),(1431,23386847562825173015278843003465250398017147076643),(337,58490575391238553412801270843059757088),(1536,42041156015176081075316820814892130337),(824,9335110957168681615395),(1588,90676815943385394612297757),(1820,3568541220783857458287631157392778224122224672),(1819,626472922889695354160429883427),(475,6985382926503637057053166238852086311765093474232339198684610350494777350)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 132367020392515437 168960519622694262 113790286101939470 237742845787573934) (.w4 119558616002267762 15411255448112558 130256250119455194 92396937887815622)) (.seq (.w4 82826956198713802 79307638483126522 241299859129829270 67205103714503838) (.w4 165159546590791538 116043902612606646 132367080402132210 66924083873650038))) (.seq (.seq (.w4 10774077963012635 28078007247897498 128426907452113838 232998563526938230) (.w4 100418433536826806 123219259613318470 16114972860809706 66924083854249610)) (.seq (.w4 165723454311436910 241296487580108910 67063464138312862 172478832248820638) (.w4 176562281048511274 116044911875529038 193306979776929010 113790286101942874)))) (.seq (.seq (.seq (.w4 65902372410430154 31742189907543202 115619065883204718 232293626240896142) (.w4 233416446686469042 227926404771421186 224552506080170790 165301344894913762)) (.seq (.w4 132368764060897902 132224934104730590 252134678799392286 67205103585660582) (.w4 193310896847521650 115761624441621610 123223206684691683 254949664579191254))) (.seq (.seq (.w4 64817432483269826 41025856430871914 70375206356818 32300243567968278) (.w4 101544273279779754 98307199411096266 67205103585532618 232712969770698610)) (.seq (.w4 176139024844264338 113369203132406094 115483387868153706 233420737358793954) (.seq (.w4 131946560266115950 165159546549505186 256253681303358570 123221746373040181) (.w4 117586676194282874 111681353939884506 101544213189691370 98307199411095662)))))) (.seq (.seq (.seq (.seq (.w4 260721589572142966 165159546530370934 113790286101941406 30337279325081258) (.w4 126038759620805318 252134914884569682 66783470941179558 93000574103391458)) (.seq (.w4 4292671639322773 41026238428545038 25545252150117506 10066490891242766) (.w4 179516149017283154 111259420645069790 256213566095690966 170225039537017778))) (.seq (.seq (.w4 71288599625011822 97182244428516318 98308088469194630 260721589572142966) (.w4 165159546530370934 112945865339767966 198514035051007094 252136255039935374)) (.seq (.w4 113791415601139366 271275543988866198 5248530674420946 117586281085206582) (.w4 192601385269526694 41310213076221966 188378367271044238 165864178915414618)))) (.seq (.seq (.seq (.w4 260721589572142966 165159546530370934 252134678827306670 254808648008928406) (.w4 117558807316467366 15270522259969378 260721589572142966 165159546530370934)) (.seq (.w4 113790286101941406 69737880283550687 24984492745627034 178955535536423638) (.w4 210479079361415762 67626431276059614 111821833878705054 113367579634634478))) (.seq (.seq (.w4 271275544034740074 131949171467686682 776067500444834 31743916484400490) (.w4 193450100975668138 169243785631701230 165864196094626922 132371564405134018)) (.seq (.w4 66783410828549118 132090411494083810 56225929231699082 167977934210925474) (.seq (.w4 257731584781784586 249460958549183358 132367063134045214 101684899131624434) (.w4 68049562833061782 193310896847521674 177967594294676586 113790286104433606))))))) (.seq (.seq (.seq (.seq (.seq (.w4 112384770888080543 82545906431756114 182753566422401030 193444684944443630) (.w4 111255220104665326 132368669571745894 75930973863741526 260721589572667270)) (.seq (.w4 165159546530370934 112949529091706542 100138126958726262 131949171436488830) (.w4 775363125808290 195420228163540350 165723458572852854 132226411572563106))) (.seq (.seq (.w4 103378536999132702 95357300040992802 111537515462068162 67626431252205234) (.w4 111821833878705054 131949171525226222 31036263772163234 172621485361010342)) (.seq (.w4 169243682545929386 241298463359308378 113790286101941406 176697963244620478) (.w4 134478082655067378 271275543988867670 25545252153235295 110414884063611974)))) (.seq (.seq (.seq (.w4 111678283038001318 177406766130206338 172059119425753930 263257845096191838) (.w4 70542743635638 254953573092890158 128426662626266106 33144698798280190)) (.seq (.w4 257766768079471538 165301344876698698 73819104130699966 166142668798364362) (.w4 131949089872878282 67063464138312866 111821833878705054 66783470989020910))) (.seq (.seq (.w4 132090411494083810 105345229321049611 15276651178265523 30330189351029862) (.w4 24981550695251982 126037243483064870 99856261088742350 67626431252204510)) (.seq (.w4 116040097216531674 267616038769594030 96764717784046282 134480062517413750) (.seq (.w4 113790285965234774 111821833878703794 493841819667383 128423604540080990) (.w4 91414459992182270 258328910579042862 66783397928573166 121394362379078882)))))) (.seq (.seq (.seq (.seq (.w4 252134678799392182 176697963244620478 131944610269957870 193310896806235298) (.w4 37795777788218474 126034310147408582 98733281676827114 198514202402560878)) (.seq (.w4 67768362794029770 252134678799386498 67205103585660582 193310896847521650) (.w4 66784978493967466 132090411494083810 91445336494478859 232009028849573001))) (.seq (.seq (.w4 107601422777649946 68331243967678342 193310896847521682 177967594294676586) (.w4 91412886806434758 113790286119767726 195977199506594243 34978928982688890)) (.seq (.w4 48485222335845342 233560224960158770 41312472412787366 5981388397545030) (.w4 61996862968889710 492587691737390 21040256657195030 20900167728300634)))) (.seq (.seq (.seq (.w4 165297578087088702 165864290584040034 115764278760901790 212165266303683734) (.w4 176697963244620478 126031183332708078 107883563496967010 191478629435641462)) (.seq (.w4 193310896867840806 116041583292648554 6020567149907622 178948783745209609) (.w4 113790286101942882 132226716476312726 194992207978405406 14707198569026990))) (.seq (.seq (.w4 111253600892157954 77900469764557890 37934536398277170 69741926027824306) (.w4 112238329609000346 165581630142749122 75088606300279390 67626431271996230)) (.seq (.w4 114774963016502482 173042018423216014 113650935812264750 67063464138316798) (.seq (.w4 24985944452436894 172479635377950206 132367080402132210 132228928465343862) (.w4 111681760991354398 253684646476057170 253722184425079690 0))))))))
def a3 : List (Nat × Nat) := [(824,1139520664941166627),(660,42040892316587233152106674379186003996),(1271,564568667370508652638546173981),(1831,626465669334777666385381646371),(748,626473528902739716693168373898),(1410,76473265854600793073131555),(649,34397303847156771223158344925829259299),(1648,495228608710243825937851744291),(1346,310374907226185140230982365838324862836765),(1507,76471937220639930129530915),(1802,8014461547758136360194335277268930514019243032100953457915035839925008497076229922844)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 70383806651433 273245538070626906 112949700668757258 102531106433341326) (.w4 172477294703612850 165864196063696394 67626431251418802 176697963244620478)) (.seq (.w4 134478082655067378 131949089872876118 116040097218759842 130223420478525102) (.w4 174732981440809554 42295375604157818 70860534120926 168960399229132210))) (.seq (.seq (.w4 67767417862295218 193310896847521666 252136250657934442 116040097216925350) (.w4 113088630197522094 269449951090350819 37228551051608926 130258693831593538)) (.seq (.w4 91692966978718286 253260561527152214 165299717194976294 67626431284055730) (.w4 111821833878705054 115478577535454958 114493488039791766 131949089951909134)))) (.seq (.seq (.seq (.w4 81741575034965154 69879970534202077 40325050778190702 33433015606512510) (.w4 67626431258631242 111821833878705054 113790286020939502 271275543988866198)) (.seq (.w4 30337147280070239 257480465574726790 260721589572142966 165159546530370934) (.w4 113790286101941406 271275543988866198 29914934815921915 176697963244620934))) (.seq (.seq (.w4 134478082655067378 131949089872876118 241720395507010722 257058162829757990) (.w4 67768384268865118 68189398412232578 111821833878705054 178108722653630190)) (.seq (.w4 18619910621040294 269303870586160554 128425794987825878 130255343836791770) (.seq (.w4 774655372629598 165578168343403506 113647568461435494 66783397928311806) (.w4 198518505997798626 178105784974513998 97885004126423882 260721589572929422)))))) (.seq (.seq (.seq (.seq (.w4 165159546530370934 132367080402129858 254949200944857647 19636584271514198) (.w4 96764717784046282 209913496555030390 101688270693931954 68049562833061782)) (.seq (.w4 193310896847521674 177967594294676586 19672103520374438 130256464718796677) (.w4 67767864485544918 81705725015295874 68189398409483206 176697989015210718))) (.seq (.seq (.w4 134478082655067378 113790286032867926 94822482044718770 130255618723748937) (.w4 216246911211343174 111675688799896042 75930767882657202 260721589572667270)) (.seq (.w4 165159546530370934 66783410828549118 198518505997798626 94822482003434418) (.w4 251576599114220113 131949089872217010 42827059277270178 263110003823411222)))) (.seq (.seq (.seq (.w4 29914746896188542 241724313625630722 177404889117429342 102675743889365830) (.w4 113652885631338374 67063464138316798 116040097218497754 209916022185987758)) (.seq (.w4 101688270693931954 68049562833061782 193310896847521674 177967594294676586) (.w4 19636919148285606 16826288357017875 113790286101939470 254776862177169070))) (.seq (.seq (.w4 91839549952170722 223565204737821838 113790286101938734 271275544034740074) (.w4 102534549918422538 93105216627610946 129409140781914831 103519816696925814)) (.seq (.w4 176697980425013554 134478082655067378 271275543988867670 223600157228468158) (.seq (.w4 130256464665189621 253260561387031118 41594750596877350 16819596824215574) (.w4 124767672744742266 25263115856186878 19636309180744390 113366085017078966))))))) (.seq (.seq (.seq (.seq (.seq (.w4 67768461531221682 193310896847521666 132227910579194986 131949089872879134) (.w4 66818663904775330 60026379205412429 18934524549731222 264235925078214334)) (.seq (.w4 25966068749238282 775583093556630 165301345005929798 115480179561665218) (.w4 26003284683070790 223000859004046285 237782839272082214 119559367771363834))) (.seq (.seq (.w4 111675667324145070 132366985854911202 106892650083977494 101684899131623534) (.w4 132224951285123278 113652885734235678 176697963244620478 134478082655067378)) (.seq (.w4 48065281912803926 92397582281677822 130959765760973746 112241619567314794) (.w4 233701370608255715 81842888919553362 176697980425013170 134478082655067378)))) (.seq (.seq (.seq (.w4 131949089872876118 112380922535677090 170932002897366394 230887312218329854) (.w4 191479050351483294 97182497813240046 67626431278156026 79307621302733030)) (.seq (.w4 178108683908614038 258295518262791386 105349051862944610 24281191849725198) (.w4 25969955931751078 132368772732095042 113790286101941934 116041583338654938))) (.seq (.seq (.w4 176697963244620622 134478082655067378 66783934944318038 500137154677882) (.w4 261146606608126630 113650583620096714 252273981586346610 132224470293219178)) (.seq (.w4 131949089769070110 29070504646773922 251712646612975638 269304592097151118) (.seq (.w4 249460047903266662 35402962423189058 117594368571278282 24700195976711642) (.w4 48062644812186266 96477594882084218 260721589572667270 165159546530370934)))))) (.seq (.seq (.seq (.seq (.w4 252134678740538306 130959765631209126 132224908506761062 218882772367908382) (.w4 82832179006214958 176697980425014118 134478082655067378 173185224481935958)) (.seq (.w4 234682633095025486 247067815626479586 82826303419781914 241296487580108850) (.w4 67063464138312862 111821833878705054 92538431358045934 247354547589256015))) (.seq (.seq (.w4 38497799771325838 227928122743002002 245660767199370286 172759242110343406) (.w4 124767371944593342 23433545601322534 168960399367278078 67768233892449970)) (.seq (.w4 67205103704409986 66640590403733362 116046337821580290 92542382806469754) (.w4 66783934799479522 178108722734632094 260721589615660710 165159546530370934)))) (.seq (.seq (.seq (.w4 81982093273373743 210902743584805642 191480424663290666 67768066417563886) (.w4 67204596737574786 112100942250182514 130253720388934075 110550824213217282)) (.seq (.w4 212302988855805254 244677537426773182 172059119424965498 25407005857225146) (.w4 252838486366421682 92542382806473774 165301344876167906 82826303338385074))) (.seq (.seq (.w4 97745151431609310 178108722562795398 96760491655107186 101827097014766810) (.w4 260721589572142966 165159546530370934 252132600056057482 252273981649915558)) (.seq (.w4 116046337821575018 199778868369197875 130253032987493702 202036831529143510) (.seq (.w4 172054708625937330 106892650117403226 66640590403738314 116046337821580290) (.w4 115764308903266882 96759314844814606 67767598229030774 6166663858050))))))))
def a4 : List (Nat × Nat) := [(660,4056947442709065721086550796083235),(1717,5172633493911598981675210255097891),(1869,174240690335187999012150108342765119365152),(1715,4772703878454223109103120412932506721692295306),(474,1139520661719883811),(1227,1551068091940716635539841893420271235745286296779360682019),(1235,1551066594723265070537473766566471635095973785450492313635),(716,1139520661719752739),(1435,852704997137512744198409844522428790300580257512405291587051165581347)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 111821833878705773 66783934845488878 113790286101941406 47498904513975919) (.w4 38495231395698222 219202613302070702 224552506191055614 106894161976563310)) (.seq (.w4 66640590403733614 116046337821580290 115764308903266882 96759314844814606) (.w4 67767598229030774 193310896847521666 130961273183997034 131949089872873322))) (.seq (.seq (.w4 106194214411799714 254809197908790194 67205103704413806 193310896847521650) (.w4 115761624441621610 66783934777728030 131949089872875186 194293945139694754)) (.seq (.w4 194326501937452906 1900134436896917 97601463399809498 245383368116342030) (.w4 171071633439923054 38917675955067874 127445571980955254 97182497860293322)))) (.seq (.seq (.seq (.w4 103796940737415278 166146040347559814 67205103585532618 193310896847521650) (.w4 263676724703071338 271275543988733198 249460017849765090 48065848848227354)) (.seq (.w4 131949090002898298 97779408231795874 233137578893056993 67626431274355678) (.w4 67205103585532618 186726282486024050 123218542312491109 150101099038448410))) (.seq (.seq (.w4 149257421563695290 148412318026502358 147145719285223666 145456895193452814) (.w4 143627337907769638 142360730575900998 140812661152354666 139968270580781446)) (.seq (.w4 139123862829732258 138279463668617650 137435077392404942 136590678231290354) (.seq (.w4 14711729846948362 77496424272410 50033497816896034 180641391791247714) (.w4 204843429436655550 249884399343571854 227931919536164782 171353160019941846)))))) (.seq (.seq (.seq (.seq (.w4 177404343674542958 170651869159297786 162768065840353510 99714827710830870) (.w4 98308088469194630 135604716883740534 174026012613218050 165441051621658358)) (.seq (.w4 166144073346912702 271275543988733198 253122340896442946 68189398412233946) (.w4 115480540347569054 83109947301891298 97747883058203442 253264809137341782))) (.seq (.seq (.w4 252133248472522054 165159546532204198 111821833878703794 77061584334983882) (.w4 201044676840197550 65519397592040658 43980467258857966 494108116976846)) (.seq (.w4 110416185493231294 182473109582843094 224552506080172838 168960515327857242) (.w4 67768362760603926 166144073354119042 132224904019250386 249460017863925278)))) (.seq (.seq (.seq (.w4 130255081758858266 121387550528836794 130964279771732994 113790286101940074) (.w4 260720236748803822 146161046459323766 255510913757909051 15412256101827910)) (.seq (.w4 244680007032966358 130257006026492770 121387550528836794 253119192685419550) (.w4 67767628354622154 193310896847521666 115761624441621610 252132600056057482))) (.seq (.seq (.w4 252273981649915558 116046337821575018 50601378551340059 21321731633906866) (.w4 204878665264071250 69737983293985613 185709770986688038 49894847834556482)) (.seq (.w4 69315504503326022 121393447490881414 253120218999101118 45532118745549618) (.seq (.w4 165867176900628142 177404811878797922 67063464138314522 169244528519223614) (.w4 115764068385100402 252134678636859018 176699943327830978 134478082655067378))))))) (.seq (.seq (.seq (.seq (.seq (.w4 42296947616715350 227401641406565538 2042963543788813 67626431251418178) (.w4 111821833878705054 121390080327356142 253120218999101118 45532118745549618)) (.seq (.w4 252279994750799534 113790286101940074 165301233256829634 227331436946461430) (.w4 21321731633907102 165582862716699218 126032020791431786 177407882744503322))) (.seq (.seq (.w4 131949089872876314 67063464138312866 111821833878705054 49861464125279982) (.w4 20901043900453530 123216845914701826 176279079553931350 267619289914871414)) (.seq (.w4 245660767087433578 170651817669498178 204847118796659514 100846135022650834) (.w4 130964279578265446 115760125434993666 165864183209726666 75931137118638786)))) (.seq (.seq (.seq (.w4 132224934104730470 241299859232071198 113790286101941406 176697963244620478) (.w4 134478082655067378 60869256940851798 49891918766998934 176279079419841862)) (.seq (.w4 74949350535926682 114069974365968718 66360098899170682 130964279657172546) (.w4 35115049202293762 132368764060373706 67626431252203606 111821833878705054))) (.seq (.seq (.w4 271275544080486126 167269874407771834 117586238205923994 113790286101938234) (.w4 263673709557225511 132653361447508994 252136323702917990 21321748860309158)) (.seq (.w4 42296947616715666 168958827271094274 49895469483135578 131949089923076754) (.seq (.w4 176274354853184926 71659544581006 165301336287543890 271275544034740066) (.w4 123182525814345402 74669215542483958 182753532154940154 66783432253049550)))))) (.seq (.seq (.seq (.seq (.w4 272963899971274594 67767392131422246 193310896847521666 132227910579194986) (.w4 102672045867736606 117586238205922370 113790286101938234 112245922130529790)) (.seq (.w4 169101257014576642 99891939308671682 69741264669973061 232007388144015674) (.w4 174730717929608938 56507362206484006 54396931199272746 114490077783458994))) (.seq (.seq (.w4 774071323920226 116040097111015442 20900167728300634 169243467724561998) (.w4 166145761265783386 132226003612009930 167548046614797854 131949089768934670)) (.seq (.w4 82373254123031714 96478398194976978 257024688965880114 209213790573237826) (.w4 63265029546908594 67626431281695026 176697997605407646 134478082655067378)))) (.seq (.seq (.seq (.w4 176134488384442966 42293159454249874 63685678428389394 71145650195732914) (.w4 186971881603273698 127441603256060066 19781315964771654 112379646830248638)) (.seq (.w4 2044398099961894 110413664185422490 71287577426072154 260721589572667270) (.w4 165159546530370934 132646674226156482 113790286101941094 167305535678254766))) (.seq (.seq (.w4 253405005452481145 775368339556138 21322384468410386 52144285503390290) (.w4 166394054306628946 174733325038193818 634630849496294 217545610447749122)) (.seq (.w4 128425331176315345 261139502745587066 47928272469301286 130960122123717902) (.seq (.w4 23433545601326082 165441970744656582 96480704530289350 260721589572667270) (.w4 234578312661636470 0 0 0))))))))
def a5 : List (Nat × Nat) := [(1380,5664733686728465026995301337714533324454772874),(1455,11249620762535885237968370408526662504806375911179747240157190),(729,139101643276323),(709,62813446675297473471944334093903790115),(663,6110728165282118118912772804274188131564068910),(1188,900814488306212877),(1545,27495759688688001327960019967742982480788593917958),(1666,2810166141679874806170714962018282553751994372)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 271275544080488969 132648555378842622 234579313402252134 75618314170734629) (.w4 113227069718988830 75928143441232314 260721589572667270 165159546530370934)) (.seq (.w4 41307103520424214 176138917373607950 20899519207641958 35116032822283946) (.w4 234546302382840834 252136315111412330 271275544032644774 165301228964876994))) (.seq (.seq (.w4 119560342596685498 31033537640563251 16255783460969799 119564542987275366) (.w4 168818424960195842 176697980425013226 134478082655067378 9781300692587094)) (.seq (.w4 132087508154648170 69739400578402050 62000028492306882 21462490656605958) (.w4 232576398297990118 233555186965744910 168956645570974374 71681014174298)))) (.seq (.seq (.seq (.w4 634665323922002 126037578607297118 113650626569769578 252134343690749386) (.w4 113790286119767726 30892795857240315 201609885920166351 40322847514099938)) (.seq (.w4 111957168072753686 103519806825270422 69737974775483998 8803869238302366) (.w4 45813640922205658 166005032253720322 67767628385686206 193310896847521666))) (.seq (.seq (.w4 113650562116291690 44122188342956658 64528789099053098 27655571445057130) (.w4 19211313553540246 167977319869906950 71680896078694 252273019533197906)) (.seq (.w4 165866287811860946 131949089922814562 168963633443179682 132650127368065734) (.seq (.w4 218037823461067622 73119363711043514 14569115445824286 40888159628889234) (.w4 75085269008974970 67626431252203442 111821833878705054 41309921172197102)))))) (.seq (.seq (.seq (.seq (.w4 113368077716750350 56511197722905774 52145268827684886 62706069523860858) (.w4 252273019479459166 132226897076492754 167975258423500318 20899519207641958)) (.seq (.w4 102672045980326522 113791312520089086 165864178914759362 26673136541140727) (.w4 18651151231549922 62704287178883534 168819683349959370 1477947793412710))) (.seq (.seq (.w4 57774325980135442 21181007068332818 113364688968024610 166990585518818278) (.w4 21462490649133306 232576398284621666 165582716887439994 102672045879267986)) (.seq (.w4 132226342913776638 165442078122253854 28081077093503578 185003347685744102) (.w4 64672850929585286 19212602136270130 48349608809270650 66499534850429578)))) (.seq (.seq (.seq (.w4 176421539321810070 41311785215791782 61996832915654086 28641064614692362) (.w4 21180994145681422 234546302185701986 165582699606512274 165864290584040046)) (.seq (.w4 67063464202539714 111821833878705054 52146707775557358 131949089862651578) (.w4 126073883866893474 92961060308718813 67207302660300262 193310896847521650))) (.seq (.seq (.w4 113650562116291690 112804569520741374 109566503585876563 243834057448425910) (.w4 71429543282938606 30755185028699926 67626431284053418 113652885666072602)) (.seq (.w4 96760495848233982 66501922906507126 102672046014533294 126033249164921990) (.seq (.w4 68189398394934442 134478082655064990 170546608064762454 82967143903332573) (.w4 186133104547007962 67204596796821110 68189398394931058 111821833878705054))))))) (.seq (.seq (.seq (.seq (.seq (.w4 113790286020939502 170542149870489086 119558890868640161 129409024661065178) (.w4 92682063659343334 252134678799387050 67205103585660582 193310896847521650)) (.seq (.w4 126035461091560554 92927131232832646 234928890454149662 132088985513696482) (.w4 54116083445467374 249460271248116606 112240687501479342 130260321751078194))) (.seq (.seq (.w4 233561092612622930 51722738677781158 32300544265880802 64246665582150854) (.w4 121387559086524178 165441983629562606 132368764060897990 176697980425013554)) (.seq (.w4 134478082655067378 252132801779798614 66502309497081510 102672046014533294) (.w4 65655023025622594 54115490743256850 55522620742898314 66500054584198714)))) (.seq (.seq (.seq (.w4 200763867655734827 92682063673887386 176136997616552730 115617309165292414) (.w4 63128376573630798 64252489790588682 55520954219038406 169240804976823414)) (.seq (.w4 165864290584564314 67768384268866242 68189398394931074 67205103585532618) (.w4 193310896847521650 52148279705013354 126033893426142206 132653361447503714))) (.seq (.seq (.w4 219024411810925414 123219259583956922 172481864385894298 71430178938097018) (.w4 111677591535031030 257480100498181446 210617600573768526 92958805508169190)) (.seq (.w4 67767417901223490 113652885649426306 96760495848233982 260721589572142966) (.seq (.w4 165159546530370934 132224899799256178 112804230218980894 84374510377667155) (.w4 45811441991093930 252134678827306670 119560342607040166 110832247612147887)))))) (.seq (.seq (.seq (.seq (.w4 63824650709567234 6582911561696010 51581992611808797 129410506403151878) (.w4 30048375061548506 165582695280739166 52148391406277230 66501935851838462)) (.seq (.w4 102672046014533294 210334149977475667 63125889760825994 64107796566837002) (.w4 54396931230598714 492591947383986 27655756153946114 52148395697832710))) (.seq (.seq (.w4 112520430493473790 249422854632182370 107597338223515210 260721589572667270) (.w4 165159546530370934 201712858917047442 241019513736467434 77887205738526)) (.seq (.w4 92676488692041490 47784408236493598 166003352925701470 101544389367894622) (.w4 98307199411095662 260721589572142966 165159546530370934 252134343690749386)))) (.seq (.seq (.seq (.w4 271275544032644774 61330120900152830 117589141555583109 67767276146720906) (.w4 193310896847521666 131946435602484330 4894035894275234 51726763003675157)) (.seq (.w4 247916264898756746 47363497197638310 634609353295262 64248628381810702) (.w4 132506215803586322 169101141147193946 113650579328144066 111682891492430450))) (.seq (.seq (.w4 27655756247535022 113790285962743482 174692279205695150 212396926637734) (.w4 47395292735799298 170787246536201829 269303831896725270 220186628849863078)) (.seq (.w4 132085837324557014 114209934281743282 63404164904585006 51021147090388290) (.seq (.w4 205832083617549522 132368764060370462 67768384216304454 241297423900936066) (.w4 67063464138312862 111821833878705054 252132801827770094 57118206))))))))
def a6 : List (Nat × Nat) := [(1652,27495893502687763500907466035614765205062527565830),(1873,921062754514854707380674306073),(115,921062754514854707380674306089),(132,84139025109891167439651202038479721493274088486775601279944245828100630544400),(895,109962706092067),(1211,495223469926712534544886956067),(660,6490866284245754080510905256640547),(196,231244272366006649497799113077881424216654973675962403),(195,11363716799950966136867),(198,9187478415452047663139),(336,7727915008215629636251957844180998),(435,3070738060511862603703718629761138289769856552648850277421698491196976142299091250216265809403934)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 123219126460286669 27518098168676766 66501922882126610 113790285962743482) (.w4 27692937912454830 193450410265220709 194572633726191718 45532166051137466)) (.seq (.w4 71287577374819606 67626431252204358 176697963244620522 134478082655067378) (.w4 252139489061179990 123219517304278694 190913708163632295 73115360852383986))) (.seq (.seq (.w4 132368669571745894 176697980425013358 134478082655067378 100137856266998358) (.w4 123219143659032234 179939005876571143 121389139676566506 47922590229663402)) (.seq (.w4 63126989190139054 63826313000191754 211121295000754 55663379651297282) (.w4 14570090394747666 40322538205809810 107598966109833810 260721589572667270)))) (.seq (.seq (.seq (.w4 165159546530370934 113790286101939658 271275543988604054 195240918716190394) (.w4 231309937037475954 130259479897116078 190917483267818998 48349608752778006)) (.seq (.w4 176278830316196490 174731542529378050 54396931241870906 4292817694950578) (.w4 70375187087778 92958363080000662 165864178915414618 67626431265837762))) (.seq (.seq (.w4 111821833878705054 252132801827770094 66502309497081510 102672046014533294) (.w4 132085103008189011 111675671618850118 176697980425013226 134478082655067378)) (.seq (.w4 69736196542894678 24140368369618190 113790286119767726 232429179834106299) (.seq (.w4 9787214870549718 633449733489006 63122707060031490 68894365769860446) (.w4 169242698886089794 166145761265783386 66502309625923018 15554922090270394)))))) (.seq (.seq (.seq (.seq (.w4 124766753640222022 24140368410772174 25547442687643302 71291816524581458) (.w4 260721589572667270 165159546530370934 205970532023307327 9787214870550166)) (.seq (.w4 633449733488678 64248628381810702 121387559086524178 261282795809081510) (.w4 168960403658574542 176697980425013226 134478082655067378 66506157730370134))) (.seq (.seq (.w4 25266186743910074 127438575351826366 131949674005725870 110305843338874018) (.w4 228066403558822757 47929109925396494 15554857693152526 166145761265652426)) (.seq (.w4 113790286101939658 132653361447503714 193549706614868838 228065102183728306) (.w4 45530039978100498 260262166570275530 272825524797248262 97325911061891870)))) (.seq (.seq (.seq (.w4 67767417872517098 67063464139753346 176697971834816514 71115942924325826) (.w4 121389732345350046 110271230198612458 15555252961218218 124767672629397438)) (.seq (.w4 112379655420838614 67767276167301714 193310896847521666 252136250657934442) (.w4 66502309497081510 102672046014533294 117588497463413331 214276354395806730))) (.seq (.seq (.w4 176697980425013774 134478082655067378 132224461701059158 252132672942317086) (.w4 102672045867863718 241579405794384907 170225473335401434 270715905602161934)) (.seq (.w4 91416611610102418 73120832638091950 90568613331013038 97884986946029678) (.seq (.w4 260721589572929422 165159546530370934 121388113184099838 92958135529702378) (.w4 47929393457595662 113790286101941930 186379327442718394 204139729042212578))))))) (.seq (.seq (.seq (.seq (.seq (.w4 228072034151106318 194997169719287066 42714169179837286 261990516122910742) (.w4 45530040154522058 165441962158395050 52148309801898694 66501935851838462)) (.seq (.w4 33566967114698414 252591740527905362 14147624455570945 227226737310768314) (.w4 14988879882290386 2745723251131962 62557828606919886 169101141146797806))) (.seq (.seq (.w4 33569294782893214 227929742002422762 62457416723534426 14147624455570945) (.w4 227226737310768314 10627340378244666 235242713933873570 186408742563677986)) (.seq (.w4 169101141146797806 111536488942210206 176279092234355642 168960519622695246) (.w4 199778868381910767 195240042555180814 110555527003177410 65520359819773746)))) (.seq (.seq (.seq (.w4 115897770488693038 233838924284134454 111676423237867970 193307980525409182) (.w4 113649368232954986 66501935851838462 33569866217623214 102672045794725242)) (.seq (.w4 233838766670650043 134480062527512090 260719609709793878 131949089872875006) (.w4 271275543988604066 33569865997422146 114497233221913978 40435118953926330))) (.seq (.seq (.w4 117586951108760302 41026676739350042 62418233589563394 52147085683266142) (.w4 271275543988604054 35258445273564126 132648576953158226 176279092418251622)) (.seq (.w4 131949089920981326 62457416723532962 182753532154026737 67767392080693158) (.seq (.w4 165159546590791554 182790769532540278 54118767660565629 205830258256579778) (.w4 63826158269433614 42433651966935050 62422202291789086 52148395701375578)))))) (.seq (.seq (.seq (.seq (.w4 25544917202832534 182751217117233602 35255765304020346 92960562160537274) (.w4 132367454048033410 131949090019675822 227221105578314914 42470940886499630)) (.seq (.w4 55662911606425117 165438212494394510 132224899787457994 121389217008655902) (.w4 165303135937041306 169240302351227902 105769961688765122 67626431265839590))) (.seq (.seq (.w4 97885004126423882 134480062518200206 260719609709793878 54536934355011087) (.w4 129410570901326346 113224458320547366 45811957322155194 182751217098359234)) (.seq (.w4 35258660111977850 92960562097357754 176697980425013774 111821833789705966) (.seq (.w4 132226716576324850 177965687327497758 113790286101943238 128389679750519426) (.w4 257061066272474698 54538536353863234 90567024124038014 104640386387086322))))) (.seq (.seq (.seq (.w4 134480062518462358 260719609709793878 177965687327493810 91553208779084742) (.w4 95110970703023734 40463709627417093 41026676568429690 205969316356620450)) (.seq (.w4 165301344806568022 52148309801767618 102672045823822998 117587569547477718) (.w4 131949090019675822 34837730648231074 55662915780281886 131949089815594126))) (.seq (.seq (.w4 132224899787459746 184474796163931678 194997169719280821 184436480676533630) (.w4 121389556344885854 249460249772590607 1200157794698294 117586951072187670)) (.seq (.w4 132367582875685962 252139489061178878 114497233295052454 205793430041593582) (.seq (.w4 61996575222336278 70384006006282 188382756756717862 25544337362984514) (.w4 15873213585101422 0 0 0))))))))
def a7 : List (Nat × Nat) := [(769,3501555950641315036566576078939785529678651422),(783,2810068140358262509783896065704350954239057952),(1938,2698696457550265550928464336830984262677250182),(660,7379220086627376791587),(1794,8265042128723860004899),(456,2810068140690752072705222110616334397658873862),(78,384632156322455658562306421794676808083864376924356618),(1298,40213710927218529458716365708769648668),(301,85404805498531535652628375681376632842),(443,8301935616871278862367),(8,68009456375243436254814236),(112,54283257150044769430422193204810538428238095346123428928688978029519191638033)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 113790285881875453 271275543988604054 132646107229785466 192283077757569894) (.w4 117589141563312038 121386120450998722 176697980425013226 111821833789705966)) (.seq (.w4 113790285984505074 14390445871929986 42714285311727014 32862218563944574) (.w4 243127436435194786 112942141529857098 113790286024479326 15273421343755962))) (.seq (.seq (.w4 263678604709170446 57210147684156134 169237025179763854 111397181786624598) (.w4 4298452853752551 226838803119018586 263675492165553477 41026723797736834)) (.seq (.w4 132786977968160770 169240255048653542 67767628297736894 165159546590791554) (.w4 126038377353254262 66501923078869618 35256645903650478 97320439297281722)))) (.seq (.seq (.seq (.w4 130256018076798222 114497233190191390 167973239819763999 62000951796105838) (.w4 70375207273994 37648530156362178 165863019298620078 131949089815597670)) (.seq (.w4 132224899787459746 102672045794729502 43706117853189671 10203470053442758) (.w4 185990674720949394 111397190376821342 10238710283698610 167977371563529845))) (.seq (.seq (.w4 169238120442697086 52146707779228254 48351605922662242 132648555378842622) (.w4 13581520980380518 70542701822102 10204599664970518 110690814170693686)) (.seq (.w4 48343793439801630 52143276046615530 66501935851838462 271275544033303170) (.seq (.w4 132469198591037114 92957963647256222 113365122947940822 41025014477556510) (.w4 45811734180333330 131949089815594542 102672045823823010 114497233312219862)))))) (.seq (.seq (.seq (.seq (.w4 185004630748274206 113790286101942978 226696291866154123 166004920648925941) (.w4 78463870700655343 197387155720834522 226662928402157122 92958341582622022)) (.seq (.w4 126033077416694474 96760491655107186 134480062517413750 260719609709793878) (.w4 41025808937716886 55102431272699482 252132801725793558 132647112252919462))) (.seq (.seq (.w4 271275543950461798 241019104742704566 75652303590591226 128426933184568202) (.w4 76496470688072634 75086828055367034 67626431252204358 176697963244620522)) (.seq (.w4 111821833789705966 102672045885168882 123218727030954626 113226781985800226) (.w4 171354624621708059 194571886401885562 71285893706353358 67626431252204358)))) (.seq (.seq (.seq (.w4 176697963244620522 111821833789705966 220644253344931058 41308207571993721) (.w4 92964341677096974 168819782013224286 252132801828687006 66501922950024870)) (.seq (.w4 132223649942015674 124729117688012318 241857483337571882 130255897729244234) (.w4 73256093953366258 165299485121121974 107596127085070642 104641425769039750))) (.seq (.seq (.w4 134480062518462358 260719609709793878 102672045823822998 132224268345477918) (.w4 32299384808873502 233554379582277758 169097383076893350 165437770112763078)) (.seq (.w4 131944850839768334 238765188528934050 108332718283492534 169946257504933477) (.seq (.w4 108302971443417882 119557014014462078 98307199411096390 68331153772840822) (.w4 67907914839295890 193307980525409182 178108722742627434 114497233423895710))))))) (.seq (.seq (.seq (.seq (.seq (.w4 193589541493738270 71681014170802 113230041852609306 113790285868240302) (.w4 98345368845618686 73256880002108141 232011489898863538 234259681978948682)) (.seq (.w4 98588657207415794 68331153773365126 67907914839295890 193307980525409182) (.w4 178108722742627434 132647112381762718 132223649939655526 167973686530350622))) (.seq (.seq (.w4 27936393625408894 131944850839768334 76916509990522366 234292770361510634) (.w4 73117074457300597 234259853687850998 176697980425013358 111821833789705966)) (.seq (.w4 100138217143082226 76916492793351846 98340356610263786 11614237990132017) (.w4 43986639126987114 16536713084475934 98308840058324318 42297523134732782)))) (.seq (.seq (.seq (.w4 27936393626059054 113230041852609814 126034460396425822 131949089815596190) (.w4 114497233251011746 102672046014533294 226904869226745262 199354654559240494)) (.seq (.w4 16536712902024478 262300273501476006 72415152406858801 193446583482255366) (.w4 246791129606591266 192605190812013898 117588527375256270 101547146703740190))) (.seq (.seq (.w4 67626431252204602 68189398412233638 132365663002888194 241299859232067070) (.w4 67063464138312862 193307980525409182 66501923086863466 123218727176965806)) (.seq (.w4 238762224910139426 252134914842889398 102672045867863718 187257587058116539) (.seq (.w4 193449984971180042 246791129606591266 192605190785144874 110130183528843982) (.w4 104921861363796078 72130043757398942 178108722562533246 67063464138316490)))))) (.seq (.seq (.seq (.seq (.w4 193307980525409182 69879219080465514 43706117880318099 254523749838292166) (.w4 185984648881833106 77198100831864086 169101141057805386 131949089872875186)) (.seq (.w4 132224899787459746 27936428060515870 114497233302127594 117553112179478202) (.w4 262405551929498434 70375403356902 32300243673748242 112949610669872546))) (.seq (.seq (.w4 97181488573649610 134480062517938054 260719609709793878 271275543988605554) (.w4 252132685735854114 35257577764884134 238764282296995194 92994419395726518)) (.seq (.w4 178948495982138913 170369462173633806 92961086119413806 35256216219094106) (.seq (.w4 67907914839297402 193307980525409182 126034460481752170 113790286101943234) (.w4 132226364488091490 123218804357275166 32265545626484770 243127599751300938))))) (.seq (.seq (.seq (.w4 170366704827564986 101545493088241694 68049562832537478 165159546590791562) (.w4 132371564329244022 131946826414886586 123219165233351842 48346726742687778)) (.seq (.w4 65941399727409991 33002956052432062 132791646443733922 166007643618481634) (.w4 67626431252206186 193307980525409182 113790286109936746 132226364488091490))) (.seq (.seq (.w4 27939524740718110 1200028939913342 179657314860370758 232013362585603010) (.w4 193444457373046818 91555313405857038 76493923766046326 123218726969347166)) (.seq (.w4 114497233251008546 67767417869764694 165159546590791554 132371564329244022) (.seq (.w4 131949674005728766 238799466669083810 101686067398120673 68049562833061782) (.w4 98666378 0 0 0))))))))
def a8 : List (Nat × Nat) := [(1610,10182981046451145187332),(1211,11363464596172608659476),(1567,40213710927222156346855675138062704670),(1863,7834767078807045166175977117356346182245713025975000827568138),(548,12656120733832982470708990462186500085294227206701575288676382),(1696,123708480487459),(752,7849923941902256438903015526908050)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 165159546524865437 105948100890531190 640274444262681 188097373425306794) (.w4 179936025100355686 100700905080294594 24139269066525330 168960399367278118)) (.seq (.w4 101684899131623534 68049562833061782 165159546590791562 132371564329244022) (.w4 45530168934208450 47929393457596254 131949089989398186 113367180172397730))) (.seq (.seq (.w4 105911485201615970 67768637642443646 165159546590791554 177970510556370294) (.w4 228173881826153414 40329139498976234 71139719447730 124763991742153886)) (.seq (.w4 119562472805565838 71853993495174634 168957663385685094 67626431252203826) (.w4 176697971834816514 111821833789705966 166146036106992882 271275543988471054)))) (.seq (.seq (.seq (.w4 252138496923600210 111537919213375162 75403581990307778 234405238444199605) (.w4 117594475956339182 190775539030493494 109566434807057190 94929886273015486)) (.seq (.w4 169239619433072578 67626431284054322 68331244002413390 67907914839295890) (.w4 178108722617192114 96760491655103946 134480062517413750 260719609709793878))) (.seq (.seq (.w4 113790286101939470 132230156844861278 113367180172402206 1903329971444427) (.w4 11048315923010902 54084245857698870 42440249071570114 192182729221805582)) (.seq (.w4 50033502107797218 176422441242401262 193590366074114726 42715169944045114) (.seq (.w4 4574430119265486 261982858196222034 241298184044092402 165441957863427702) (.w4 126033841921004230 45530168923065502 47929393457596254 131949089989398186)))))) (.seq (.seq (.seq (.seq (.w4 241332741459479714 245805584758019293 51722695617617282 261982858196223134) (.w4 169237321555581938 166145756974092998 132224895429313994 252135241260015134)) (.seq (.w4 33573177619975318 249460357153885882 37122985157663818 75494827037541) (.w4 115617777331018066 95777876126665830 37088088490576686 165301345003834238))) (.seq (.seq (.w4 67626431252206274 193307980525409182 45530169011145834 47929393457596254) (.w4 113371741526494890 254808355969500090 197141509417671370 33004871607846697)) (.seq (.w4 33571906252244694 52148301209213642 47929393457596254 131949089989398186) (.w4 241332741459479714 33004871607846697 191087349342078678 16118146894073261)))) (.seq (.seq (.seq (.w4 45533742393007118 241297819134791286 238765179883423058 113790286101939658) (.w4 102672046014533294 103377557702939246 1905846749957670 73539042250129886)) (.seq (.w4 67626431258626078 97885004126423882 134480062518200206 260719609709793878) (.w4 178108722617192114 111258815084301462 634583720073930 43002430231217566))) (.seq (.seq (.w4 165442078011490306 49892970778002650 61438869530809230 47922706282252038) (.w4 45533733748806234 132230156844861278 113648655149112862 192497172301945854)) (.seq (.w4 123216162864174761 50032179271505246 176560558752335242 169238760392300878) (.seq (.w4 45530168925688410 47929393457596254 131949089989398186 111256117847067810) (.w4 50003936838490826 37936641040385866 73116885459475694 227503225874222458))))))) (.seq (.seq (.seq (.seq (.seq (.w4 165301344949440118 45530168925688430 47929393457596254 113790286101941930) (.w4 238768856409247418 205801100964858970 14145266520360450 56089797018719122)) (.seq (.w4 493042958009874 103097892013277206 73398360596349386 35258715938293790) (.w4 168960515331392442 97885004126423882 134480062518200206 260719609709793878))) (.seq (.seq (.w4 166146040450322098 271275543988471054 252138496923600210 102672045867863718) (.w4 252561035907894362 72260850844051 262130532102899462 493884912112294)) (.seq (.w4 169237321555582230 45530168923067078 47929393457596254 131949089989398186) (.w4 252556556155817122 103095949385367954 105907865601251262 68331153773365126)))) (.seq (.seq (.seq (.w4 67907914839295890 193307980525409182 178108722742627434 213816562213784366) (.w4 243124975459437782 67626431335961198 193307980525409182 262166369506233450)) (.seq (.w4 777584561686277 262126494817785790 37088303411170174 14144609468222254) (.w4 241297819192073138 176697980425014422 111821833789705966 66359317168200946))) (.seq (.seq (.w4 132083595510484654 113790286101944962 117558352039579322 233561032594229390) (.w4 115617167427311170 252701717578055694 188099134462037370 254807355214994066)) (.seq (.w4 82829172454396618 67626431281694830 97885004126423882 134480062518200206) (.seq (.w4 260719609709793878 178108722617192114 45530168923065502 47929393457596254) (.w4 132652777431174826 131944468486097766 130963845832051874 239612687529646794)))))) (.seq (.seq (.seq (.seq (.w4 193307980525409182 239643530941238378 252695889099556609 73115738801245762) (.w4 90567032848976394 134480062517938054 260719609709793878 132224895429313994)) (.seq (.w4 238765179866258974 94367619244432382 131946826485140418 130255317997522082) (.w4 90462867008327306 87331419091442613 117588926976038378 114075222655963946))) (.seq (.seq (.w4 257059782172677442 209212394790129334 107596127066854090 80152097772865414) (.w4 101684881951230798 97885004126423966 134480062518200206 260719609709793878)) (.seq (.w4 132224895429313994 238765179866258974 111537592823782398 249460430160595758) (.w4 113790286032868294 69880138045263538 100736703658266250 223426674857679501)))) (.seq (.seq (.seq (.w4 179513812635947750 130255777529533434 99714827726424002 68331153773365126) (.w4 67907914839295890 193307980525409182 102672037414767722 252134678740538306)) (.seq (.w4 130963519432625830 117553120906123978 202170508055222862 63544906683056898) (.w4 36387768411686098 42997194685088986 50033708266225670 227929742002029962))) (.seq (.seq (.w4 188101496707026090 169101141146931914 67767568178025154 68189398409480066) (.w4 176697989015210718 111821833789705966 177965975090044146 45530168874177478)) (.seq (.w4 47929393457596254 131949089989398186 90849182035545250 126037784665591414) (.seq (.w4 239605666385398011 42719735607661786 261982858196222382 252838486290406386) (.w4 247071986054401114 75335930 0 0))))))))
def a9 : List (Nat × Nat) := [(752,77078282355955180106113059),(1862,1925002990039990042088261828268850926211136796934174695450),(1714,109955995148323),(496,900807345104814115),(574,1139957311386656098624891483414180404267819607548250353789201999128645809801609788285593509537200969769890920234842611743)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 81844014252101237 67767353437784150 67063464138311554 193307980525409182) (.w4 126034460481752170 66359115336191134 132083595510484654 113790286101944962)) (.seq (.w4 241298420347899578 80891003998247858 193590366074115589 774071232431294) (.w4 117586659234094358 80438778413911110 67767628388700874 165159546590791554))) (.seq (.seq (.w4 126038377353254262 132224895429317234 238765179866258974 130959366216817662) (.w4 69879923444619978 131943863029140598 4720758769552546 204563629640188046)) (.seq (.w4 56091016658224338 14708727578690270 70375187088582 49892966529566106) (.w4 227929750592099214 103519859596397738 123218138751110262 165301345003833282)))) (.seq (.seq (.seq (.w4 101687991602451038 68049562833061782 165159546590791562 132371564329244022) (.w4 178108722617191538 66359115230022814 132083595510484654 113790286101944962)) (.seq (.w4 69918711157558970 222720835770322297 217202998051910 49892966529564674) (.w4 114074690175701902 75933031229887178 134480062517938054 260719609709793878))) (.seq (.seq (.w4 271275543988471054 252138496923600210 254808759797616266 69878042122587814) (.w4 215088757159956154 63264909185322126 50034120754010298 260576634549501954)) (.seq (.w4 188103120102300174 254807101919662826 168960399367277706 67767353430575190) (.seq (.w4 68189398409480066 176697989015210718 111821833789705966 177966400291806450) (.w4 66359115230024646 132083595510484654 113790286101944962 241298420347899578)))))) (.seq (.seq (.seq (.seq (.w4 227047006938402014 187821305812032078 42715170073416358 492922673235150) (.w4 15981386721329174 123219044816850190 83112953770743886 169101141150600310)) (.seq (.w4 176697980425013554 111821833789705966 166144073306938610 132224895429313994) (.w4 238765179866258974 132648555378842622 130259909316250470 51728746328459314))) (.seq (.seq (.w4 261989287864500238 121393786744669174 117586899746098650 260576647499553854) (.w4 81844005740810954 166142668798363734 132083595319641358 90849182035548802)) (.seq (.w4 241298420321029750 172056993479724542 113790286101941406 176697963244620478) (.w4 111821833789705966 244676012648635634 170828405163886530 51164672046992437)))) (.seq (.seq (.seq (.w4 496079569618366 50460662547158710 168960519719688522 67768461544854206) (.w4 165159546590791554 52151195966707062 132083595319641358 113790286101944962)) (.seq (.w4 90849585734553274 244676012648631806 93528339684722626 241298420411338158) (.w4 109958630720736886 117592766659365366 121393550611120602 170788702614129250))) (.seq (.seq (.w4 75086394397889458 96759087039188026 134480062517413750 260719609709793878) (.w4 113790286101941406 132230156844861278 115900454962798110 73820787719210946)) (.seq (.w4 90885079473393290 38917504203951533 65515012546040962 50033716856160270) (.seq (.w4 53696731418133898 233135130650286414 73820787719214306 241298420317359326) (.w4 132083522305197394 252134678623230594 131945443505542086 113789392631303854))))))) (.seq (.seq (.seq (.seq (.seq (.w4 165301344894787102 67626431252206274 97885004126423882 134480062518200206) (.w4 260719609709793878 45536289304121011 133775039399923074 132369026057178834)) (.seq (.w4 216105864548490255 113224479868126942 264237990964430658 183173365170505358) (.w4 262553350314728350 53551965241545346 177543702462010054 110552718150143158))) (.seq (.seq (.w4 77055933198440582 48911734125562210 56085248507708126 50315608488083470) (.w4 46513750700132074 226377660916368702 169523503888142962 67907914839299002)) (.seq (.w4 187118103833285474 176697980425013226 198939283974459118 260720236775019214) (.w4 21571377838754922 127863996262057026 46654492443216950 165864294879664418)))) (.seq (.seq (.seq (.w4 169523503888142950 67907914839299002 77060515928675358 252699488415060954) (.w4 67767276218293170 165159546590791554 193308109434460390 110024944116108978)) (.seq (.w4 34411847118297665 259172064270550742 169240186377408206 169523503888143038) (.w4 67907914839299002 252695653005724854 67626431247881414 224270227963581342))) (.seq (.seq (.w4 132369507093517846 110029144455453938 109987715138784965 169383638380780558) (.w4 67626431247881414 193307980525409182 249461237769374826 21603210925743119)) (.seq (.w4 61573821566097986 133352749622694754 165864294848728446 170366210890469990) (.seq (.w4 68049562935038674 165159546590791562 169383638276052342 121635732144590514) (.w4 44828972529163726 166144644585558670 34415695519847055 232713150052107330)))))) (.seq (.seq (.seq (.seq (.w4 127723353170450766 165864196094628554 170366210890470082 68049562935038674) (.w4 165159546590791562 169383638276052342 38358895330696434 268497005278858810)) (.seq (.w4 259878508940430933 17670747557137726 262553350282741046 44544765986804354) (.w4 47218954204545034 71792569156090 174586347064334626 109991417514234962))) (.seq (.seq (.w4 115056021510098114 165864294957259790 67063464116161426 170366210934641590) (.w4 68049562935038674 113367450738427786 169383638380776562 110555007430887778)) (.seq (.w4 67626431247882374 193307980525409182 178809330692852842 119247549819851726) (.w4 50039373559437510 74167690921530 247636078311440398 45111692974954686)))) (.seq (.seq (.seq (.w4 130537901065309830 168960515331395202 67204596741507058 170366210890467186) (.w4 68049562935038674 165159546590791562 169383638276052342 235918025754746098)) (.seq (.w4 258887660145017722 258923737716819402 113509863157472973 169101141240782014) (.w4 51722369188172482 45536134478366266 182298133613056714 125329428641548546))) (.seq (.seq (.w4 38070218838183534 493270571614826 165864294767336318 67204596763398758) (.w4 68189398388639602 170366210891518938 68049562935038674 113369216048629642)) (.seq (.w4 104222975837146178 134480062517938054 260719609709793878 201613479950389874) (.seq (.w4 11471060974895282 119979209360082302 259872934157686914 50033923073835018) (.w4 11501918 0 0 0))))))))
def a10 : List (Nat × Nat) := [(940,13422362659),(781,343035533936733517483086506318565227126798),(1795,345768759388474132547301666446978842910736),(1585,12656108444682467611904051788839619456888771659461613955866638),(1839,7040630594742687237814102475607367922491019677365236178533090087051436046),(87,10805434827371169452527066457586464530210868442676871169443356204584088850880833611317636808289912374441956331067730062065676)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 226376252178498857 34415643851562702 169244730464472786 67204377787437674) (.w4 170366210890467186 68049562935038674 112100869177804682 223144358062132290)) (.seq (.w4 110552477735917674 71289067796633734 134480062517938054 77059218912121430) (.w4 169383638380775778 48065264867677558 175290356614732991 239050743803873026))) (.seq (.seq (.w4 43559779558688530 52144289813561346 127863918857487630 114495365035924670) (.w4 219909135291714626 220890861767563514 67767276212786374 165159546590791554)) (.seq (.w4 84515213418107866 193308109434460390 258923261037190386 52148593156103809) (.w4 127723177066038542 169382732052893242 266037424467678134 493901952653806)))) (.seq (.seq (.seq (.w4 45530220538564314 177545502117532362 177686252495375530 176697989015210718) (.w4 111821833789705966 166148561588131350 46515597521618707 175712186794050954)) (.seq (.w4 133915381792310522 220755136468291282 258890116857141386 72975671372350806) (.w4 114073152475694966 70723957469154486 178812422905202830 104222821121460202))) (.seq (.seq (.w4 224972098571929478 169524672178492138 68049562927306262 165159546590791562) (.w4 94372442473305462 33988942271320690 175296554063693466 235813566823337322)) (.seq (.w4 43559779558693514 23855006535844614 174586497337335502 122093484189877706) (.w4 223147188493159782 80155155884085962 114073152475694966 97888345705222890))))) (.seq (.seq (.seq (.seq (.w4 224268681713354638 187116020696552982 70723957506116678 178812422905202830) (.w4 104222975837145066 134480062517938054 260719609709793878 221030521322903751)) (.seq (.w4 16399570468674206 34411787170551238 130397344015385858 223143344497168078) (.w4 219905549122472570 169244129279544542 99715691014853310 67063464116160498))) (.seq (.seq (.w4 170366210934641590 68049562935038674 198939283927271306 110414269979497166) (.w4 178387345690003418 67767276167304154 165159546590791554 99755651402896758)) (.seq (.w4 21604731384562293 53833259915875610 133072623192442114 169240886465334826) (.w4 177545399041462890 177686252495375530 176697989015210718 111821833789705966)))) (.seq (.seq (.seq (.w4 260720236752737814 38351624003357878 248759053569428946 166567905063540786) (.w4 22589726279404698 493365081343534 103661627745173506 174586346855799074)) (.seq (.w4 102110105280254666 80152063413259142 68330470873040758 177827234804729746) (.w4 170366210934641622 68049562935038674 165159546590791562 169383638276052342))) (.seq (.seq (.w4 249460567616068850 21571188744983154 130535659015313774 165864294821596718) (.w4 170366210890469990 68049562935038674 165159546590791562 169383638276052342)) (.seq (.w4 103834152475368690 229895857820336741 103797799764168322 221739525956113010) (.seq (.w4 110552340185421970 77059304850655194 165723454314973538 67768281132763830) (.w4 177545785597822850 169523503888144634 67907914839299002 113369087139582878))))))) (.seq (.seq (.seq (.seq (.seq (.w4 193308109434460390 84551458723794610 237078413101176853 192038632972814370) (.w4 80434345987344650 69316157291301178 112102587121076102 170365940237667546)) (.seq (.w4 68049562935038674 165159546590791562 111822800161281558 81454641274492278) (.w4 58900449236943601 99010345854766314 235813463656434862 64813042941234418))) (.seq (.seq (.w4 48907911474257410 80155065686498226 44828384059524982 50315075869147778) (.w4 27234123483776846 226377660916368702 114073152523015010 115761748980077170)) (.seq (.w4 177686252495375278 198934512175352542 221735514319950542 67768281189652730) (.w4 165159546590791554 58941779779851638 183595483254686313 192041600807015458)))) (.seq (.seq (.seq (.w4 114211493509142722 115905158022761082 116884281730205178 165865896857635082) (.w4 69316475118883430 67768384216304530 68189398409480066 112100813446124478)) (.seq (.w4 22589735036980486 353379215147022 117872974615348522 169523503888143286) (.w4 67907914839299002 193307980525409182 166148561615653994 132368776870038802))) (.seq (.seq (.w4 53838331012027082 84657157736039882 56648764337391962 116608205429081030) (.w4 52144882483271350 67063464122846406 353800121548802 56087499084858666)) (.seq (.w4 174591762803130382 177686252495375530 176697989015210718 111821833789705966) (.seq (.w4 169241900198991382 177543938753105170 38352844685477527 219909925545379326) (.w4 67768281121623322 65796143962720130 174591762802999306 170366210890468630)))))) (.seq (.seq (.seq (.seq (.w4 68049562935038674 165159546590791562 260722268218660214 118291321556636274) (.w4 264201261575245074 116150848262969014 217794671295010946 260014032400750378)) (.seq (.w4 237073933533256626 116890122788341194 58902248841348758 352631899620758) (.w4 226377673844523022 117732236957913714 169239408984395030 72974451507137522))) (.seq (.seq (.w4 104641425768515446 177545519206827926 170366210934641598 68049562935038674) (.w4 165159546590791562 224268608741248182 132369507093517846 243091407067487474)) (.seq (.w4 39343358609136606 353185928511798 226377673844523022 169241900000806346) (.w4 169523503888142942 67907914839299002 193307980525409182 260721366356659306)))) (.seq (.seq (.seq (.w4 200902784011503243 124910321316201886 168819782221762250 177686252495375530) (.w4 176697989015210718 111821833789705966 260720236752737814 197388125298461878)) (.seq (.w4 47922706125233030 353379223799066 46232267116184874 170366210879854882) (.w4 68049562935038674 165159546590791562 169383638276052342 260052859049545394))) (.seq (.seq (.w4 203582293944635961 163612331944645190 161923434749301278 159953049780949486) (.w4 158264148379242934 156153025922797954 153760415604085058 151930768124088582)) (.seq (.w4 150804833877299414 148412223537615010 145456658970906734 142219593656242190) (.seq (.w4 139967716530393010 138419552617303934 39062936003219286 212306733891794) (.w4 226377669549424650 147002117070590270 79026764820319438 81366146))))))))
def a11 : List (Nat × Nat) := [(1699,39880612832575579381262955467990392846),(578,626458415522069491720089894947),(1684,4103750939767246820998585550010800112239214608),(600,477897147072496248345954902032),(418,82696146340299369590138699446344639725463323375230035860616626193),(421,2765521095638409676893530115112366010721173539),(620,903217302343687803141951613787748513620456851649332724649857801731552646928478094041648139215763260519291987537204532699218697476461958233464838)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 274092376834249101 249460421677094958 53555968159582510 82829172454919362) (.w4 101684899131624434 137713713330981790 135886204810366782 134619524463922958)) (.seq (.w4 135464877106598738 159251333789717086 177826693629547222 114072899161756354) (.w4 68049562927436522 165159546590791562 169383638276052342 143485294718557426))) (.seq (.seq (.w4 178386168940794474 132369030356996430 134341116084653859 217797381487790278) (.w4 249460421677091702 67626431281695026 68189398412233546 170369595324961494)) (.seq (.w4 68049562935038674 165159546590791562 169383638276052342 247878079399795954) (.w4 45957973471335062 88315206096097906 137752269355288774 189368709566634885)))) (.seq (.seq (.seq (.w4 125330936126964798 136870744376676158 56085424621684030 492591946728894) (.w4 226377673844524322 169240899350631026 67063464122847938 177686252495375530)) (.seq (.w4 176697989015210718 45958428701167342 80434345907655522 224267766899480826) (.w4 132369507093517846 136905851497946354 26391730102797317 59468505933743886))) (.seq (.seq (.w4 49891948821546658 114495012845196746 352958311761694 71199826314538) (.w4 170366210935948578 68049562935038674 165159546590791562 169383638276052342)) (.seq (.w4 169242157897027250 249460421685577379 67768384252085614 68331243999397762) (.seq (.w4 224974301985179538 97888345705222890 134480062518200206 198935852321804886) (.w4 211143344514470606 259169547291264674 170366210882343626 68049562935038674)))))) (.seq (.seq (.seq (.seq (.w4 165159546590791562 169383638276052342 174586256854421170 29484510507468451) (.w4 128567649176716230 59748134192746106 45954284027187918 211941628091995)) (.seq (.w4 130397206460564422 168538281388610842 32197194571780706 65655750116842121) (.w4 52144663260364814 63121745168767266 169240246613380938 67063464122847934))) (.seq (.seq (.w4 177686252495375530 176697989015210718 250305044135218926 94087170803959066) (.w4 84515398145083630 193308109434460390 113367459464548018 88879345882206002)) (.seq (.w4 91975356942715570 67768044898817482 47924535832020866 50315075869148730) (.w4 77663789449226 114072804731716898 97888345705222890 134480062518200206)))) (.seq (.seq (.seq (.w4 198935852321804886 52148404296424690 59782287753416158 175290468144318089) (.w4 124908319869568366 174592493008653410 224971329797426978 198939283899353402)) (.seq (.w4 260720236775019214 273386748091501674 204561941523766875 60694866189164238) (.w4 51019046965411850 59750973113178658 103237332364233934 48911643997440954))) (.seq (.seq (.w4 107598961818537138 114074599880198022 97888345705222890 134480062518200206) (.w4 198935852321804886 45958746498208462 76353026319815522 133215323518211410)) (.seq (.w4 56085579398450366 32160055920623630 168819782221763866 67767216004335894) (.seq (.w4 170366210934638466 68049562935038674 165159546590791562 198939283926224054) (.w4 250304159321232078 193306979776929010 84513637041769074 46656193281426131))))))) (.seq (.seq (.seq (.seq (.seq (.w4 166142196499682998 136875550455169746 114072899172765474 97888345705222890) (.w4 134480062518200206 198939283926225494 80439113271808718 193306352730839290)) (.seq (.w4 84514264151825650 81562947311669027 92255753704900690 236932886756920386) (.w4 212418385746414 207518953487532034 132933513495774666 169238232181051098))) (.seq (.seq (.w4 168960515327857242 67767392097995030 67204558085490562 114073152571246450) (.w4 97888345705222890 134480062518200206 114495115955475030 83108066106084502)) (.seq (.w4 111819974124570862 136342313272677750 76358142645702021 75760009497742438) (.w4 39062072820436058 82689658982566330 208646476948248622 82827549025569722)))) (.seq (.seq (.seq (.w4 67626431281694830 68189398412233546 113367450797413078 80434010877791346) (.w4 224269175658977530 39337122323300354 166147513501679626 169523503888142022)) (.seq (.w4 67907914839299002 198937480059622302 250305696979030734 177546240801971442) (.w4 222017104295858890 48912266639376858 353379366542258 47926442902750506))) (.seq (.seq (.w4 133071369171174674 169244468473564898 67626431284054710 169523503888143286) (.w4 67907914839299002 193307980525409182 132368776976600170 84516321460165874)) (.seq (.w4 38352844685479715 209244997763401214 34410373900468553 47924510024863110) (.seq (.w4 46943831608689619 76773809690581838 34412624673705062 209210371885828730) (.w4 353379183429454 47926442902750506 133493495736894738 169240920827563570)))))) (.seq (.seq (.seq (.seq (.w4 104921861363796078 67485826899576694 169523503888140154 67907914839299002) (.w4 198937480059622302 222579741702165198 110695452796853490 236935243631924598)) (.seq (.w4 227929965382669174 196547811715122634 169240237874943742 114072886282621530) (.w4 97888345705222890 134480062518200206 198935852321804886 114497903327253198))) (.seq (.seq (.w4 55944687112881434 120684631865590739 175296154796755578 67767417884444014) (.w4 177686252495374210 176697989015210718 169383638325726958 111823891132517474)) (.seq (.w4 133952803782857654 124208253135033909 197388010586574134 196265993111936338) (.w4 46232267116187358 207524382490302618 169241900000806346 96480704529896026)))) (.seq (.seq (.seq (.w4 170366210788099974 68049562935038674 165159546590791562 198939283924520118) (.w4 260720236775019214 43840721950411882 34410648814945686 3307993507137890)) (.seq (.w4 132930451162072570 177545510707729002 130540782993966303 22449336683004882) (.w4 169383638380778422 111823891048502646 223005556485359970 110411439461435426))) (.seq (.seq (.w4 236932886875934082 43700701896316034 70375187088582 127720797590062490) (.w4 52150148053145354 169101141150601842 67626431252203606 177686252495375530)) (.seq (.w4 176697989015210718 169383638325726958 260722989772901558 193306318413171818) (.seq (.w4 73256170332194074 249460907008395898 266352996113383898 132930451180290142) (.w4 170364793449023598 68049562935038674 165159546590791562 220695734))))))))
def a12 : List (Nat × Nat) := [(975,33618463058034124827870771606012510942311297130513),(978,1049833908957705576182950731816),(448,497706908374591887608681979939),(228,33899086866398738350833420597157560355),(968,5111645117872273001353064290517027),(1486,945824880326294196163784957999),(953,2810220599487870976474230175032638658954158097),(311,91281315755710596600061969),(159,5843121945158422329964726968515868939812143139),(1312,2072113578934143535597475322168507890955796991239084335121),(1683,3673303062580796225441018231118277476493324465521351102794929085047351943748873601041)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 198939283924523597 111823891132519118 193306318371099574 184684172553553178) (.w4 22449091829368106 22484216150298290 24278859569371325 22451711878435682)) (.seq (.w4 169101257082078490 170366210890470082 68049562935038674 165159546590791562) (.w4 193308109434460390 84516274351705778 229050920522977058 128146553359500354))) (.seq (.seq (.w4 169240899350630106 114073152567579242 97888345705222890 134480062518200206) (.w4 198935852321804886 129097099655058126 209207459814774914 165723454160437862)) (.seq (.w4 176697963244619802 111821833789705966 220750625739873522 129130526179793522) (.w4 183599619153005670 50315660028216714 492591946728066 226377673844524322)))) (.seq (.seq (.seq (.w4 72977552573007214 170366210787575670 68049562935038674 45674385286825866) (.w4 204987658802365778 219909925578672990 67768281275892350 165159546590791554)) (.seq (.w4 198939283899354914 111823891105256142 4152414230515378 38356345236165726) (.w4 130540976365831894 169241900076437038 165723548801110618 169523503888143286))) (.seq (.seq (.w4 67907914839299002 102392778505393282 22454340511009126 67626431278553338) (.w4 136309297741501342 169383638380775778 132367020392519030 268741633583517271)) (.seq (.w4 45248595064717406 132930537157628770 204987658802368086 84656724039244710) (.seq (.w4 104220269823855814 224974293300217734 177686252495375530 176697989015210718) (.w4 224268681803927278 132369507093517846 136342021076229362 493751608869477)))))) (.seq (.seq (.seq (.seq (.w4 226376990944857730 169244129198938302 165723548801110726 177686252495375530) (.w4 176697989015210718 111821833789705966 260720236752737814 169378969666355839)) (.seq (.w4 67768281275898014 165159546590791554 81424593544615286 132366187029139234) (.w4 76774995218826523 96197893823863534 256781914893916302 112379625355676818))) (.seq (.seq (.w4 22454430493514674 165723548801110726 72130280016513718 113367450694518654) (.w4 224975641943021798 222578401628851090 110695452819654922 46654492443216226)) (.seq (.w4 114069136773552418 97888345705222890 134480062518200206 198935852321804886) (.w4 169244786297475790 208646206461608575 22451136447579646 68331153810587742)))) (.seq (.seq (.seq (.w4 67907914839295890 198937866639315898 136311024271823566 67768281189652730) (.w4 165159546590791554 174592810835842422 208646206461608575 107597316738325426)) (.seq (.w4 68331153773365126 67907914839295890 193307980525409182 169523727363017834) (.w4 23754620338377662 118995056129150517 71853993364753306 171355294656436834))) (.seq (.seq (.w4 208646206362946734 107596127082060930 67485826900100998 105204676413818746) (.w4 97888345705222890 134480062518200206 224974044314407510 237678390067006570)) (.seq (.w4 99014425858346341 84238583236463790 249458690738818506 22451531392555618) (.seq (.w4 72080335504702 46515150798651402 174586235347600686 67063464122847946) (.w4 170365940249988266 68049562935038674 92399330283685770 67768281275898014))))))) (.seq (.seq (.seq (.seq (.seq (.w4 165159546590791554 260720356929902774 110694074173557866 45955860336937314) (.w4 38357955656450687 165723454314972662 78601915280169571 1903613427782690)) (.seq (.w4 71849896023623942 223005080975641986 94369715157146350 237642862156650282) (.w4 227925103437484942 45673388866735742 222577740295504510 102530080119392522))) (.seq (.seq (.w4 224267766925168418 168960399367277682 104218225498065174 67626431281694830) (.w4 177542422535539530 170366210934641598 68049562935038674 165159546590791562)) (.seq (.w4 169383638276052342 111537953720307378 76352323166443751 204849081623841858) (.w4 45529292643830978 208646206386673602 165582699721463906 107596101370057322)))) (.seq (.seq (.seq (.w4 68331153773365126 105204766667114386 97888345705222890 134480062518200206) (.w4 111822800188805718 169381624075064694 224269227276307974 76353109145848443)) (.seq (.w4 185706829005655106 52426353133165154 165582699531535002 67767392165499498) (.w4 169523503888140162 67907914839299002 193307980525409182 114497903389248618))) (.seq (.seq (.w4 166147449151491190 132368776956677826 267337684995639930 242421717424475774) (.w4 215824368085962006 190351166208543630 133492628197674014 165581711764294266)) (.seq (.w4 71285627443548778 104218225498065422 177545785494275974 169523503991428054) (.seq (.w4 67907914839299002 193307980525409182 132368776976600170 94403203133807858) (.w4 2182472618803781 116745296490463246 222864721268639022 169101145445569138)))))) (.seq (.seq (.seq (.seq (.w4 174588279698559594 117735050232895703 242427150660079226 215824368031306566) (.w4 109147731371559822 96619796986927030 106892886283716506 67626431278548914)) (.seq (.w4 114074599983616974 97888345705222890 134480062518200206 198935852321804886) (.w4 174588387158201038 16677493558121287 45107080233025586 109009025384618731))) (.seq (.seq (.w4 16399982691420658 21747753982428586 71008851174033774 121534219385637006) (.w4 71288595330438434 71567076623583154 67063464145913882 193307980525409182)) (.seq (.w4 178390223489141866 112246567298206902 133068010402153730 169381417761706822) (.w4 212838108510752434 205269000579385710 249461263523584654 108019348845434934)))) (.seq (.seq (.seq (.w4 237919007041853498 99011058674633678 114779262320314490 23434168605148710) (.w4 75087300599678458 67767216014035470 115760009566685058 177686252495375278)) (.seq (.w4 176697989015210718 169383638325726958 260722096419969274 132370451916460870) (.w4 249458368522001543 237923344857369726 165583451127221438 67626431281042026))) (.seq (.seq (.w4 105204805261791958 170365751267367162 68049562935038674 165159546590791562) (.w4 169383638276052342 17634632218647794 167408765135552774 53838890428208006)) (.seq (.w4 218076116419939850 76352323166473282 75088606303292510 114492010571958194) (.seq (.w4 173603117228297314 50315363651224826 46513750655566862 46654492443221506) (.w4 170366210879854882 34050770 0 0))))))))
def a13 : List (Nat × Nat) := [(168,626458415521997401137481375779),(1688,28913305371222113103155039983058149411),(1593,58337054085998077190668323),(670,5131927522638560907101194617741347),(1589,253198662555500050657773724598248730386467),(1233,42041723925122677343070432964506935331),(1722,2676263667172851327288568811519807981877338116),(1825,5131927522638560907100095106113571),(1690,236486678884059286079969518973709210557388156360220684),(259,7073245977600109318207624324506092217783101912908393253323284047174087926839031226403)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 68049562935034893 165159546590791562 169383638276052342 36561727461072114) (.w4 36138028975459717 239472449302236777 130678690048973174 189928691573523438)) (.seq (.w4 90569635529824238 21187857565681542 22596615471171130 166147513501810702) (.w4 177686252495375530 176697989015210718 111821833789705966 174592810889451030))) (.seq (.seq (.w4 111677362970268362 175851592802700534 126454276319808582 190348554704460438) (.w4 71288694117696526 178809042750343090 224972085728580558 494292795462470)) (.seq (.w4 46513750685713710 170366210879854882 68049562935038674 165159546590791562) (.w4 169383638276052342 36561727461072114 36138209185959157 36105743527254281)))) (.seq (.seq (.seq (.w4 46654492474413766 170366210879854882 68049562935038674 165159546590791562) (.w4 169383638276052342 36139514996006130 262551387320287733 229896179770790526)) (.seq (.w4 92538272496425906 77060563268602974 36524807793216586 353203124896254) (.w4 226377673844523022 173607532503827706 67207315475731298 67626431271339890))) (.seq (.seq (.w4 169523503888143286 67907914839299002 193307980525409182 132368776976600170) (.w4 113367450738433266 262547134308260070 124032753191423158 80153858668696618)) (.seq (.w4 68330470873040758 165159546590791570 178814935486502262 36559992236217302) (.seq (.w4 215540165812489701 67063464122844174 178809059930736846 494292858246102) (.w4 114072804731716910 97888345705222890 134480062518200206 198935852321804886)))))) (.seq (.seq (.seq (.seq (.w4 169242157897028302 93803951040203898 111959380037798578 165583060442090042) (.w4 67626431271342694 67063464122845378 176697997605406926 111821833789705966)) (.seq (.w4 177826994286566642 188696117637747670 181625527815966185 79307621302733030) (.w4 134480062518462358 260719609709793878 125365343155327962 23014417094217233))) (.seq (.seq (.w4 108585820823817706 188665352890161522 90566663348226082 224970938930891666) (.w4 46513750700133494 170366210879854882 68049562935038674 165159546590791562)) (.seq (.w4 169383638276052342 112384049312505074 48062361409722511 268003188055018742) (.w4 116323144094647290 249458690727674518 222436702213442574 67063464152864910)))) (.seq (.seq (.seq (.w4 353379235465914 114072804731716906 97888345705222890 134480062518200206) (.w4 198935852321804886 169242157897028302 116320627304994959 208925310530782211)) (.seq (.w4 36099228043254394 44829951814341910 1900057029413435 92116364876775898) (.w4 44826936655681714 46654492441903270 170366210879854882 68049562935038674))) (.seq (.seq (.w4 165159546590791562 169383638276052342 93841885221690610 75648047204604849) (.w4 110690135730493630 67767417935303366 112241550890305410 493270803221650)) (.seq (.w4 114072804731716910 97888345705222890 134480062518200206 198935852321804886) (.seq (.w4 169242157897028302 126459026578379875 222861319701595646 169240392620903494) (.w4 67768281223729862 114073186939111298 97888345705222890 134480062518200206))))))) (.seq (.seq (.seq (.seq (.seq (.w4 198935852321804886 174588279784018638 134055964690126659 238486475205707218) (.w4 212868820642234942 165864290584173966 67626431278551746 112243565230756826)) (.seq (.w4 226377673801663066 169523503888142962 67907914839299002 193307980525409182) (.w4 260721366356659306 223000827928482506 113089879983462582 73259465668891926))) (.seq (.seq (.w4 165580517749491834 75929990309024362 111539877685823366 270289801707326582) (.w4 226377673801663106 169523503888142962 67907914839299002 193307980525409182)) (.seq (.w4 260721366356659306 117272375999140706 92113732024211558 222579900619494678) (.w4 69318274788169782 112243565127600006 46654492441903270 170366210879854882)))) (.seq (.seq (.seq (.w4 68049562935038674 165159546590791562 169383638276052342 219801937299709170) (.w4 165584233014562529 259031205443375722 222863170953350674 73256171327527302)) (.seq (.w4 169098259293342786 75929990305485506 178390223309309830 43981111608151138) (.w4 22596615471171130 166147513501810702 177686252495375530 176697989015210718))) (.seq (.seq (.w4 111821833789705966 174592810889451030 112661554569253578 208650071909794766) (.w4 229898546381392826 222861319701595646 85359638248229958 165864290584172646)) (.seq (.w4 113367450841322178 353044183977078 22596615471170858 166147513501810702) (.seq (.w4 177686252495375530 176697989015210718 111821833789705966 174592810889451030) (.w4 93843469989384906 112664454784943193 105629852505544802 114913802117389234)))))) (.seq (.seq (.seq (.seq (.w4 113226171980650686 22589567530376706 46655896876941322 169101257111836962) (.w4 67626431281697474 169523503888144634 67907914839299002 193307980525409182)) (.seq (.w4 260721366356659306 174588279646784610 45114785511151759 132368776915256826) (.w4 22166817002065014 55670096927986546 275954455683469930 214475653978745))) (.seq (.seq (.w4 117727589841051022 165583000178983530 178390223400669802 169381417778353078) (.w4 249460421687283431 224970938930891762 97888345705222890 134480062518200206)) (.seq (.w4 198935852321804886 117698428250165966 71286911551870678 134480062517938054) (.seq (.w4 260719609709793878 205728467632198618 22875642211796389 205689486371524326) (.w4 165861992826996078 126174583653601894 94371235724725966 169242157811439846))))) (.seq (.seq (.seq (.w4 177686252495375530 176697989015210718 111821833789705966 260720236752737814) (.w4 181627486333343447 23011290279513362 221172813580143738 79307621302733030)) (.seq (.w4 134480062518462358 260719609709793878 132369060416918490 221207027202595046) (.w4 117873189328591025 112379586700578274 79307621302733030 134480062518462358))) (.seq (.seq (.w4 260719609709793878 112243599582106586 268287115511139846 219621514171451182) (.w4 74442541303306 110549913450387494 165585779178933314 165723454314844766)) (.seq (.w4 178390223309309830 114072778963356790 97888345705222890 134480062518200206) (.seq (.w4 198935852321804886 52570608166575346 94368568353295878 205693008389803714) (.w4 217549012250859662 53697504521815821 173638606 0))))))))
def a14 : List (Nat × Nat) := [(670,626455996415839954479723438115),(1825,479173072071998701045465477031555030949902),(259,594271973725836745703772487715),(1340,4077242228388306216690699470086179),(890,479146154191003195837878974170901911011363),(256,76168082668424519852777488),(654,27406188944334637303694140553805256615640418328611),(666,326692342427574868281975417587893465882659),(1960,61313237726384640060339557942318981155),(1560,8892235973166648770595),(1571,477892914688289843089798193187),(1461,497710232809915352948207378467),(1545,3914940856458752307655552904060963),(1324,85949877925038154361512692831140387594139417452790401670985172264493802446893)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 225396857922720945 21042004760532246 211121322657558 50033708313149442) (.w4 133493323825874314 165584293001496942 114495098744804038 133772445235742166)) (.seq (.w4 176138346277964410 170366210879068494 68049562935038674 165159546590791562) (.w4 260722268218660214 169241998905773762 224271937426887362 63965829683973810))) (.seq (.seq (.w4 2047026529240466 47927392082267414 132930412697028054 169239709728837338) (.w4 168960416543740506 169523503888143286 67907914839299002 193307980525409182)) (.seq (.w4 132368776976600170 94406514451356914 73261978232884953 42996649278118382) (.w4 70388175536602 165437555384196530 170366210795049670 68049562935038674)))) (.seq (.seq (.seq (.w4 218076593125001098 117869040423339954 71286417746498590 134480062517938054) (.w4 260719609709793878 177544398322996186 133455671002206926 20199911994234830)) (.seq (.w4 117867708815710842 127723327396713502 104218285682528866 134480062517938054) (.w4 178389935650050646 111819974124573622 94371330215449974 76352323166443663))) (.seq (.seq (.w4 196263794078029883 121779390010035274 75090109496760270 224970938930891666) (.w4 97888345705222890 134480062518200206 198935852321804886 204955606605959886)) (.seq (.w4 128145574199757138 167413519508903974 50320929927924926 492591952101978) (.seq (.w4 2047602079499562 165582819902955130 114074599914279530 97888345705222890) (.w4 174590925304301454 69318382111234102 134480062517938054 193310896787100246)))))) (.seq (.seq (.seq (.seq (.w4 210193365181437707 67204377741695106 224975568913631090 97888345705222890) (.w4 169383638235154318 176697980425013774 111821833789705966 219624910601952498)) (.seq (.w4 270574850125792982 34276315086657874 219346035070013134 45253968095807574) (.w4 67767216017578038 94368379538966402 168822526621192882 170366210882736994))) (.seq (.seq (.w4 68049562935038674 165159546590791562 169383638276052342 234792052921536178) (.w4 34132910529120298 1759727740716026 259173219645328766 169238210772536874)) (.seq (.w4 67626431265837758 169523503888144634 67907914839299002 193307980525409182) (.w4 132368776976600170 94371330079268082 117698058846147426 67767276162847774)))) (.seq (.seq (.seq (.w4 165159546590791554 178814935486502262 234793573263282894 34129942694529066) (.w4 170369595243695198 68049562935038674 181204685435897738 176697980425013226)) (.seq (.w4 111821833789705966 34169469335837938 218217055582096673 218073779844487258) (.w4 90566865188099102 178809042750343090 169523503991428046 67907914839299002))) (.seq (.seq (.w4 193307980525409182 260721366356659306 217938999599727563 127162907148488242) (.w4 35537261737086486 67767276092988026 56085257266202498 493227778706574)) (.seq (.w4 114072804731716910 97888345705222890 134480062518200206 198935852321804886) (.seq (.w4 169242157897028302 20163500440883810 213572508100134354 75088511810738234) (.w4 224970938930891742 97888345705222890 134480062518200206 198935852321804886))))))) (.seq (.seq (.seq (.seq (.seq (.w4 234859594503492302 2185333096120893 234826308376532982 189926282173942370) (.w4 226377673801663066 169243162928550514 69315388570407522 170366210788099974)) (.seq (.w4 68049562935038674 165159546590791562 169383638276052342 94371330215448242) (.w4 5248805650240354 120547025353506870 93558808101326314 112666520604574805))) (.seq (.seq (.w4 71427902669259238 170926716912733682 113084859033128110 67626431252203606) (.w4 111536514726299650 46513750675490198 114071584904911138 73257262313182050)) (.seq (.w4 97888345705222890 134480062518200206 198935852321804886 220994079641113294) (.w4 39061020403764354 31599094508755890 125752813689963462 76356781342530526)))) (.seq (.seq (.seq (.w4 10908355877997662 352021992375702 116743170415722510 181202387653957686) (.w4 207521277134967410 166005032419267426 75085625592975966 67626431246043662)) (.seq (.w4 114074599983354842 97888345705222890 134480062518200206 198935852321804886) (.w4 111542416071791310 221207027306925206 208646476950214793 115617725964420182))) (.seq (.seq (.w4 126741527851637586 73260556598709750 166003546388367482 90566865276179038) (.w4 94086470665574650 181203078997415990 67626431247879662 10908149798605786)) (.seq (.w4 226377669506565214 170366210842628722 68049562935038674 165159546590791562) (.seq (.w4 169383638276052342 177544196455996658 258186784668881610 175853418185956274) (.w4 1903780807247214 33991502949188058 46513754934150550 181206424821105966)))))) (.seq (.seq (.seq (.seq (.w4 125472541119419234 165301344889015814 104921861363795946 178390223308785526) (.w4 169523503888143286 67907914839299002 193307980525409182 132368776976600170)) (.seq (.w4 94371330079268082 221032428204098503 219624074145762166 67063464122850226) (.w4 177686252495378682 176697989015210718 111821833789705966 94090967550203414))) (.seq (.seq (.w4 46515597521622791 166142071945627014 35821759250926774 133072430056019918) (.w4 169237338757602502 67626431278551742 169523503888144634 67907914839299002)) (.seq (.w4 193307980525409182 132368776976600170 121497623040040178 33992143012305026) (.w4 250163129755932803 229199239794199694 121809900386457322 67768281150721422)))) (.seq (.seq (.seq (.w4 353800288012162 114072804731716906 97888345705222890 134480062518200206) (.w4 198935852321804886 169242157897028302 75789798440605451 74664177636808778)) (.seq (.w4 82686777206049934 96478690249608074 75931055468120150 68330470873565062) (.w4 67344947682019218 224974327762588622 76352958723984482 177686252495374370))) (.seq (.seq (.w4 176697989015210718 111821833789705966 76393228389520918 134056445580220137) (.w4 64112259079407738 166147513501679626 48912262442981506 90569738617423110)) (.seq (.w4 169523503888144634 67907914839299002 218072813456397846 67767216072232010) (.seq (.w4 165159546590791554 224271087074610282 24559458562804338 132370357443953606) (.w4 121669803012560327 235249010388831870 235281398748480058 0))))))))
def a15 : List (Nat × Nat) := [(670,58336537437535380766580771),(313,745298240187236460870442221603),(1550,124528694459202533965668492),(1461,58491548946890461564862549759893839884),(1922,60755643594961693196967952),(242,4077242228086000916206769926332432),(664,3925301410738165975797816015018349265267556387),(1571,58336537437535380766588963),(241,58336537437535380766556195),(1473,4077242228388343051610608101556259),(432,21269960367442250955815246888473722909),(1393,3914938380578046407975012927823889),(1671,18640061557667006092799646889603620651629593941044597335156357769863242554359518761230848016060600594643411894282)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 229194171839090393 133490901517801422 207382674252301542 165864290584040034) (.w4 67626431278549518 224974327762326478 177686252495375530 176697989015210718)) (.seq (.w4 111821833789705966 260720236752737814 2463655622678758 2504839991067338) (.w4 48909960153466561 174590397164623090 127723061110179066 24559458371964458))) (.seq (.seq (.w4 67063464122847946 178809059930736846 170366210891518902 68049562935038674) (.w4 165159546590791562 169383638276052342 94371330215448242 24594913530678394)) (.seq (.w4 114775023179732673 116883525858303230 165581054518696114 104218156741628522) (.w4 21187857565681542 174591762803130382 177686252495375530 176697989015210718)))) (.seq (.seq (.seq (.w4 111821833789705966 166148561588131350 220993117483245066 39061020403764354) (.w4 118293387335637938 218217055579865986 34135496086329434 165864196109437554)) (.seq (.w4 69315976896382954 178390223309309830 177686252495378682 176697989015210718) (.w4 111821833789705966 111542416106264086 213573048178805910 20063061451410994))) (.seq (.seq (.w4 67768362825224802 169523503991424898 67907914839299002 193307980525409182) (.w4 260721366356659306 80155542389299127 68330470873040758 165159546590791570)) (.seq (.w4 178814935486502262 47926931332109270 248619621624385054 24703331388692850) (.seq (.w4 110415077246175858 120690520263562482 2470566225972474 32582684922020958) (.w4 46513754934149722 169242157865043246 104219372239131230 178390223309309830)))))) (.seq (.seq (.seq (.seq (.w4 170366210934641590 68049562935038674 165159546590791562 169383638276052342) (.w4 166144034638732530 181203112470879754 33988853161594414 71290381970249870)) (.seq (.w4 134480062517938054 260719609709793878 132369026065568730 67207964135037159) (.w4 67626431247878002 193307980525409182 190528544096980074 141938067086316457))) (.seq (.seq (.w4 145034386372628442 147849213452554290 150382531195113574 148975182081101954) (.w4 148130791509921946 146723450985058498 144893876519768922 143205048132899042)) (.seq (.w4 141797707607511298 140671842059096346 139827447192949050 138842323428381022) (.w4 137997928562233726 137153529400988054 136027655262900650 73258005334003566)))) (.seq (.seq (.seq (.w4 116323663886356726 135042510052596702 203437605184675266 51721359937442614) (.w4 355015687864358 46516881883463694 154182658099578158 24981533540948258)) (.seq (.w4 174586222406599350 117871239365070090 166004920648799526 225959086414697066) (.w4 134761455952662266 67626431278551642 178809025569949890 224974327762326478))) (.seq (.seq (.w4 159812569998758318 170366210882474942 68049562935038674 165159546590791562) (.w4 161363486930441590 180500791801483766 132368776976601618 112104253609284298)) (.seq (.w4 118297098238332719 33285487622950150 46654492441908502 117730493314177314) (.seq (.w4 90569635529822922 114074599880198022 97888345705222890 134480062518200206) (.w4 198935852321804886 24456559786005198 131385684578078337 20203107449900770))))))) (.seq (.seq (.seq (.seq (.seq (.w4 226377673801663066 165864183213396594 224970938930891278 177686252495375530) (.w4 176697989015210718 111821833789705966 112105366059685398 130400522252752535)) (.seq (.w4 203440040210662374 176697980425013774 224974044282949358 203479180396661866) (.w4 190069467918305025 226381320352367874 70388114589086 203436664354832990))) (.seq (.seq (.w4 73256188597177410 71288599625142986 169523503888140398 67907914839299002) (.w4 111537953635243542 67771966349970546 165159546590791554 69459849883749482)) (.seq (.w4 40292315653276342 265220735256560794 133071004055700738 114495111597329886) (.w4 267895082562133443 165582819997848854 201860923616989802 20197519804666754)))) (.seq (.seq (.seq (.w4 112102471248184786 267893832726676730 34976982115652298 50314924626513558) (.w4 46513754934150714 169241900167005486 34976973614584674 268039638384184974)) (.seq (.w4 203443570746787970 216526745578441030 67626431344083638 114074599983354842) (.w4 97888345705222890 134480062518200206 198935852321804886 203474644973982414))) (.seq (.seq (.w4 216807116778180197 41310110118512130 493107563660810 267475103584681986) (.w4 185710213337776730 76215360853967422 125051509841922082 133492056810522066)) (.seq (.w4 131244315763217702 136732678436228374 165441970744659062 71288694114685638) (.seq (.w4 67626431252204046 169523503991428022 67907914839299002 193307980525409182) (.w4 132368776976600170 224268591562431730 244394631164824690 203583144386960218)))))) (.seq (.seq (.seq (.seq (.w4 47924621675797426 50596851539576358 70388072253154 189925878358016610) (.w4 169101141147587170 67626431252206186 111537953687016382 227929737707195506)) (.seq (.w4 168960519574983258 132930631576913166 170368147868682274 68049562935038674) (.w4 165159546590791562 169383638276052342 99015378271706354 34552125105442522))) (.seq (.seq (.w4 67767392028003470 177544054627698562 97888345705222890 134480062518200206) (.w4 198935852321804886 74626705204515534 35117372871084798 267336655208123534)) (.seq (.w4 76210000743563754 52430965850572834 165582699613455630 67767392165499498) (.w4 177686252495374210 176697989015210718 111821833789705966 112100903673730582)))) (.seq (.seq (.seq (.w4 224269192908967618 263074201992762294 37788541881353074 106334785393593238) (.w4 99011943590598618 130537948321749958 113083587685450726 67626431281039446)) (.seq (.w4 224269192875022586 170364965288350646 68049562935038674 165159546590791562) (.w4 169383638276052342 254632422417174194 212259609971782 20899519188894294))) (.seq (.seq (.w4 248897621856654671 22167814599546114 165296817876041850 168960416547017310) (.w4 102249497235133030 115053534710006754 132930154908942942 169382629008805422)) (.seq (.w4 224268591579075510 128951375594196082 170369595281185142 68049562935038674) (.seq (.w4 165159546590791562 169383638276052342 73260422299622642 256495346140778114) (.w4 249460421677092486 34552125020767338 39795588627366834 0))))))))
def a16 : List (Nat × Nat) := [(668,60755016473265559994433571),(1593,7121159355167893159971),(1353,497705094985921046548291280912),(173,33400748050066986291691957173782601744),(1185,72542633429225173565153315),(974,326692342184185956362812079423196940754976),(971,433327073274016149343326986256),(726,2687456242096997611310002509108084154434953251),(1363,409728883057777389886845016178319253815312),(148,409728882753541245832069959819110484525072),(151,3225220068950001796773807776882704),(929,42374254030573640375602162378163519523),(282,260956717598006947640168345873903835218172079989025202697611179596465884914088205781671687780028087902243)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 50315363668531449 189928691585056778 165864183160177242 493270803221650) (.w4 114072804731716910 97888345705222890 134480062518200206 198935852321804886)) (.seq (.w4 169242157897028302 41770427620295787 221029271391503449 208649736821214878) (.w4 67768281298701242 169523503991424898 67907914839299002 193307980525409182))) (.seq (.seq (.w4 260721366356659306 256324897092471906 35539916046666494 90285712387015662) (.w4 130115753144944682 41735410579211342 169104340849067114 177542405355145742)) (.seq (.w4 353044216480386 21186788161160490 166147513501810702 177686252495375530) (.w4 176697989015210718 111821833789705966 174592810889451030 165864183160181450)))) (.seq (.seq (.seq (.w4 46939270347916395 52426224192523826 20196355819377302 74667793942908214) (.w4 250163129742985982 127160192761400678 33285470443209698 113083785340325114)) (.seq (.w4 352490160330006 226377673844523022 165582819902948602 67768362740683370) (.w4 169523503888140162 67907914839299002 193307980525409182 260721366356659306))) (.seq (.seq (.w4 106508422324227254 17241036008005125 48907430513679874 256497094269409242) (.w4 128567765207287850 34552125018148474 67767392113460146 177686252495374210)) (.seq (.w4 176697989015210718 111821833789705966 224269188699067926 20302932227986126) (.seq (.w4 211748379624930 249458351560262266 165581724770442694 101687987304469190) (.w4 134480062518462358 260719609709793878 112102578653434814 110408629457489094)))))) (.seq (.seq (.seq (.seq (.w4 21048507307852254 22729110812426314 48907430653919866 165864178915021398) (.w4 110408629457357938 21041506511165174 22166160858480714 165582695445889658)) (.seq (.w4 22345497372332638 169238726032824897 105627017727513286 169523503991430066) (.w4 67907914839299002 193307980525409182 132368776976600170 185142001014119666))) (.seq (.seq (.w4 212680394479182 200765546988635878 22310347239921638 249460421677091690) (.w4 115054445115672034 67626431281697474 127582534165664726 106475819279651506)) (.seq (.w4 174590006326923054 170366210882732638 68049562935038674 165159546590791562) (.w4 169383638276052342 11722966374616754 211430514170182 49470754064498690)))) (.seq (.seq (.seq (.w4 73541898341384670 113224437005094522 165438534637657010 111537953540474758) (.w4 168116064630804110 169242157811440838 105205333479197866 127585102433947342)) (.seq (.w4 224269360274803666 97888345705222890 134480062518200206 224974044314407510) (.w4 260722096419966642 195135433363588579 130397206527019774 113083587685450722))) (.seq (.seq (.w4 275917536097142242 133350413083675566 127585102433947334 106890773192576654) (.w4 224970938930891834 97888345705222890 134480062518200206 198935852321804886)) (.seq (.w4 114497903327253198 44227407604291814 44546922137585006 166703570180185394) (.seq (.w4 226384489957756094 44830218050931782 127868132299706994 20621609133215278) (.w4 104221274846855878 178390223309309830 169523503888143286 67907914839299002))))))) (.seq (.seq (.seq (.seq (.seq (.w4 193307980525409182 260721366356659306 44227463416188018 262971504065054062) (.w4 104219612828210882 44830308205397894 226377673801663730 169523503888142962)) (.seq (.w4 67907914839299002 193307980525409182 260721366356659306 17635396794258274) (.w4 44267023227879686 114491439328468102 243127980996658426 105629895489556126))) (.seq (.seq (.w4 113090412588636298 79172497518960122 50313984963707998 354276861346718) (.w4 46655896949817358 110556205771461546 111395957634698306 166144614471504938)) (.seq (.w4 23017367789836194 117449434957152922 112379591096077858 169240250816070238) (.w4 90569631234724450 78885426018061202 79307621302733030 178390223309834134)))) (.seq (.seq (.seq (.w4 178671668323619542 169523503888144634 67907914839299002 193307980525409182) (.w4 132368776976600170 136768498443558130 90568544522409961 170369595222329222)) (.seq (.w4 68049562935038674 165159546590791562 169383638276052342 6263167217802482) (.w4 71993471271403986 129268085392743070 128282871354950714 181625184096815362))) (.seq (.seq (.w4 53832817312992726 110551416734813730 72974571857449578 79307621302733030) (.w4 178671698286544790 12597428989919874 166147513501679626 110413724435157858)) (.seq (.w4 112384672033080662 265648840538261482 67626431278553338 170366210890470086) (.seq (.w4 68049562935038674 165159546590791562 169383638276052342 92819626009926898) (.w4 111259909205232534 6263520470041538 114774709650525758 248476049534160542)))))) (.seq (.seq (.seq (.seq (.w4 49754346457076610 220890896101606782 105631591969917186 106895278671598174) (.w4 224974319173569426 51722395021544630 50315075869148730 46513750649012582)) (.seq (.w4 170366210879854882 68049562935038674 131243035983546250 48065221832807350) (.w4 71286967559982454 134480062517938054 260719609709793878 21570497370590862))) (.seq (.seq (.w4 71707397557388366 110551416892755490 111675697597058370 81142774911928002) (.w4 112384672096914806 69315388570276458 72974571766089606 44828474253838198)) (.seq (.w4 226377673801663106 170366210847216242 68049562935038674 165159546590791562) (.w4 169383638276052342 177544346779852018 265649621102072522 21745584826158742)))) (.seq (.seq (.seq (.w4 165862503788252706 67626431278551654 46654492443220218 114071735228766498) (.w4 97888345705222890 134480062518200206 198935852321804886 131243036041089742)) (.seq (.w4 226905200095728566 23010942302358618 107737800893202610 210336194395837086) (.w4 105631591969921942 48911639592639410 48063362000684342 168960515327855710))) (.seq (.seq (.w4 67626431278549982 51722395024300282 50315075869148730 46513750649012582) (.w4 114071735228766498 97888345705222890 134480062518200206 198935852321804886)) (.seq (.w4 131243036041089742 121217745842148278 76635206920636534 81136345506057318) (.seq (.w4 67767276153409018 165159546590791554 178814935486502262 121071901583938510) (.w4 106615362779810034 204964750 0 0))))))))
def a17 : List (Nat × Nat) := [(296,33617214028461160344747133278279719155174648176685),(282,273618927701553431555541588524541837418531),(360,2687456237277917327325523390865143985173012515),(377,328065601080393183141002972019412957503523),(441,86070109187501242189296852673774436387),(164,497704487644837218095034818576),(1868,4888558419572603185186149109096462),(971,48059524133053128633507856),(163,5760590594049177035856224582836236),(757,10304097980428945274254163816325244),(576,4077239747368595474287689292079120),(1563,4239035252329441954029625415164309605257692475452464751672297862404487386796442350981696085786636)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 107737964087810157 121954769842668670 122091280872971586 205834192496300694) (.w4 81844001449252046 67626431246044126 169661088826853570 775325390539958)) (.seq (.w4 494292801887678 46513750685713710 226377660916368702 174588335488963186) (.w4 105628649874197890 177686252495378682 176697989015210718 111821833789705966))) (.seq (.seq (.w4 260720236752737814 95774378921790854 53835772305279294 265645726736256194) (.w4 67626431278549298 224973915405357982 224273144301161578 177544054624816230)) (.seq (.w4 184051789116673714 53554297486773637 260722096419964414 270257878434778498) (.w4 220044413814375474 249458690657292926 111537953631442030 44827031291234562)))) (.seq (.seq (.seq (.w4 2891180878921858 165440325867733014 46654492463664942 226377669506565526) (.w4 170366210838303346 68049562935038674 165159546590791562 169383638276052342)) (.seq (.w4 177544054722075890 224089406651567794 122096946004560914 49754423767405206) (.w4 168956847476643318 44828384060836538 353379214753794 121531891614549290))) (.seq (.seq (.w4 177686252495375530 176697989015210718 111821833789705966 174592810889451030) (.w4 121989382895504770 80434625042778409 265645726587358566 4577398016514994)) (.seq (.w4 67768281143512358 165159546590791554 260722096419969274 132370451955910914) (.seq (.w4 4611491418672230 80434625042778409 13018920010811691 48065724187083738) (.w4 127582430950006206 24138998366931570 67767628388958926 165159546590791554)))))) (.seq (.seq (.seq (.seq (.w4 111822800168882894 121987647806182774 201607695491209617 23010835000269106) (.w4 35256173215285578 50317154682078590 43982090796598886 11189027647455242)) (.seq (.w4 46513755097071634 228066957700169750 267895276026534782 119984036884579578) (.w4 110412281328242374 165442082364527890 177542517118407366 177686252495375530))) (.seq (.seq (.w4 198934512175352542 81138565905060558 67768281275899262 165159546590791554) (.w4 121992174563038582 35263062339944773 169097417363228126 13019684445950654)) (.seq (.w4 52887276197183510 189787043540569649 50315161817254978 22869852636120554) (.w4 497930754659206 247629468335277354 44833065556187426 133070956862182002)))) (.seq (.seq (.seq (.w4 165723454314974930 177542405355145194 177686252495375530 176697989015210718) (.w4 111821833789705966 114497903361725974 8233504969427202 111957692058900806)) (.seq (.w4 46943994867818054 167690252870157694 187393651520110594 46515150808613234) (.w4 60875872169300866 165582725508433238 165723544509026910 177686252495375530))) (.seq (.seq (.w4 176697989015210718 111821833789705966 260720236752737814 19497470253010018) (.w4 265219816185464258 51902113635828994 11893337924376881 2604023833892002)) (.seq (.w4 50172916746354990 168538277121951118 174586230890110150 114072886279344842) (.seq (.w4 97888345705222890 134480062518200206 198935852321804886 111537953720308430) (.w4 132370451955910914 133774270578464567 106891447651077310 224972098571929478))))))) (.seq (.seq (.seq (.seq (.seq (.w4 97888345705222890 134480062518200206 198935852321804886 169382985460686066) (.w4 40322229039170091 19497259601298974 276478987124543050 57352380000706186)) (.seq (.w4 51722738524292254 211117010257122 50174450049941526 176140704290905074) (.w4 48063241859699602 132933513667875442 165441962158397238 177545493530874566))) (.seq (.seq (.w4 177686252495375530 176697989015210718 111821833789705966 81143118621513238) (.w4 43316001666961198 113226945285262653 40465478940689334 47218937269657158)) (.seq (.w4 51722738566497686 41593290075996162 60870383243427854 174591762990301206) (.w4 166141973200045398 53270460156415310 168960519716146570 177542405355146130)))) (.seq (.seq (.seq (.w4 169523503888144634 67907914839299002 193307980525409182 260721366356659306) (.w4 224269360330509494 76633703554682546 48908133768462466 119700891052610402)) (.seq (.w4 170366210890470090 68049562935038674 165159546590791562 169383638276052342) (.w4 113226059348286706 105203731482875438 33429235972380454 169101136803333098))) (.seq (.seq (.w4 177542405355145742 169523503888144634 67907914839299002 193307980525409182) (.w4 132368776976600170 199813941257903346 250163129756884129 37228963474376942)) (.seq (.w4 257480474223906406 275071612236404270 774058342679710 176140704294700430) (.seq (.w4 48063241859699602 115059277028202830 90569730018841290 224974293300217734) (.w4 177686252495375530 176697989015210718 111821833789705966 81143118621513238)))))) (.seq (.seq (.seq (.seq (.w4 249460919907847982 229050929286713010 132930455589159986 177545399038710474) (.w4 177686252495375530 176697989015210718 111821833789705966 21927820396008982)) (.seq (.w4 9962505249818305 127586678634782209 21890007391731994 250304210854546626) (.w4 169243209970813790 178386830285278098 170366210934641622 68049562935038674))) (.seq (.seq (.w4 165159546590791562 169383638276052342 136728946092481778 76634970589305062) (.w4 209102864597450882 203296322087622961 211430514168994 267050911061835778)) (.seq (.w4 174586346815167686 114072886279344842 97888345705222890 134480062518200206) (.w4 198935852321804886 114497903327253198 92818768247166115 190918514124328418)))) (.seq (.seq (.seq (.w4 128707828483949602 41594024536506698 70710206202794 253546266867728406) (.w4 185847910182094166 209068968659979330 4576109645073802 165301344875513986)) (.seq (.w4 168960416543609454 177542405355145194 177686252495375530 176697989015210718) (.w4 111821833789705966 111542416106264086 132370451955910914 112382009137203331))) (.seq (.seq (.w4 37789654338965202 176697980425014162 178671685491953390 260722096419969274) (.w4 127724328238255298 215363682370393014 213854597223483434 24142558884594714)) (.seq (.w4 189224776661015934 248897755001461682 774058354738698 16824179554321806) (.seq (.w4 227928075509630294 169101136855633602 90569631238001258 177542405355146130) (.w4 198269135884720378 0 0 0))))))))
def a18 : List (Nat × Nat) := [(1563,60754905711715987841376284),(586,8722067550021139770735979599609902),(368,1471314711407613503661536024220244796394501903099990614041),(155,4077195172157969263650762547134499),(70,2596430708916290399875942387548189),(1320,1739632371160714147966462237522157150721515532),(544,28747821270507079620331276600974008336),(32,6125785404793253489588489932791822),(1408,474677502182331326573600111456317275518905525290523481878062441677293358591262804363895398414)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 97888345705223681 134480062518200206 198935852321804886 114497903327253198) (.w4 16818431764568294 114072899123613382 97888345705222890 134480062518200206)) (.seq (.w4 198935852321804886 9894491422528206 53835772349186526 114072899173817330) (.w4 97888345705222890 134480062518200206 198935852321804886 28190364908720846))) (.seq (.seq (.w4 127021207555349826 55663864976442914 239747752421426614 277467589900566530) (.w4 45111435271538114 120686298361299422 7670891074624418 165864196094628554)) (.seq (.w4 72974571857449666 134480062517413750 260719609709793878 251712401791718094) (.w4 45112361873149618 166144313831653854 169238382421547298 177686252495375530)))) (.seq (.seq (.seq (.w4 176697989015210718 111821833789705966 114497903361725974 206113926878958434) (.w4 184299136384308734 34692493117558070 47218954322249086 124203704659282102)) (.seq (.w4 166142071993207874 189785016337760974 112382567505268266 22871111027727266) (.w4 51861788091679090 169243197283703794 104221167605584478 170366210934638702))) (.seq (.seq (.w4 68049562935038674 111537953662764938 239890422663157250 69315388573681794) (.w4 134480062517938054 260719609709793878 132370451955910914 127579046451912063)) (.seq (.w4 170366210882735462 68049562935038674 165159546590791562 169383638276052342) (.seq (.w4 16826381571562738 229050281780383102 53980422469124742 265649622145761498) (.w4 239890422663157250 165723454314973314 67626431246043114 177686252495375530)))))) (.seq (.seq (.seq (.seq (.w4 176697989015210718 111821833789705966 81143118621513238 76670786407173934) (.w4 30049667886026309 17243995371670662 248894924861800450 133071107065447930)) (.seq (.w4 165723454311566890 176697963244619802 111821833789705966 178530673138408690) (.w4 74626730838134450 30086037689273086 128142945632459677 124237385911832010))) (.seq (.seq (.w4 113226532949137341 270289853277477254 56089951571613886 492664982144226) (.w4 22171224835687726 169101141150602082 224970938930893506 177686252495375530)) (.seq (.w4 176697989015210718 111821833789705966 114497903361725974 132370451955910914) (.w4 198652288757894238 42995382190152174 50033708266225670 176279079359022474)))) (.seq (.seq (.seq (.w4 227928436212565450 30048130345799362 112381459490344006 73256188477903922) (.w4 76634962052716014 169101141146931914 67767392074535618 177545785597822850)) (.seq (.w4 177686252495375530 176697989015210718 111821833789705966 260720236752737814) (.w4 270253501825092790 262829568153160850 53839702235354922 67767417875006974))) (.seq (.seq (.w4 22591770852132738 166147513501810702 169523503888141586 67907914839299002) (.w4 198937480059622302 169240426944991950 111823891132517626 249427802459935670)) (.seq (.w4 113224462651034410 176697980425013358 111821833789705966 224091575556316402) (.seq (.w4 115478710770404398 118291321629908162 104219471002798778 114496812345264006) (.w4 46654492463138042 47218846830232982 166147513501417474 169523503888141586))))))) (.seq (.seq (.seq (.seq (.seq (.w4 67907914839299002 193307980525409182 260721366356659306 132369026009207650) (.w4 78468972069491402 105204113758686490 109705608929021146 270289775939751154)) (.seq (.w4 248899614881548390 80155057096824078 68330470873040758 224974327763502994) (.w4 116883173630216450 111399784447809718 226377673801662542 170366210834764402))) (.seq (.seq (.w4 68049562935038674 193307044261857162 260721366356659306 177542680279716706) (.w4 165160491476651698 240594341071392558 48911635359403054 262830766576704418)) (.seq (.w4 118011942461707970 165862559580619422 67626431278551654 44828384206590926) (.w4 50315075869147778 166147513501679626 169523503888141586 67907914839299002)))) (.seq (.seq (.seq (.w4 193307980525409182 260721366356659306 132369026009207650 117270249941570250) (.w4 37789143284653582 116179533475941522 73259925211908210 67767864608623710)) (.seq (.w4 136728946195367810 493270554056934 117731979428955438 177686252495375530) (.w4 176697989015210718 111821833789705966 174592810889451030 169240869329374486))) (.seq (.seq (.w4 248864852397853946 16818432817304454 165862697173716202 224269360330510950) (.w4 226377673801663106 170366210834764402 68049562935038674 165159546590791562)) (.seq (.w4 169383638276052342 76635159607188722 189684114752345014 88596780876499161) (.seq (.w4 46942435727838450 105626635556162846 63122273440696986 48065341979825026) (.w4 67768384161251610 67063464122845058 114496812448682970 46654492474410234)))))) (.seq (.seq (.seq (.seq (.w4 226377669506565526 225537153105990258 169523503888145354 67907914839299002) (.w4 193307980525409182 169385523847826538 177543938752844490 31455805981622751)) (.seq (.w4 259034466415873286 166001360179502002 90569635533099614 134480062517938054) (.w4 260719609709793878 32582152336377058 46513750696853814 174588335530514722))) (.seq (.seq (.w4 116150732355605194 200768574926558710 208646476934486062 67768384216304570) (.w4 68331243999397762 224974301985179538 353379213446326 117731979428955434)) (.seq (.w4 177543938757954730 169523503850132170 67907914839299002 193307980525409182) (.w4 260721366356659306 17246379098671575 167414807108488374 235138599785929242)))) (.seq (.seq (.seq (.w4 201889153314259689 205835021562612990 118293207074014546 109426955773479222) (.w4 226664899846674326 249458832543517926 251007546229459414 225532338446341646)) (.seq (.w4 6404386972965834 2746092614254902 46232279957438466 44831798539519274) (.w4 117871239400329842 166004920701749378 106895278671598174 80152063413259322))) (.seq (.seq (.w4 224974293299693430 177686252495375530 176697989015210718 111821833789705966) (.w4 114497903361725974 224269360330509410 51025647171899058 107737470299446843)) (.seq (.w4 47922749138082738 44830046380300826 47218846830232982 272260534589521922) (.seq (.w4 190491620098117062 67771966349970954 1337596806104962 166147513501810702) (.w4 169523503888141826 95809121905742778 0 0))))))))
def a19 : List (Nat × Nat) := [(1788,39880917068728096674013167168527015971),(368,10871965819530430726067875597525027),(54,33400382919643028159719965213082370083),(213,1020139065009697086803964805260),(537,4442243892072770710935513430614051),(1515,386150659032642361816760479132850409142023515279990809),(1670,5754071400063607553391562014810364145350320200),(782,52291908339462234892951568),(1934,49186790816161678713652344425913016336),(680,1020910587933958465929023131911511484610451576976034661943049939637541743530106896)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 134480062544152457 198935852321804886 126317223948653262 110132249459495862) (.w4 76217000444137262 274058726861768738 249460387221408630 126596293546411778)) (.seq (.w4 112381433630367290 107600417832242698 116748612158949254 46654492440199206) (.w4 114071584904911138 97888345705222890 134480062518200206 198935852321804886))) (.seq (.seq (.w4 126317223948653262 136730509519293498 175859086477595338 83567941189440386) (.w4 212867759787023873 169523503844886406 67907914839299002 193307980525409182)) (.seq (.w4 260721366356659306 187538812939963043 262968523230087542 126735570885482090) (.w4 53839702243220602 110556892803044218 198653200415001250 125470020109012322)))) (.seq (.seq (.seq (.w4 22589709105174538 351845869617230 46655896919539726 166141973113149730) (.w4 110130935193865462 165582819875555586 165723544506143326 169523503888143286)) (.seq (.w4 67907914839299002 193307980525409182 132368776976600170 202560603958746354) (.w4 167553342154016150 226376411288372522 174585586599796138 125468001451967762))) (.seq (.seq (.w4 169240671713037830 114073152570593990 97888345705222890 134480062518200206) (.w4 198935852321804886 81173724643529422 212654626115277 114916220328023790)) (.seq (.w4 43847340573656466 37789143235369890 270153518328384658 165864294761955422) (.seq (.w4 67768384299930302 169523503888140162 67907914839299002 193307980525409182) (.w4 132368776976600170 174591698441805042 136727000388797702 50318761139280803)))))) (.seq (.seq (.seq (.seq (.w4 175852146682823230 226376411081540906 166140667529993642 24840697354980906) (.w4 114072796085162698 97888345705222890 134480062518200206 198935852321804886)) (.seq (.w4 81138540271440590 45252430536448230 23293266809163566 169385163007397410) (.w4 132370451955910914 121670679101217699 189925856895894994 2041451659074994))) (.seq (.seq (.w4 248898304875236910 169382629008804098 136733314090865590 130541259730225411) (.w4 238480689810443994 24840697372284182 165581711768879162 67626431265837674)) (.seq (.w4 169382607505003422 111819974124573622 136733314210403702 167413423962949890) (.w4 175851502456210838 774217290547810 2048869300246818 165864183213396594)))) (.seq (.seq (.seq (.w4 24841547689299018 237217105050698222 90565589549125242 134480062517938054) (.w4 111822800161280598 246326806070236534 237217015944779418 165441983633231566)) (.seq (.w4 67767864609018566 170366210934638466 68049562935038674 165159546590791562) (.w4 260722268218660214 246398049828932990 119699555342817209 124905463689318090))) (.seq (.seq (.w4 133070437199448394 114775375500608974 20344424747828346 633960833811378) (.w4 50174458639482886 259171793693640078 24840697371361890 168819679055385290)) (.seq (.w4 72974451507137426 178530960797140854 169523503888144634 67907914839299002) (.seq (.w4 193307980525409182 132368776976600170 81142006173867250 136727537278718818) (.w4 112382387094323907 165864183232667130 178386830285278098 46654492441908182))))))) (.seq (.seq (.seq (.seq (.seq (.w4 170366210879854882 68049562935038674 165159546590791562 169383638276052342) (.w4 189965589768379634 130114043603388929 131661013457505654 103941629751792434)) (.seq (.w4 67626431278549518 169523503948305358 67907914839299002 198937480059622302) (.w4 224972884583846606 113090528500452458 73256884267944843 205691247303396726))) (.seq (.seq (.w4 20203107556986526 189928691638537338 352021981758870 46655896972361742) (.w4 274508533524926102 174585612488610418 165864183213392866 170366210934638678)) (.seq (.w4 68049562935038674 218079582422239114 67767216037761742 165159546590791554) (.w4 110695933971860586 126699992340565806 71427296966804446 75085771537188938)))) (.seq (.seq (.seq (.w4 134480062517938054 260719609709793878 74698657578814606 250163348803750401) (.w4 67626431265836534 224973915405357982 80756090550815850 202596985500139669)) (.seq (.w4 203580313857099570 32019013433236842 118855272185004986 111395957797488714) (.w4 169101141147585122 69319868170703466 45672693026064262 41588934989258154))) (.seq (.seq (.w4 125890214011797526 353851676099990 46373008909993258 114071584904911138) (.w4 97888345705222890 134480062518200206 198935852321804886 126317223948653262)) (.seq (.w4 218111373742511030 33569569680460021 126460486752994282 113089227049992918) (.seq (.w4 224970938930891666 97888345705222890 134480062518200206 198935852321804886) (.w4 218111764669731534 200765654282472973 95493609318193106 114350701848632242)))))) (.seq (.seq (.seq (.seq (.w4 107596127171183998 114496812345264006 353379214229998 126176228730275114) (.w4 177544196455992490 169523503850132170 67907914839299002 193307980525409182)) (.seq (.w4 260721366356659306 31878177320898063 126741347548470098 73261522881021266) (.w4 169101141147585630 67626431265837674 33003282573105402 62276869275189270))) (.seq (.seq (.w4 166147513501679626 169523503888141826 67907914839299002 193307980525409182) (.w4 260721366356659306 169242247966167906 11470356602588687 1901423055274142)) (.seq (.w4 126597195556262790 351845915236406 775475715703154 174593030023878946) (.w4 126312426382099730 81136229453467138 170366210890470090 68049562935038674)))) (.seq (.seq (.seq (.w4 165159546590791562 169383638276052342 224268681892925106 82650567286393930) (.w4 112379664104884422 5283915817094006 185849219993639858 67626431258624282)) (.seq (.w4 112238677494926434 81142027616984010 247627625799024694 166145769828975890) (.w4 177686252495375530 176697989015210718 111821833789705966 260720236752737814))) (.seq (.seq (.w4 5281029513450659 5846277395382998 1907513088213118 177545390448251594) (.w4 177686252495375530 176697989015210718 169383638325726958 112238677494926434)) (.seq (.w4 111823891000794058 45674385360228018 175997947094208302 249182000232731286) (.seq (.w4 492591998895510 775480010932306 51869918478145826 247631323873874786) (.w4 165442082414593298 169523503888143286 230659002 0))))))))
def a20 : List (Nat × Nat) := [(1781,1025081455991781629973975146638),(593,91280319275727553286234147),(971,5866641129523086909456),(152,28580998297992530048483596085617778705),(573,4077229848685608062455149098270755),(576,6346396104072091992099),(1759,12865670827544660298360908699140306085347487407152741230796745641451200516)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 67907914839300989 198937480059622302 17384500856427214 260718673460006702) (.w4 247668694394145898 130395527170037641 113083647813947086 224970938930891278)) (.seq (.w4 97888345705222890 134480062518200206 198935852321804886 5102811158745806) (.w4 110555321052239298 193869410059224538 103239312344419170 249461267689707306))) (.seq (.seq (.w4 226940155637865070 40603124125731930 61151969846428650 41589557801584230) (.w4 196539951890760050 774075670270638 265220576525360326 133072623189034434)) (.seq (.w4 250309180158709118 169101141146931914 107596200067666622 224974293300217734) (.w4 177686252495375530 176697989015210718 111821833789705966 260720236752737814)))) (.seq (.seq (.seq (.w4 110696878725729462 136727000441228402 208645570787711871 37789143284649594) (.w4 132930451391057042 67626431254431854 97888345705222890 134480062518200206)) (.seq (.w4 114495115955475030 222576868471278690 177543754154580862 193307112919862962) (.w4 23996895215650243 40575852217041114 50598578070553754 23996895038343682))) (.seq (.seq (.w4 270993931632581610 114352278202555314 78322729488946566 170369595222329222) (.w4 68049562935038674 165159546590791562 111537953635243542 111823891132514798)) (.seq (.w4 45675214211978166 71242796141355 253541473684229734 232713150116336538) (.seq (.w4 166004912111819086 114073152567579330 97888345705222890 134480062518200206) (.w4 198935852321804886 171527269477061326 60842050420416021 95212606810163526)))))) (.seq (.seq (.seq (.seq (.w4 774754370526130 100562169010134462 169523503888143050 67907914839299002) (.w4 193307980525409182 260721366356659306 40711388377186798 1900976378676046)) (.seq (.w4 175854040875470362 226377660916370506 169523503888143202 67907914839299002) (.w4 193307980525409182 132368776976600170 29806328012152050 29766212885224961))) (.seq (.seq (.w4 208649242909674142 781669036786846 75933039915376150 97884986946029746) (.w4 134480062518200206 169383638329791062 222576868366290102 110695452796853490)) (.seq (.w4 51864833255609718 224269360330513278 775324482375346 36944610795390082) (.w4 127722983917814442 169239898708711758 114073152570593882 97888345705222890)))) (.seq (.seq (.seq (.w4 134480062518200206 198935852321804886 224273144244409038 247631783338117378) (.w4 33430712339498434 130539399897875798 165301344983780738 170366210890470082)) (.seq (.w4 68049562935038674 165159546590791562 169383638276052342 45669845506399474) (.w4 48062872338863163 270252183158980662 33428836441195546 127158869848785847))) (.seq (.seq (.w4 13018915636186482 182190006832398358 45672383829051434 114072899240789442) (.w4 97888345705222890 134480062518200206 198935852321804886 17389036362076878)) (.seq (.w4 167554161649356590 23995842774106262 45669845502856734 55348898893725870) (.seq (.w4 5283933071938198 250305610940881834 112100787620875806 6122168832819694) (.w4 50315075869148730 174591762802999306 177686252495375530 176697989015210718))))))) (.seq (.seq (.seq (.seq (.seq (.w4 111821833789705966 166148561588131350 264945899227681482 65099199448028042) (.w4 167554342914557750 112521114629899602 95211799317912498 91552487185517714)) (.seq (.w4 58476514691451122 212641741342542 46515155093618698 169242157865043246) (.w4 90569734314463834 68330677031995270 224268668974729106 17383555964931146))) (.seq (.seq (.w4 170370286717307998 68049562935038674 165159546590791562 169383638276052342) (.w4 45674385423011506 41624381378072366 113226197773520485 250163344505637378)) (.seq (.w4 227931464241451930 165301344798573726 90569631238001262 224974293300217734) (.w4 247629846367243434 97888345705222890 134480062518200206 198935852321804886)))) (.seq (.seq (.seq (.w4 29105432267657934 50878030309955873 198935568906093991 25550504051839694) (.w4 134480062687153890 193306352817082966 115936043044904178 127966294675103233)) (.seq (.w4 214839093947471350 23999652450473846 114213580771892170 115622059399648894) (.w4 243124971164337070 165864290584560522 67626431281039446 22872077494851834))) (.seq (.seq (.w4 774397869622186 111394252504237478 227927809206587998 494292911067738) (.w4 353744290776366 170366210935948586 68049562935038674 165159546590791562)) (.seq (.w4 169383638276052342 22910191082740978 261704991035297333 127019485418294122) (.seq (.w4 67626431281694830 193307980525409182 262094936683908202 258752420252027766) (.w4 47927297436488578 249463410974330074 32018914653969234 50315552631358490)))))) (.seq (.seq (.seq (.seq (.w4 46513754934150714 165303135983699246 168960416547017326 33005176656435450) (.w4 50876625673198558 169237360330474770 114071138227653726 97888345705222890)) (.seq (.w4 134480062518200206 198935852321804886 62314969923392206 127726909377944857) (.w4 243131623997773610 166003400156976434 67907914839298666 169523344993358750))) (.seq (.seq (.w4 193306352817083318 112947003583569138 119838918564809867 115196819137171158) (.w4 93100870155574370 112945916867054510 207096749566002878 29069951477551970)) (.seq (.w4 50876625673192362 165442082414593298 67626431281039446 114493428057576374) (.w4 17383556069395554 247629846395424558 97888345705222890 134480062518200206)))) (.seq (.seq (.seq (.w4 198935852321804886 33046081941607118 127579312963784389 81142006318826622) (.w4 196541446529549466 169241981723155654 177686252495375530 176697989015210718)) (.seq (.w4 111821833789705966 17384574010594838 177541348853875974 50634484119835342) (.w4 130397176582051785 226096319117853734 90569618395696210 81138565861410694))) (.seq (.seq (.w4 7253111145700222 352137972744194 174592763670103446 170366210882736830) (.w4 68049562935038674 165159546590791562 260722268218660214 132927938599783606)) (.seq (.w4 132368776956674986 43843787640508206 78463578794953014 30752062592454214) (.seq (.w4 67768281266326662 67063464122845058 176697997605406926 178671698376855278) (.w4 260722096419969274 132927938831649026 17385119386375094 214733716844777262))))))))
def a21 : List (Nat × Nat) := [(250,497704792163737935285380735005),(1759,48060557290346590524416035),(361,1327110411946449870278745522208),(1771,35352903391988726290408809976337470188722037563520),(170,91276814259236212593418257),(234,48059524133055879224762403),(359,393703621697971240762624901155),(1525,48059524133053129975685145)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 71428198817923817 166004920649189390 176697963244619802 111821833789705966) (.w4 119702682178755826 26392201470513870 124870276221964898 110552018067723974)) (.seq (.w4 71431080783579218 113224247918532570 119699555301000606 50172921066624982) (.w4 275358039347369426 132931885700684998 247631010296038314 75088602008453614))) (.seq (.seq (.w4 72974451507136622 177545798378653558 169523503888143314 67907914839299002) (.w4 193307980525409182 132368776976600170 136729873805417714 217797633756334338)) (.seq (.w4 113224179320429490 71709695497405218 214841769760461570 111395957634566730) (.w4 70441404441236078 67626431281694830 101684881951229978 169661123187641246)))) (.seq (.seq (.seq (.w4 228913169116500926 226377665211465938 114073152535466850 97888345705222890) (.w4 134480062518200206 198935852321804886 169381568152411378 228949753724998346)) (.seq (.w4 1901813829933965 71749679251930 166145933121226018 105204294154093363) (.w4 115194461122661218 128283034556763278 28784516694088042 67768362825355874))) (.seq (.seq (.w4 136729848138499970 71199826315522 131243036009104674 169523503888143286) (.w4 67907914839299002 193307980525409182 166148561615653994 169384411282214542)) (.seq (.w4 131631722979987122 177686252495379554 176697989015210718 111821833789705966) (.w4 26431420023379478 249465103241907861 205689331895700602 67768281111008714))))) (.seq (.seq (.seq (.seq (.w4 43980643561703298 353379215147022 131243036009104682 169523503888143286) (.w4 67907914839299002 193307980525409182 166148561615653994 175328890974572174)) (.seq (.w4 175292559786443501 67767392077548610 169523503991424898 67907914839299002) (.w4 193307980525409182 260721366356659306 108164590670154846 131524300544216726))) (.seq (.seq (.w4 175712186746477490 196259937315128686 114213692492548862 71749682796794) (.w4 46513750685713698 177544346779851042 177686252495375530 176697989015210718)) (.seq (.w4 111821833789705966 131102040854697494 171102123464135374 114356822319109697) (.w4 131526748560623318 56654348918785362 26532987281936030 75086901129054806)))) (.seq (.seq (.seq (.w4 166004920663612082 67768384237408874 67063464114849666 50314646414104826) (.w4 46232267116184326 251007546028133462 46513750649015390 177544346779851042)) (.seq (.w4 165442082381959794 169523503888141410 67907914839299002 193307980525409182) (.w4 260721366356659306 81135692678501118 240489222852775726 131523192320759033))) (.seq (.seq (.w4 46943247569329074 167692207081853826 47926464349537662 67626431278549746) (.w4 71749682796794 46513750685713698 177544346779851042 177686252495375530)) (.seq (.w4 176697989015210718 111821833789705966 131102040854697494 175324248114795214) (.seq (.w4 112381278918609521 185284706661113454 167548008005180338 115337861413671814) (.w4 197667312131834102 104360861306128046 106895278668057550 67626431281695474))))))) (.seq (.seq (.seq (.seq (.seq (.w4 45250480604648406 50315075869148606 60447041202225162 228208665620057174) (.w4 168822651122286774 226377660916368986 114073152535466850 240453432803529330)) (.seq (.w4 175292559783957194 169523503850132222 67907914839299002 198937480059622302) (.w4 224269360468136654 111819974124569070 105203748837070198 73259083384950430))) (.seq (.seq (.w4 177686252495378682 176697989015210718 111821833789705966 260720236752737814) (.w4 17383555987871974 10491867667470698 8233506004208730 48063710088594814)) (.seq (.w4 17106942899716150 111537953631574378 492759577724166 10907539793970478) (.w4 174591762802999306 170366210890469010 68049562935038674 165159546590791562)))) (.seq (.seq (.seq (.w4 260722268218660214 224265718244774514 12636354401342158 28788742738740605) (.w4 16677450396927682 492759492529334 46513750685713710 259771289503340834)) (.seq (.w4 78466804187203797 49473030514217626 131519468512417266 93105650454170518) (.w4 175292559783955374 106895166860890878 67204596736526214 224974327763502962))) (.seq (.seq (.w4 71749679254710 46513750685713698 177544346779851042 177686252495375530) (.w4 176697989015210718 111821833789705966 131102040854697494 171105044041896654)) (.seq (.w4 142639899095666629 143908477875720174 147567725589630994 149397390250414194) (.seq (.w4 174308003000684710 143064310651883738 141516228335702270 140531100275642646) (.w4 139686705409495350 138701590234861914 137857191073616254 137012791912501654)))))) (.seq (.seq (.seq (.seq (.w4 136027655262900650 135323997885239750 187959693975425482 147001202131670466) (.w4 129270005251375942 72693126857951214 138983490394851442 259734735107852322)) (.seq (.w4 10908596320799878 351845869618622 46655896919539726 155873676952015166) (.w4 131102298352063090 81135692587536582 166003271485558574 165441051622052458))) (.seq (.seq (.w4 174026012613220630 67204377784159990 68330470890735474 177545785597822866) (.w4 159251333745677266 177826693629547222 169523503888143042 67907914839299002)) (.seq (.w4 193307980525409182 161782667287268458 162768413729952258 169240869321774614) (.w4 198376424074810379 167555554067022046 3168107473212874 114494995614204358)))) (.seq (.seq (.seq (.w4 71736736945162 46654492427617570 352176627712422 114073062429754666) (.w4 97888345705222890 134480062518200206 198935852321804886 166148561553658574)) (.seq (.w4 84094657801720522 175998235818662426 71288694063169634 46232267135190918) (.w4 44832438677343498 226377669506565526 121248840328745826 49051015468482842))) (.seq (.seq (.w4 180499584929959570 177686252495375530 176697989015210718 111821833789705966) (.w4 260720236752737814 227221109820330698 104500859127436806 67768384377916406)) (.seq (.w4 165159546590791554 107636950750795126 127299624710117057 104222623495294614) (.seq (.w4 68331153773365126 493940732004242 46513750685713710 177544346779851042) (.w4 177686252495375530 176697989015210718 213469484754341614 0))))))))
def a22 : List (Nat × Nat) := [(190,419261276145564567816440068434970638745620),(218,762632726057944921303184334868),(204,21269960367441041624126725839774744593),(1282,716142716006236195),(1763,316941969423115385533846773777),(39,475407664290806338354399092751),(1409,389329886249258497792981661153021384572938),(764,626473226929678843306933469219),(1516,852707878327190890749247365154843945054934230278204830441611037245454)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 260722268218660785 169241998862520946 53835973218897090 107601637514483930) (.w4 6970450799827890 5560481664275974 166564280027515822 247346438626021018)) (.seq (.w4 224974035693273534 44544783057226934 50314105249529870 226377669506564406) (.w4 169523503888143202 67907914839299002 193307980525409182 166148561615653994))) (.seq (.seq (.w4 131104544687198922 132369026021659342 20027457365413290 128288841359363262) (.w4 68893261916737018 99016736763219010 13869701494672486 165864178915023274)) (.seq (.w4 67626431247091690 72130009396611098 178390223309047678 21184748112646870) (.w4 10907608510038030 174591762802999306 166144086239809170 105204916982976142)))) (.seq (.seq (.seq (.w4 177686252495376030 176697989015210718 169383638325726958 260722096419969274) (.w4 125890712097954219 244819601974953966 166003275583920802 67767215980876394)) (.seq (.w4 67063464116160386 178809034160146434 32584484669428686 174591762802999306) (.w4 170366210890469010 68049562935038674 165159546590791562 260722268218660214))) (.seq (.seq (.w4 169241998862520946 32619883726572866 49758246399579221 64813133143672194) (.w4 94508137774390194 3453439439869866 169099547775405126 114496812345264006)) (.seq (.w4 56085257171305842 65796311300374542 226237297133420554 211331872263298) (.seq (.w4 131243036009104678 169523503888143286 67907914839299002 193307980525409182) (.w4 166148561615653994 58516775639649934 70865167339815485 167409602586155142)))))) (.seq (.seq (.seq (.seq (.w4 49754402432684698 165864178915016986 178809042750343146 123076430469469134) (.w4 46654492441904378 352176627712422 131243036009104682 169523503888143286)) (.seq (.w4 67907914839299002 193307980525409182 166148561615653994 117450598888443534) (.w4 33713098950482055 41735496561401086 131663130898930806 90569635533099618))) (.seq (.seq (.w4 21187857565681542 226377673801664058 114073152535466850 97888345705222890) (.w4 134480062518200206 198935852321804886 169381568152411378 20021693470675658)) (.seq (.w4 128284005227890134 74100544690916858 121248715684120638 111675667550378798) (.w4 165299618405357702 70441288477250146 67204377693194118 67344947682019186)))) (.seq (.seq (.seq (.w4 123080381898888154 7390141920772698 174591762802868230 170366210890469010) (.w4 68049562935038674 165159546590791562 260722268218660214 169241998862520946)) (.seq (.w4 216911880598392074 130115018693088058 26670838553972382 128284842818473466) (.w4 72693015191160890 226665638701503950 166004920647878806 67767250358568938))) (.seq (.seq (.w4 67063464116160386 178809059930737038 224974323460019150 46232267097571510) (.w4 177544346779851042 97888096597904554 166146676002981774 119420923725418126)) (.seq (.w4 67485827002603290 165159546590791546 119458899772642678 119419458998175425) (.seq (.w4 248194145095188690 131102298355598586 177545506373045906 177686252495375530) (.w4 176697989015210718 111821833789705966 260720236752737814 49047316527944714))))))) (.seq (.seq (.seq (.seq (.seq (.w4 78046252710461878 67063464116160498 193307980525409182 118402729872264298) (.w4 119700852467761590 170366210890470090 68049562935038674 165159546590791562)) (.seq (.w4 169383638276052342 91974887581916402 110551433914813030 110413956344386470) (.w4 244820392413038590 118432978233662666 70441228259625654 72974571766089606))) (.seq (.seq (.w4 67485826899576694 165159546590791546 178814935486502262 169523748760523470) (.w4 21710942809691062 165862959107868154 199921421581128294 187535084811650514)) (.seq (.w4 211147054449282 226377673844391950 165864183213396594 170366210879460030) (.w4 68049562935038674 165159546590791562 169383638276052342 78079449814863538)))) (.seq (.seq (.seq (.w4 275922080167169737 93802912575983310 126175051822337502 93840759935404202) (.w4 53695434274577329 52425330913122770 126315793606051086 165441970744659650)) (.seq (.w4 169382723498349254 127544739440956342 125157910142058594 165723544505882162) (.w4 52433023142106675 187538804286102042 1337596749612438 492591946727430))) (.seq (.seq (.w4 46655896919541030 175999326776531234 174587717063611270 112381489428497678) (.w4 169239769848679082 170366210814972610 68049562935038674 110695203769878410)) (.seq (.w4 77765375896392902 178390184706246642 180498004339921882 176697980425013202) (.seq (.w4 111821833789705966 3450449040088306 122375096680779246 125506694822957774) (.w4 270290248413025437 169238197858277742 229090517033751138 127723344680259197)))))) (.seq (.seq (.seq (.seq (.w4 169523503888143286 67907914839299002 193307980525409182 260721366356659306) (.w4 237642239219898979 169523503888142962 67907914839299002 193307980525409182)) (.seq (.w4 132368776976600170 125508163653278962 125471527681989261 196824807075809646) (.w4 93241444568471822 71990165304314478 187113868917937946 72979858876861506))) (.seq (.seq (.w4 72133385240774518 259314270523426686 178812422991841442 67626431247091690) (.w4 193307980525409182 123077117800418410 272364486836950026 259169895312066158)) (.seq (.w4 174586351142897066 129552919038987978 168819782104190386 169523503888143286) (.w4 114492019162155742 177827239172576266 176697997605407646 111821833789705966)))) (.seq (.seq (.seq (.w4 132368776976604402 125187595786161055 71015315213766 165579078874759182) (.w4 28612740494070378 125046119723108170 174590242505559654 165582819987626274)) (.seq (.w4 114073152567579246 97888345705222890 134480062518200206 198935852321804886) (.w4 166148561553658574 126312649689963659 130675786607399831 18366820021243470))) (.seq (.seq (.w4 1337596722746578 46655888287006722 169242213651388706 177545399038841442) (.w4 177686252495375530 176697989015210718 111821833789705966 260720236752737814)) (.seq (.w4 20759808428512467 125049078892924370 70023594337963462 257060452210641990) (.seq (.w4 224971639044903538 97888345705222890 169383638235154318 259312191870798922) (.w4 178812422991841442 70444621283790514 134480062517938054 104676919495823958))))))))
def a23 : List (Nat × Nat) := [(874,7084126238387917553699),(109,316947108021990085007648219165),(841,497699654118666416877843275800),(508,33400768290385721950377407073661247512),(1652,61661636978895915768373263),(684,31572978448503001236289462855574773784),(1688,39880917098444097783122610044537274403),(526,3103582571078853524108876779380760),(1253,72543150010098138967515171),(743,12455241183162778271665135722087923319097497655287813431820308)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 82651284661406621 70019827581520750 212872291086306374 89300635845855610) (.w4 72694355235248202 210198910057515066 70441640573864634 67063464116161426)) (.seq (.w4 72130043757398222 177686535867271038 224974323467621302 67626431247881414) (.w4 193307980525409182 71567386040929386 74137228063347722 219346988608851261))) (.seq (.seq (.w4 70020214073001298 212872290984725574 68471736659418010 224971024866675214) (.w4 67767276218289458 46513750698559362 177543998887500066 177686252495375530)) (.seq (.w4 176697989015210718 111821833789705966 119702304297915926 79700191072293582) (.w4 119136991959386402 212869074053432254 113086001447901274 215547432746814774)))) (.seq (.seq (.seq (.w4 56091476281066962 226377673801663066 119700861108687474 259312191765548366) (.w4 169239013912414370 90566749312062050 80152063413258194 178390223308785526)) (.seq (.w4 114074599983616950 97888345705222890 134480062518200206 198935852321804886) (.w4 180503785365902030 248194178217512362 169381112842751306 116219489428247478))) (.seq (.seq (.w4 248194295444344249 180500890588877514 167548802604113531 33707240652735210) (.w4 215543030590803206 116745317901731282 47225804785388826 21182703588803334)) (.seq (.w4 46232279957438466 44831798539519274 166004920701752162 67626431265837674) (.seq (.w4 169523503888144634 67907914839299002 193307980525409182 132368776976600170) (.w4 27272958745844978 25123241795846717 123501219810181574 165578486243855638)))))) (.seq (.seq (.seq (.seq (.w4 180499868397802090 26248570344342279 634656605804634 259176337834054322) (.w4 174586235182449094 117730673667804870 110831603279793666 169239194322541358)) (.seq (.w4 90569725724529250 67204377693194118 67344947682019186 224974323467359194) (.w4 177686252495375530 176697989015210718 111821833789705966 260720236752737814))) (.seq (.seq (.w4 244851591029787830 16677489030274701 123360469436663046 132930408299433342) (.w4 132369026057179734 15414303707206666 114072899265826030 97888345705222890)) (.seq (.w4 134480062518200206 198935852321804886 180503785365902030 267472212129710554) (.w4 243405548410963410 126315492949036754 165585126161194638 180499868397802090)))) (.seq (.seq (.seq (.w4 3026596886387503 266068304308801070 81844710074810422 176697980425013170) (.w4 224974044282949358 117875603104533610 99016623868580790 253964326110170842)) (.seq (.w4 219346988552881222 198369582297586322 81842249140996670 42997302040533486) (.w4 211293074031022 50033708266881026 45669802496296358 133494895905674126))) (.seq (.seq (.w4 169243785556594102 168960515327857242 67204377714559282 170366210934638450) (.w4 68049562935038674 114495115955472266 67626431247096358 193310896787100574)) (.seq (.w4 166145645272830902 89304286538272467 137291956182650698 3312697701895578) (.seq (.w4 67063464122845210 178809034160146434 46654492474414034 47218846830232982) (.w4 174591762802737154 120262548294275698 169523503888139058 67907914839299002))))))) (.seq (.seq (.seq (.seq (.seq (.w4 193307980525409182 132368776976600170 180503403148156146 24278859586507655) (.w4 24317458591845786 137714357706229777 48907911566396818 24279753142377394)) (.seq (.w4 123641553641870214 67767628462490418 67204596741506946 67344947682019186) (.w4 180502694487200730 46654492474409602 47218846830232982 174591762802737154))) (.seq (.seq (.w4 177686252495375530 176697989015210718 111821833789705966 260720236752737814) (.w4 237042564159836786 249458832559248002 67767628335880850 112104275145590658)) (.seq (.w4 494292795196126 114073062429754670 97888345705222890 134480062518200206) (.w4 198935852321804886 169241900198990542 113229414786436215 53832752888480422)))) (.seq (.seq (.seq (.w4 165723454261890298 22590430675929782 174591762803130382 177686252495375530) (.w4 176697989015210718 111821833789705966 166148561588131350 255615153751265994)) (.seq (.w4 259030957335972606 210194254230786942 118008854393198094 2745723366477038) (.w4 44831798539517966 169241900080501602 67063464116163166 169523503888144634))) (.seq (.seq (.w4 67907914839299002 70446300707362326 111821326892730246 132369026079464690) (.w4 116183836906689546 123077117785607282 223287234610630355 43841039776553618)) (.seq (.w4 3174696191852546 133068676117627334 133493564411284914 168819777839504174) (.seq (.w4 170366210934638898 68049562935038674 114495115955472266 70441297132064170) (.w4 111821326892730246 132369026079464690 244853085635548170 102424290668779201)))))) (.seq (.seq (.seq (.seq (.w4 64676566249838285 63550589000029482 265363847968132814 169101141201721026) (.w4 250583194717194938 216241022769490 123356896205276562 174592763593692170)) (.seq (.w4 170366210882736830 68049562935038674 132927938768865162 114915283948344246) (.w4 67626431278553338 193307980525409182 132368777034140778 198370669016028627))) (.seq (.seq (.w4 5281549202822686 126177156337043794 223281376149965662 7248304961685218) (.w4 266354099816039622 15973801812368338 123361736492516722 165301344895307026)) (.seq (.w4 104221262097879646 224974293300217734 177686252495375530 176697989015210718) (.w4 111821833789705966 260720236752737814 85752418478132406 92120299153857330)))) (.seq (.seq (.seq (.w4 145175153926800894 146864055327985718 148271421623308394 149115790719782958) (.w4 150241639087804418 151367491751317462 151789665583435682 152493327234699146)) (.seq (.w4 153619201372786546 154745075510611802 155163259172622146 136590484830621494) (.w4 136168182316467502 175434036122030366 169242157695964042 67767864664986222))) (.seq (.seq (.w4 67063464116160386 135884125982361998 134619524463922958 135464877106598738) (.w4 170366210891256414 67907914839299002 193307980525409182 260721366356659306)) (.seq (.w4 143487042821099838 15981939588043370 117871415450341082 157560409383439878) (.seq (.w4 159108577603817866 161078953981972922 163049338950324722 164316023591735842) (.w4 141269564089897546 0 0 0))))))))
def a24 : List (Nat × Nat) := [(508,43828283764401927797104664),(825,45944494384163220439195672),(1950,4868204194939120324407045443051537),(118,4868204203403335276339755490017315),(581,2035357631196188231146332461241107036386071676290695692319),(172,6125718551193214975109859572326414),(1739,72540271980249370696376344),(727,149915694034843463088349357),(1396,4215224721079082906204716434002333081348104209),(1886,4888538602861269038457868685434904),(1003,26016472569870103894788625477237205039830408560530717333440821519147060014748936175473947446632472)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 173044926124593093 188804750308479802 85500620637277070 165723445672085842) (.w4 101684881951230146 178386847465670862 168819795013604310 162768061556789694)) (.seq (.w4 235529351618565654 102390034079614930 67768281275894978 165159546590791554) (.w4 162806046186083702 261984490283795985 45669802494729718 126315492949036762))) (.seq (.seq (.w4 166145761269191370 265927265136381122 43981833226230670 174591762803130382) (.w4 177686252495375530 176697989015210718 111821833789705966 260720236752737814)) (.seq (.w4 117270855580717682 118297072404862698 224971402765208826 67626431247096358) (.w4 353800246596534 114073062429754666 97888345705222890 134480062518200206)))) (.seq (.seq (.seq (.w4 198935852321804886 166148561553658574 248194122425537226 175430926464126358) (.w4 265363848093572374 114915283982424290 67768281130142394 165159546590791554)) (.seq (.w4 111819974124573622 116184305175696758 116711530669345990 116782439372364686) (.w4 166569515665788317 43984246945025370 67204377861358386 353800246593394))) (.seq (.seq (.w4 114073062429754666 97888345705222890 134480062518200206 198935852321804886) (.w4 166148561553658574 210195009205408458 15412217615682794 166566371664137502)) (.seq (.w4 46513750698560758 72977552573012258 170366210787575670 68049562935038674) (.seq (.w4 165159546590791562 169383638276052342 116184305175695026 236372594260939378) (.w4 228073335671819822 133772376413504850 64109780788776374 114074599894356682)))))) (.seq (.seq (.seq (.seq (.w4 97888345705222890 169383638235154318 67626431247096358 193310896787100574) (.w4 134480178542351286 109285990702322262 269690169593371570 127724650173629522)) (.seq (.w4 227927959541583578 177545497822433994 177686252495375530 176697989015210718) (.w4 111821833789705966 260720236752737814 73402392572957706 209212691059772838))) (.seq (.seq (.w4 28784598201470298 67626431265840014 86063020743788570 65800284165179286) (.w4 174591762802999306 177686252495375530 176697989015210718 111821833789705966)) (.seq (.w4 260720236752737814 116849308835582578 44826898046851478 250304747790081522) (.w4 109145236019152670 165864294933666162 104218199718695526 134480062517938054)))) (.seq (.seq (.seq (.w4 132370473468760662 180503785422654570 116849257385626854 169101257065568666) (.w4 222829666970571370 230605948959129694 169101257119696122 170366210890470082)) (.seq (.w4 68049562935038674 165159546590791562 169383638276052342 3348023886810802) (.w4 50882977920123053 127720664414224470 3311185819274678 64109355556079954))) (.seq (.seq (.w4 244820963604632082 114073152570853362 97888345705222890 134480062518200206) (.w4 198935852321804886 180503785365902030 219909937377676714 208931087265760338)) (.seq (.w4 104221266389303382 134480062517938054 132370473468760662 3068996978674794) (.seq (.w4 270856290799523465 127722412529226878 774058339139670 45676987977762190) (.w4 70441640729447702 224970938930891666 123502216347847862 227929742006096822))))))) (.seq (.seq (.seq (.seq (.seq (.w4 169523503888142938 67907914839299002 193307980525409182 132368776976600170) (.w4 117907987135536370 181062152569559385 67767864612165546 170366210934638466)) (.seq (.w4 68049562935038674 165159546590791562 169383638276052342 114917799776591090) (.w4 225676460455822418 128708416767595546 268322161312859862 353503786763966))) (.seq (.seq (.w4 261843623992819714 109286742306655958 85364126524574734 176279079331237142) (.w4 169243785663548854 68471736737272410 177542405355145170 169523503888144634)) (.seq (.w4 67907914839299002 193307980525409182 132368776976600170 71568768945691890) (.w4 134305851219971270 15700220784608594 46937473983810742 134337714469143890)))) (.seq (.seq (.seq (.w4 108582307540567406 44861442466974750 167551533987075689 114779605832762594) (.w4 114917513082506126 112381489458118750 44831729996077050 492591966389654)) (.seq (.w4 174591762803131690 165582819902953942 104218199718695530 68331153773365126) (.w4 178671668324403090 169523503888144634 67907914839299002 193307980525409182))) (.seq (.seq (.w4 132368776976600170 71568768945691890 45247258305989830 124911618458451994) (.w4 229761141767473530 176698006221691106 111821833789705966 15697648176667890)) (.seq (.w4 44228846448741810 49048395706859610 177544398324960690 13969577748271822) (.seq (.w4 190636618176469306 114775272251137110 44265447142263646 67768281223860830) (.w4 168396169565505410 132931885899911854 114072899167392694 97888345705222890)))))) (.seq (.seq (.seq (.seq (.w4 134480062518200206 198935852321804886 132368776915524850 110555802047650171) (.w4 134480062517938054 193306352817082966 169382985460686066 130399976780896171)) (.seq (.w4 63550765093166074 216391527052545538 67768281150722758 168256806466684802) (.w4 177544398319459526 170366210882736830 68049562935038674 165159546590791562))) (.seq (.seq (.w4 260722268218660214 133387994163252942 133352663640769125 165723454371074926) (.w4 169381331939823298 117730239879649194 85501337975457030 44402856025196442)) (.seq (.w4 493893335449902 62559778521546758 50033708313150086 259176337834704914) (.seq (.w4 123361736496054718 165442082367016642 114073152570462918 97888345705222890) (.w4 134480062518200206 198935852321804886 114497903327253198 115090265208067082))))) (.seq (.seq (.seq (.w4 196824746877848957 232569109754615682 67626431247879238 193307980525409182) (.w4 177544398399671402 13478992659549618 58025492530794313 115374712345136334)) (.seq (.w4 115336182143458473 249461091575732098 129549268414830398 80153377866318022) (.w4 123076980181240742 115056957664070742 58622294395130550 12456623033483282))) (.seq (.seq (.w4 352137972875270 71681064633750 71565491966248334 114495455187502450) (.w4 177544398319459526 170366210882736830 68049562935038674 165159546590791562)) (.seq (.w4 169383638276052342 169101141235797682 129551402927423763 198369517760613854) (.seq (.w4 16678159125512338 236235487256841730 235527779505734878 10627035640955154) (.w4 40076486 0 0 0))))))))
def a25 : List (Nat × Nat) := [(312,41873278255838364157717243212761161745),(829,3488931017248606754283238004719651),(1638,280421584256738893170746325110975568830480),(508,4722803371620214005784),(954,479159448336903105082018713546539586019353),(817,8891907157611453612067),(1504,128153553339563668967645353),(819,13798732086114506948643),(305,10619295972437995326890202115832255216772091974288019238610052044786575821071060344496509091567408437699657602767399887773706)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 275354422828139717 259176234740161938 174586351115502850 169240886458781382) (.seq (.w4 82829163867869790 80152063413258194 224974293299693430 177686252495375530) (.w4 176697989015210718 111821833789705966 260720236752737814 71568768945687734))) (.seq (.w4 246223801931762886 70441640729447682 134480062517938054 260719609709793878) (.seq (.w4 129973443691710771 262688658958650734 112105378892155186 175993910772702550) (.w4 167553088857638394 49757877051524434 248191031028161810 96480700235321954)))) (.seq (.seq (.w4 67767250338777066 67063464122845058 123080441968923574 165303135880022002) (.seq (.w4 21182402894303938 494292801880798 46513750685713710 169523503888144674) (.w4 67907914839299002 193307980525409182 132368776976600170 169241990305225970))) (.seq (.w4 9929407168613486 137718519401745510 71288702653237614 80152063413258194) (.seq (.w4 178390223308785526 169523503888143286 67907914839299002 193307980525409182) (.w4 260721366356659306 258186698842147950 111960226088031730 67205352640023970))))) (.seq (.seq (.seq (.w4 123080441968920434 168960399421933554 226377669506565526 177686252495375530) (.seq (.w4 176697989015210718 111821833789705966 260720236752737814 56124238337348210) (.w4 122793980532821229 53557789305935346 180499322823842738 165303135839522218))) (.seq (.w4 50315062983856834 114074642810208266 97888345705222890 134480062518200206) (.seq (.w4 198935852321804886 166148561553658574 211283867169264326 120263961338776602) (.w4 196258730490791250 67768362926408166 180499322981123970 227927873593871786)))) (.seq (.seq (.w4 353379329053274 170366210935948586 68049562935038674 165159546590791562) (.seq (.w4 169383638276052342 169101162710634162 92542179652899530 109003914346825670) (.w4 123785795934686658 197669472670909778 71286482061297030 177542405355145170))) (.seq (.w4 165303135839521974 50315062983856834 114074642810208266 97888345705222890) (.seq (.w4 134480062518200206 198935852321804886 166148561553658574 116462863784415942) (.w4 9960933418140134 53554065551596465 44265674813279682 70022610660430486)))))) (.seq (.seq (.seq (.seq (.w4 49899451986283590 9226219030515034 84935377121640914 71286482067983598) (.seq (.w4 178809042750343122 180499322936955854 165303135839522218 46654492463665858) (.w4 226377669506565526 177686252495375530 176697989015210718 111821833789705966))) (.seq (.w4 260720236752737814 44583764292211314 6973680580367877 44543885378002194) (.seq (.w4 71570521278318138 75525006367054 10908690812175650 114074642810208266) (.w4 97888345705222890 134480062518200206 198935852321804886 166148561553658574)))) (.seq (.seq (.w4 127967274062910150 67205352706088106 165159546590791538 127058724143830390) (.seq (.w4 96483616449829621 134480062517938054 260719609709793878 120401675182447963) (.w4 256783615672782178 224970938930891742 177686252495375530 176697989015210718))) (.seq (.w4 111821833789705966 120584799733093910 104923897355636333 134480062517413750) (.seq (.w4 260719609709793878 15693748267195666 24703613675998390 256779226252512498) (.w4 198369702556011430 53552257308105650 261843615574985902 165444491750867390))))) (.seq (.seq (.seq (.w4 224970938930891742 71568768945687734 168960399421934790 50314105249136642) (.seq (.w4 226377669506564406 177686252495375530 176697989015210718 111821833789705966) (.w4 260720236752737814 56089053965259378 122514807780442423 120267599176080306))) (.seq (.w4 48063314759583226 67768045074061850 165303135887492994 46513750685717186) (.seq (.w4 226377660916368702 177686252495375530 176697989015210718 111821833789705966) (.w4 260720236752737814 116465436469695090 46272957602529766 24703099430178197)))) (.seq (.seq (.w4 46238297459851730 10910885542563054 1337596744238650 46655896876941322) (.seq (.w4 67767276201646370 169523503888140162 67907914839299002 193307980525409182) (.w4 132368776976600170 123080441968925938 166180949933492210 23434391789306429))) (.seq (.seq (.w4 110555256487877834 121673612613847202 71288599625011810 178809042750343122) (.w4 169523503888143310 67907914839299002 193307980525409182 260721366356659306)) (.seq (.w4 110728597120683446 48098503378803745 67204596893158881 165159546590791538) (.w4 177548298091304310 31174910652224439 99012535091039442 238132322)))))))
def a26 : List (Nat × Nat) := [(1201,4722803373819774369827),(902,631410175679206480075953651747),(1878,42374274312984150242080517973050941456),(1180,2596428233036211811101543500349475),(786,15066797550868901896062519188147713586424514645745593808551958),(341,100345012429066379878309917),(1261,497710233142033359697393025059),(820,930969599633477187579786108953),(1816,189339914498591161080642471170506583237583317447761948)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 40 then (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x28245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc42807598e6d1cb2390c7160e121bec364c6950ae315162a0053e8a6514c429845300a5c14b6277845587d70f8a1c84358853e0a7a14f029d85380a6e10e81db82cf04da09380ff81c00270026802e804a else 0x28a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a1413) else (if page < 3 then 0x29245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a1453 else (if page < 4 then 0x29a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a1493 else 0x2a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d3))) else (if page < 7 then (if page < 6 then 0x2aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a1513 else 0x2b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa1553) else (if page < 8 then 0x2ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca1593 else (if page < 9 then 0x2c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d4 else 0x2ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a9614)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a9654 else 0x2da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a9694) else (if page < 13 then 0x2e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d4 else (if page < 14 then 0x2ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a9714 else 0x2f285e4cbc917912f205e3cbc7178d2f185e2cbc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa9754))) else (if page < 17 then (if page < 16 then 0x2fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb1795 else 0x3028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d5) else (if page < 18 then 0x30a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b1815 else (if page < 19 then 0x3128624cc4918913120623cc47188d3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b1855 else 0x31a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b1895))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x3228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d5 else 0x32a8654cca9195132a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b1915) else (if page < 23 then 0x3328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab1955 else (if page < 24 then 0x33a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb1995 else 0x3428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d5))) else (if page < 27 then (if page < 26 then 0x34a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a15 else 0x35286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a55) else (if page < 28 then 0x35a86b4cd691ad135a06b3cd671acd35986b2cd651ac935906b1cd631ac535886b0cd611ac135806afcd5f1abd35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a95 else (if page < 29 then 0x36286c4cd891b1136206c3cd871b0d36186c2cd851b0936106c1cd831b0536086c0cd811b0136006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad5 else 0x36ac6d54daa1b5336a46d44da81b4f369c6d34da61b4b36946d24da41b47368c6d14da21b4336846d04da01b3f367c6cf4d9e1b3b36746ce4d9c1b37366c6cd4d9a1b3336646cc0d979b2d36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b15)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x372e6e58dca9b9437266e48dc89b90371e6e38dc69b8c37166e28dc49b88370e6e18dc29b8437066e08dc09b8036fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b6036be6d74dae1b5b36b46d64dac1b57 else 0x37ae6f58dea9bd437a66f48de89bd0379e6f38de69bcc37966f28de49bc8378e6f18de29bc437866f08de09bc0377e6ef8dde9bbc37766ee8ddc9bb8376e6ed8dda9bb437666ec8dd89bb0375e6eb8dd69bac37566ea8dd49ba8374e6e98dd29ba437466e88dd09ba0373e6e78dce9b9c37366e68dcc9b98) else (if page < 33 then 0x382e7058e0a9c1438267048e089c10381e7038e069c0c38167028e049c08380e7018e029c0438067008e009c0037fe6ff8dfe9bfc37f66fe8dfc9bf837ee6fd8dfa9bf437e66fc8df89bf037de6fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df09be037be6f78dee9bdc37b66f68dec9bd8 else (if page < 34 then 0x38ae7158e2a9c5438a67148e289c50389e7138e269c4c38967128e249c48388e7118e229c4438867108e209c40387e70f8e1e9c3c387670e8e1c9c38386e70d8e1a9c34386670c8e189c30385e70b8e169c2c385670a8e149c28384e7098e129c2438467088e109c20383e7078e0e9c1c38367068e0c9c18 else 0x392e7258e4a9c9439267248e489c90391e7238e469c8c39167228e449c88390e7218e429c8439067208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038de71b8e369c6c38d671a8e349c6838ce7198e329c6438c67188e309c6038be7178e2e9c5c38b67168e2c9c58))) else (if page < 37 then (if page < 36 then 0x39ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc439867308e609cc0397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4396672c8e589cb0395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98 else 0x3a30745ce8b1d153a28744ce891d113a20743ce871d0d3a18742ce851d093a10741ce831d053a08740ce811d013a0073fce7f1cfd39f873ece7d1cf939f073dce7b1cf539e873cce791cf139e073bce771ced39d873ace751ce939d0739ce731ce539c8738ce711ce139c0737ce6f1cdc39b67368e6c9cd8) else (if page < 38 then 0x3ab27560eab9d563aaa7550ea99d523aa27540ea79d4e3a9a7530ea59d4a3a927520ea39d463a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a3a7274e0e9b9d363a6a74d0e999d323a6274c0e979d2e3a5a74b0e959d2a3a5274a0e939d263a4a7490e919d223a427480e8f9d1e3a3a746ce8d1d19 else (if page < 39 then 0x3b327660ecb9d963b2a7650ec99d923b227640ec79d8e3b1a7630ec59d8a3b127620ec39d863b0a7610ec19d823b027600ebf9d7e3afa75f0ebd9d7a3af275e0ebb9d763aea75d0eb99d723ae275c0eb79d6e3ada75b0eb59d6a3ad275a0eb39d663aca7590eb19d623ac27580eaf9d5e3aba7570ead9d5a else 0x3bb27760eeb9dd63baa7750ee99dd23ba27740ee79dce3b9a7730ee59dca3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e3b3a7670ecd9d9a)))))) else (if page < 60 then (if page < 50 then (if page < 45 then (if page < 42 then (if page < 41 then 0x3c327860f0b9e163c2a7850f099e123c227840f079e0e3c1a7830f059e0a3c127820f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda else 0x3cb27960f2b9e563caa7950f299e523ca27940f279e4e3c9a7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f119e223c427880f0f9e1e3c3a7870f0d9e1a) else (if page < 43 then 0x3d347a64f4c1e973d2c7a54f4a1e933d247a44f481e8f3d1c7a34f461e8b3d147a24f441e873d0c7a14f421e833d047a04f401e7f3cfc79f4f3e1e7b3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f359e6a3cd279a0f339e663cca7990f319e623cc27980f2f9e5e3cba7970f2d9e5a else (if page < 44 then 0x3db47b64f6c1ed73dac7b54f6a1ed33da47b44f681ecf3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f5a1eb33d647ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea73d4c7a94f521ea33d447a84f501e9f3d3c7a74f4e1e9b else 0x3e347c64f8c1f173e2c7c54f8a1f133e247c44f881f0f3e1c7c34f861f0b3e147c24f841f073e0c7c14f821f033e047c04f801eff3dfc7bf4f7e1efb3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf3dbc7b74f6e1edb))) else (if page < 47 then (if page < 46 then 0x3eb47d64fac1f573eac7d54faa1f533ea47d44fa81f4f3e9c7d34fa61f4b3e947d24fa41f473e8c7d14fa21f433e847d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f273e4c7c94f921f233e447c84f901f1f3e3c7c74f8e1f1b else 0x3f347e64fcc1f973f2c7e54fca1f933f247e44fc81f8f3f1c7e34fc61f8b3f147e24fc41f873f0c7e14fc21f833f047e04fc01f7f3efc7df4fbe1f7b3ef47de4fbc1f773eec7dd4fba1f733ee47dc4fb81f6f3edc7db4fb61f6b3ed47da4fb41f673ecc7d94fb21f633ec47d84fb01f5f3ebc7d74fae1f5b) else (if page < 48 then 0x3fb47f64fec1fd73fac7f54fea1fd33fa47f44fe81fcf3f9c7f34fe61fcb3f947f24fe41fc73f8c7f14fe21fc33f847f04fe01fbf3f7c7ef4fde1fbb3f747ee4fdc1fb73f6c7ed4fda1fb33f647ec4fd81faf3f5c7eb4fd61fab3f547ea4fd41fa73f4c7e94fd21fa33f447e84fd01f9f3f3c7e74fce1f9b else (if page < 49 then 0x4034806500c2017402c805500a201340248045008200f401c8035006200b401480250042007400c80150022003400480050001fff3ffc7ff4ffe1ffb3ff47fe4ffc1ff73fec7fd4ffa1ff33fe47fc4ff81fef3fdc7fb4ff61feb3fd47fa4ff41fe73fcc7f94ff21fe33fc47f84ff01fdf3fbc7f74fee1fdb else 0x40b4816502c205740ac815502a205340a48145028204f409c8135026204b409481250242047408c8115022204340848105020203f407c80f501e203b407480e501c2037406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c8095012202340448085010201f403c807500e201b)))) else (if page < 55 then (if page < 52 then (if page < 51 then 0x4134826504c2097412c825504a209341248245048208f411c8235046208b411482250442087410c8215042208341048205040207f40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f40dc81b5036206b40d481a5034206740cc8195032206340c48185030205f40bc817502e205b else 0x41b4836506c20d741ac835506a20d341a4834506820cf419c833506620cb4194832506420c7418c831506220c34184830506020bf417c82f505e20bb417482e505c20b7416c82d505a20b3416482c505820af415c82b505620ab415482a505420a7414c829505220a341448285050209f413c827504e209b) else (if page < 53 then 0x4234846508c2117422c845508a211342248445088210f421c8435086210b421484250842107420c841508221034204840508020ff41fc83f507e20fb41f483e507c20f741ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e741cc839507220e341c4838507020df41bc837506e20db else (if page < 54 then 0x42b485650ac215742ac85550aa215342a485450a8214f429c85350a6214b429485250a42147428c85150a22143428485050a0213f427c84f509e213b427484e509c2137426c84d509a2133426484c5098212f425c84b5096212b425484a50942127424c8495092212342448485090211f423c847508e211b else 0x433486650cc2197432c86550ca2193432486450c8218f431c86350c6218b431486250c42187430c86150c22183430486050c0217f42fc85f50be217b42f485e50bc217742ec85d50ba217342e485c50b8216f42dc85b50b6216b42d485a50b4216742cc85950b2216342c485850b0215f42bc85750ae215b))) else (if page < 57 then (if page < 56 then 0x43b487650ec21d743ac87550ea21d343a487450e821cf439c87350e621cb439487250e421c7438c87150e221c3438487050e021bf437c86f50de21bb437486e50dc21b7436c86d50da21b3436486c50d821af435c86b50d621ab435486a50d421a7434c86950d221a3434486850d0219f433c86750ce219b else 0x4438886d10d22194430885d10b22154428884d10922114420883d107220d4418882d105220944108819102a20444068809100a20043fe87f90fea1fc43f687e90fca1f843ee87d90faa1f443e687c90f8a1f043de87b90f6a1ec43d687a90f4a1e843ce87990f2a1e343c487850f021df43bc87750ee21db) else (if page < 58 then 0x44b8896d12d225944b0895d12b225544a8894d129225144a0893d127224d4498892d12522494490891d12322454488890d1212241448088fd11f223d447888ed11d2239447088dd11b2235446888cd1192231446088bd117222d445888ad11522294450889d11322254448888d11122214440887d10f221d else (if page < 59 then 0x45388a6d14d229945308a5d14b229545288a4d149229145208a3d147228d45188a2d145228945108a1d143228545088a0d1412281450089fd13f227d44f889ed13d227944f089dd13b227544e889cd139227144e089bd137226d44d889ad135226944d0899d133226544c8898d131226144c0897d12f225d else 0x45be8b7916ea2dc45b68b6916ca2d845ae8b5916aa2d445a68b49168a2d0459e8b39166a2cc45968b29164a2c8458e8b19162a2c445868b0916022bf457c8af515e22bb45748ae515c22b7456c8ad515a22b345648ac515822af455c8ab515622ab45528aa1153a2a6454a8a91151a2a245428a7d14f229d))))) else (if page < 70 then (if page < 65 then (if page < 62 then (if page < 61 then 0x46408c7d18f231d46388c6d18d231946308c5d18b231546288c4d189231146208c3d187230d46188c2d185230946108c1d183230546088c0d181230146008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ed45d88bad17522e945d08b9d17322e545c88b8d170a2e0 else 0x46c08d7d1af235d46b88d6d1ad235946b08d5d1ab235546a88d4d1a9235146a08d3d1a7234d46988d2d1a5234946908d1d1a3234546888d0d1a1234146808cfd19f233d46788ced19d233946708cdd19b233546688ccd199233146608cbd197232d46588cad195232946508c9d193232546488c8d1912321) else (if page < 63 then 0x47628ec11d7a3ae475a8eb11d5a3aa47528e9d1d323a547488e8d1d123a147408e7d1cf239d47388e6d1cd239947308e5d1cb239547288e4d1c9239147208e3d1c7238d47188e2d1c5238947108e191c2237f46fa8df11bda37a46ee8dd11b8236f46dc8db11b5a36a46d28da11b3a36546c88d8d1b12361 else (if page < 64 then 0x47e48fc51f823ef47dc8fb51f623eb47d48fa51f423e747cc8f951f223e347c48f851f023df47bc8f751ee23db47b48f651ec23d747ac8f551ea23d347a48f451e823cf479c8f351e623cb47948f251e423c7478c8f151e223c347848f051e023bf477a8ef11dda3ba47728ee11dba3b6476a8ed11d9a3b2 else 0x486490c5218242f485c90b5216242b485490a52142427484c9095212242348449085210241f483c907520e241b4834906520c2417482c905520a241348249045208240f481c9035206240b481490252042407480c901520224034804900520023ff47fc8ff51fe23fb47f48fe51fc23f747ec8fd51fa23f3))) else (if page < 67 then (if page < 66 then 0x48e491c5238246f48dc91b5236246b48d491a5234246748cc9195232246348c49185230245f48bc917522e245b48b4916522c245748ac915522a245348a49145228244f489c9135226244b489491252242447488c9115222244348849105220243f487c90f521e243b487490e521c2437486c90d521a2433 else 0x496492c525824af495c92b525624ab495492a525424a7494c929525224a349449285250249f493c927524e249b4934926524c2497492c925524a249349249245248248f491c9235246248b491492252442487490c9215242248349049205240247f48fc91f523e247b48f491e523c247748ec91d523a2473) else (if page < 68 then 0x49e493c527824ef49dc93b527624eb49d493a527424e749cc939527224e349c4938527024df49bc937526e24db49b4936526c24d749ac935526a24d349a4934526824cf499c933526624cb4994932526424c7498c931526224c34984930526024bf497c92f525e24bb497492e525c24b7496c92d525a24b3 else (if page < 69 then 0x4a6494c5298252f4a5c94b5296252b4a5494a529425274a4c949529225234a449485290251f4a3c947528e251b4a34946528c25174a2c945528a25134a249445288250f4a1c9435286250b4a14942528425074a0c941528225034a04940528024ff49fc93f527e24fb49f493e527c24f749ec93d527a24f3 else 0x4ae495c52b8256f4adc95b52b6256b4ad495a52b425674acc95952b225634ac495852b0255f4abc95752ae255b4ab495652ac25574aac95552aa25534aa495452a8254f4a9c95352a6254b4a9495252a425474a8c95152a225434a8495052a0253f4a7c94f529e253b4a7494e529c25374a6c94d529a2533)))) else (if page < 75 then (if page < 72 then (if page < 71 then 0x4b6496c52d825af4b5c96b52d625ab4b5496a52d425a74b4c96952d225a34b4496852d0259f4b3c96752ce259b4b3496652cc25974b2c96552ca25934b2496452c8258f4b1c96352c6258b4b1496252c425874b0c96152c225834b0496052c0257f4afc95f52be257b4af495e52bc25774aec95d52ba2573 else 0x4be497c52f825ef4bdc97b52f625eb4bd497a52f425e74bcc97952f225e34bc497852f025df4bbc97752ee25db4bb497652ec25d74bac97552ea25d34ba497452e825cf4b9c97352e625cb4b9497252e425c74b8c97152e225c34b8497052e025bf4b7c96f52de25bb4b7496e52dc25b74b6c96d52da25b3) else (if page < 73 then 0x4c6498c5318262f4c5c98b5316262b4c5498a531426274c4c989531226234c449885310261f4c3c987530e261b4c34986530c26174c2c985530a26134c249845308260f4c1c9835306260b4c14982530426074c0c981530226034c04980530025ff4bfc97f52fe25fb4bf497e52fc25f74bec97d52fa25f3 else (if page < 74 then 0x4ce499c5338266f4cdc99b5336266b4cd499a533426674ccc999533226634cc49985330265f4cbc997532e265b4cb4996532c26574cac995532a26534ca49945328264f4c9c9935326264b4c94992532426474c8c991532226434c849905320263f4c7c98f531e263b4c7498e531c26374c6c98d531a2633 else 0x4d649ac535826af4d5c9ab535626ab4d549aa535426a74d4c9a9535226a34d449a85350269f4d3c9a7534e269b4d349a6534c26974d2c9a5534a26934d249a45348268f4d1c9a35346268b4d149a2534426874d0c9a1534226834d049a05340267f4cfc99f533e267b4cf499e533c26774cec99d533a2673))) else (if page < 77 then (if page < 76 then 0x4df09bdd37b26f54de69bc9378a6f04ddc9bb537626eb4dd49ba537426e54dc69b8537026df4dbc9b7536e26db4db49b6536c26d74dac9b5536a26d34da49b4536826cf4d9c9b3536626cb4d949b2536426c74d8c9b1536226c34d849b0536026bf4d7c9af535e26bb4d749ae535c26b74d6c9ad535a26b3 else 0x4e9c9d353a527494e8e9d153a1a7424e829d0139fa73e4e7a9cf139d27384e6e9cd939aa7324e609cbd397272d4e589cad394a7284e4e9c99392a7244e469c89390271f4e3c9c7538e271b4e329c6138ba7154e289c4d38927114e209c3d387270d4e189c2d384a7074e0c9c09380a6fe4dfa9bed37d26f9) else (if page < 78 then 0x5bc8b7b946b2d1251b2b9c17482ca75c16a1f9486ada45750b9a9571ab82558ca7e978eadf55922b881481a824533cbda1493289950b4a125793aa6d5b0ab4e9744aac25b3aa15d6cd2f6f594cb4457bc2e134ee09db13b427654ec89d813afa75d4eb89d6d3aca7584eae9d593aaa7534ea49d453a8274f else (if page < 79 then 0x58e4bcb15ae2c875612b6d9583ab9053a4b8f1589a90e555aa20950da84c5ee8ac3d65dae6e5c94ac7d421ab4055a4b55d75cacd85160a2514402ec1527ea341509a86e544ebb2d7b22e5c5b82a7bd455a80c5da49fd9438aa205be2ab2d43ca87a531ea53d5bba86a5a52ae9163ba8835a3ea9c94c32d8b else 0x2eee5614b30d495aae8)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10198 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-10198)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 5, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5061) : wantedMask i=outRhs i := by
  by_cases he0_40 : i<2560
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
        · by_cases he35_37 : i<2368
          · by_cases he35_36 : i<2304
            · have h := outPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := outPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
          · by_cases he37_38 : i<2432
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
  · by_cases he40_60 : i<3840
    · by_cases he40_50 : i<3200
      · by_cases he40_45 : i<2880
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
            · by_cases he48_49 : i<3136
              · have h := outPg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := outPg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
      · by_cases he50_55 : i<3520
        · by_cases he50_52 : i<3328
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
    · by_cases he60_70 : i<4480
      · by_cases he60_65 : i<4160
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
            · by_cases he68_69 : i<4416
              · have h := outPg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := outPg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
      · by_cases he70_75 : i<4800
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
            · by_cases he73_74 : i<4736
              · have h := outPg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := outPg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
        · by_cases he75_77 : i<4928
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1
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
