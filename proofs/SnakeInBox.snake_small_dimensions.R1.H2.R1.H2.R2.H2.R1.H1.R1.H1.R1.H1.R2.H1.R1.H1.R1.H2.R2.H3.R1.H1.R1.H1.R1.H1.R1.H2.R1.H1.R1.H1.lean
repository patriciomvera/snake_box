import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4241080410103040410003fc0f5039c0e603900da035c0d403480d103140c4030c0ba02c80b102b80ad029c0a502880a102680950250093024809102400890220062018405c011c0460114044010c04100fc03d00f003b00bc02e00b002b00a00260094024006c01a00640180058014 else 0x7bc1ee07b41ec07ac1ea07941e3072c1ca07241c707181c006fc1a4068c197065019205f417405cc16e05b016b05a8164057c15d055c151052c14505101430508141050013f04f413b04e813904e013504d013104c012f04b812d04b0129049c12604901230444110043410c042c10a) else (if page < 3 then 0xa9c2a60a942a40a8c2a20a842a00a7829d0a682970a582940a4c2810a0027109c026f09b826a09a42670998264098c262097825c096c25a09642580948250093824108ec23a08e423808cc23208c420e0828203080820108001ff07f81fd07ec1f907e01f707d81f507d01f307c81f1 else 0xd343300c5c3160c543140c4c3060c143040c0c3020c043000bf82fa0be42f40bbc2e70b7c2de0b702db0b642d80b582d50b502d30b442d00b3c2ce0b342cc0b2c2ca0b242c80b1c2c60b142c40b0c2bf0af82ba0ae02b70ad82b50acc2b20ac42b00abc2ae0ab42ac0aac2aa0aa42a8)) else (if page < 6 then (if page < 5 then 0x111044310fc43e10ec43a10e4438108041e107041b105c4160ff03fb0fe83f90fe03f70fd83f50fc83f10fc03ee0f703da0f5c3d60f483cf0f283c90f103c20f043c00ef03b90ee03b70ed839e0e743990e503870da43680d9c3660d943640d8c3620d8035f0d783530d483510d3c34e else 0x1488521148051f147851d146c51914605171458515144c512143c50e143450c142c50a1424508141850313dc4ee13b44ec13ac4ea13a44e8139c4e6138c4dc12e04b712d84b412cc4b212bc4ae12b447e11f447c11ec47a11e447811d447411cc472119045f116c451113444b111c445) else (if page < 7 then 0x188461f185460d181460017f45fa17e45f717cc5f217bc5eb17a85d117345c817085c116ec5b616d45b416cc5b216c45ae16ac5a91670596164c591164058f163458c162c57f15ec57a15e457815dc57615d056d15a8541150053f14f853d14f053b14e853914e053714bc52a14a0523 else (if page < 8 then 0x1aec6b91adc6b61ad06b31ac86b11aa86a81a9c6981a5468e1a246841a0c68119f067419cc67219b866c19ac668199c66519906631988661197c65e197465c196c65a1964658195c656194c652194464b1928648191464218f063718d463318c062f18b862c18a862918a06271898624 else 0x1d3074b1d207431cf873d1cec73a1ce07331cc872a1ca47281c9c7261c947241c8c7221c847201c7c71e1c7071b1c687191c607171c587151c507131c487111c3c70b1c247071c107031c087001bf86fd1bf06fa1be06f41bc86f01bbc6ee1bb46e81b986e51b906df1b786d91b306be)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x1fc47ed1fb07eb1fa47e61f947e11f747dc1f647d81f5c7d61f547d41f4c7d21f447d01f3c7cd1f307cb1f287c91f207c71f187c51f107c31f047be1ef47bc1eec7ba1ee47b81eb07951e447901e3c78b1e287881e1c7841e087741dcc7701dbc76e1da87691d9c7661d947611d7c754 else 0x2458915244c90d23e88f923e08f323c08ed23a88e923908e323848e0236c8da23608d723508d323408ce232c8bb22b48ab22a88a922648952250893223c88e2188861218084620d082b20a8828209c8262094824208c822208481b206481620547fd1fec7f91fe07f71fd87f41fcc7f2) else (if page < 12 then 0x276c9d727589d527509cf26f89b926e09b726d89b026b49ac26a89a626949a0267c99e267499c266c99a26609962650993263898125f497c25ec97a25e097125b896c25a896925a09662594964257895c256c95a25609562550950253c94d24b892c24ac91e247491b24689192460917 else (if page < 13 then 0x297ca5e2970a5b2968a512928a492918a432908a4028f4a3c28eca3a28e4a3828dca3628d4a3228c4a3028bca2e28aca2a28a4a28289ca25288ca222880a1c2868a182854a122840a0f2838a0d2830a0a2820a072818a0328089ff27f89fa27e09ed27a49e327889e127809de27749dc else 0x32b8ca6325cc953214c6f3184c5130fcc2c3004be72f34b9d2decb592ce4b372cd4b322c78b162c44b0c2c18b002be4af42ba8acf2b18abe2ac4a8f2a38a8d2a2ca882a1ca862a14a8029fca7e29dca7429cca7229c4a7029bca6e29b0a6b29a8a6929a0a672998a64298ca622984a60))) else (if page < 16 then (if page < 15 then 0x3d24f463cc4f2b3c98f213c70f173c40f0c3c24ef53bbceea3b74ed83b30eca3b08eba3a58e8639d0e603928e333864dfd378cde1377cddd3724dc336f8db936d0dae36a4da43668d7c35e8d7835d8d613568d553540d4a3514d4034ecd313458d0d3424d0633c8cec339ccdc335ccc8 else 0x43690d1433d0cd43210c5430d0c142f50bc42e90b842d50b342bd0ad42a90a942990a542850a04259092424108c42290884149050412d04640c102e40b1029405500d402d009401cff23fb0fe53f88fe03f30fc63f04fba3ed8fb43e64f933e18f843e08f803d94f5f3d64f543d34f4b) else (if page < 17 then 0x45e917945d517145c116e45b116b45a91684589160457915c4569153454514f453514b451d145450d141450113f44e113544cd13144bd12d44a51284499124448d121447111b44651174459114443d10d443110b442910844190ff43f90fd43d50f443c90f043b90e843990e443790dc else (if page < 18 then 0x47c91f147c11ef47b91ec47ad1e847991e5478d1e1477d1dd476d1d8475d1d547511d347451cf47391cb47291c9471d1c5470d1c246f91bc46e91b946e11b746d91b546cd1af46ad1a946a11a746991a5468d1a0467519b4665197465918f463518b4625188460918045fd17e45f117b else 0x4a1d2854a0d28149e127649d127249c12684999264498926049612544949250493d24e493524c4919244490d242490524048fd23b48e923948e123748d9225488d221487d21d48712164855214484d2124845210483d20d482d2084815204480920148011ff47f91fc47e91f647d11f3))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then 0x4c8131f4c7931d4c613164c513124c293094c213064c153044bfd2fc4be92f94be12f64bd12ef4bad2e94b9d2e64b952e44b752da4b652d84b592d44b4d2d24b412cb4b252c84b192c44b092c14afd2b94add2b64ad12b24ac12a74a952a44a8d2a24a8529c4a692984a592944a35289 else 0x4e913a24e8539d4e7139b4e693984e5d3944e4d3924e453904e3d38d4e253874e153844e0137f4df537b4de53774dcd3714dbd36d4d9d3664d913634d893604d713584d593554d513534d4934e4d293494d213474d193444d0933f4cf533b4ce53374cd53304cb932c4ca93284c95322) else (if page < 22 then 0x524548d52254855211483520948051fd47e51f147a51e147651cd47051b14695191461518145f517945d517145b5169459516145751594555151449510d442510544050c543050b941d507141a505d4165055414504d3fc4fe93f94fdd3f64fd53ba4ed93b24ec53af4eb13ab4ea93a8 else 0x54fd53954e153654cd52f54b952d54b152b54a9528549d526549551f547951d547151a5465513544550d540550053fd4fe53f54f553d14f253b14eb53894d953614d753554d353494d1531d4bc52e94b552d14ac52ad4aa52a54a8529d4a6528549e527549b526949952614975255493)) else (if page < 25 then (if page < 24 then 0x5cb972c5c097015bd96f25b816ce5b196c55b0d6c25b016bf5af96b25ac56b05a956a35a8968e5a1968459916605969657594964f593964958c96265891622587d61e585160d582160257ed5e357855d5572d5c5570d5ba56b9594563958255b95695591563555554e552d548550d540 else 0x63518d3633d8c263018bf62e18b562bd8ae62b589c626d89a624d88261cd86a618585360e581960297f85fd17f25fbd7ed5fa97e95fa17e75f997e55f917de5f257c75f097bf5eed7b95ee17b75eb57ac5e8579b5e5178c5e0d7765dcd7715da17535d4574f5d097415cfd73d5cd9735) else (if page < 26 then 0x67659cd671d9c166d59b266bd9ae66b59ac66ad9a6668999e667199b6659995664198f663198a6625988661197e65ed97965c997065b59696591961658195f6569952654194f64ed93a64e193764d993564cd93264c593064b192b64a1925648d921647991263fd8f163a18dd636d8d8 else (if page < 27 then 0x6b5dad66b45acf6b29ac86b1dac66b0dac26b01abf6af5aba6ad9ab26aadaa96a9daa16a7da9e6a69a996a59a936a49a8f6a39a8b6a1da866a11a836a09a7c69eda7969dda7569d1a7369c9a6f699da636989a586959a556951a526935a4168e5a2e686da1768059ff67e99de67759dc else 0x6ef1bb56ec5ba46e81b976e35b886df9b7b6dd5b716da1b656d91b636d85b606d79b5d6d71b576d55b526d41b4e6d31b4a6d1db466d11b426d05b386cd9b2b6ca9b296c85b1f6c75b1a6c4db106c3db0d6c31b0b6c19b046c09b016c01aff6bf9afc6be9af96be1af56bc9aed6badadf)))) else (if page < 33 then (if page < 30 then (if page < 29 then 0x7525d3574d1d3374b1d287445d0573e1cf17399cd6733dccd7331cca7321cc37301cbe72f5cb872ddcb5729dca57255c94724dc88721dc7771b1c6b71a1c55714dc4d7129c3670d1c3270bdc2d70b1c29709dc23707dc1d7069c0f7035bf76fcdbf16fa5be86f9dbde6f65bd66f21bc2 else 0x7a65e977a09e7479c9e617981e58792de497921e477919e457911e4378f9e3d78f1e3b78e9e3978dde3678d5e3278c1e2b789de1b785de117841e0f782de0a781de067815e0377fddfe77f1dfb7771ddb7751dd37749dd17739dca771ddc57711dc376dddb67691d887601d7d754dd52) else (if page < 31 then 0x817e05e814e049810e04280be02d809201c805e015804e00b801a005800dfff7ff9ff67f4dfb77eb9fa17e65f737db5f697d3df417cc5f2f7ca5f267c91f237c6df187c49f077c09eff7bf9efb7be9ef37bc9ef17bbdeec7badeea7ba5ed97b51ed07b39ecd7b29ebe7ae9e9f7a71e9b else (if page < 32 then 0x86ea1aa861e17785d217185be16d85b216a8592159855e155853214a852213a84d213284c612f84b21278496122847e11c846a118845a114844210e841610483fa0fd83e20ea83960de833e0c7831a0c382fe0be82de0b6829209c826a09982620978246090823e08c81f207481a2066 else 0x8b5e2d58b522d38b4a2d18b422cf8b3a2cd8b2a2c98b222b88ade2b68ad62af8ab22a88a962a48a8e2a28a7a29d8a662958a522928a462908a3228a8a0227f89fa27589d227189be26c89ae269898223f88f623a88d222a888a20788061f187c21e2876e1da87661d687421c687161c4))) else (if page < 35 then (if page < 34 then 0x8f663d68f4e3d08f3e3c78f063c08efe3be8ef63bc8ee23b78eca3af8eaa3a88e863a08e7e3938e4a3708dba3658d923638d8a3618d8235d8d663558d523538d4a3508d3a34b8d2a3378cbe32e8c5230b8c2a3098c1e2fe8bde2f48bce2f18bbe2ee8bb62e78b922df8b7a2dd8b6e2d8 else 0x929a4a4928a4a09266498925e48f923248b921e483920a48191d247091be4679196463915e454914e44f912244190f643c90e243790da43590ce43290c242d90b2429909e4269096423908a421907e41e906e41a903a40590064008ffe3fe8ff23f88fde3f58fce3f08f963e28f723da) else (if page < 36 then 0x9c7270d9bca6dd9b226bb9a8269e99b664398ea608980e5e197525c096fe5bd96aa58195ba54094ea53794ce52b94aa511942e50a941650393ae4e9938e4de93564d193364ca93264c793124c292fa4bd92f24bb92ea4b892de4b692d64b492ce4b092be4ae92b64ac92ae4a992a24a7 else (if page < 37 then 0xa00a8009ffe7fe9ff67fc9fee7fa9fe67f89fde7f69fd67f49fc27ef9fba7ed9fb27eb9fa27e69f8e7e29f827df9f6a7d69f467c79f167c39f0a7bf9ee67b89ed27b39ea67a89e967a49e8679d9e6e79a9e5e7939e4678e9e3678c9e2a7879e067749dce7709d9a7639d727539caa720 else 0xa1a2856a14e803))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2372 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 4, refAt (2368+i.val)<10345 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2372) : refAt i<10345 := by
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
  · by_cases he19_28 : i<1792
    · by_cases he19_23 : i<1472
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
          · by_cases he26_27 : i<1728
            · have h := inPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := inPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
    · by_cases he28_33 : i<2112
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := inPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := inPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := inPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := inPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := inPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
      · by_cases he33_35 : i<2240
        · by_cases he33_34 : i<2176
          · have h := inPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · have h := inPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5291, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2372) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5291, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 55383678499366157 55522637904414242 71152757442030 35395489105380326) (.w4 100426375088379966 141095506143675958 195283167327489966 325459477056004974)) (.seq (.w4 324479924046439695 26820423773785774 66500819281945367 91277905662248546) (.w4 259735018467434246 192318596331807518 201194077406434666 139824324744258722))) (.seq (.seq (.w4 50033248704725722 218355293367895154 279479399733339142 261846209542693549) (.w4 203865426808606594 128712960887301386 50042354257175822 195138486904750090)) (.seq (.w4 120833306680301630 85930392221325510 55241154355201878 95210613879016230) (.w4 132229044377028142 201188549735031842 208477578632307874 333622199840342362)))) (.seq (.seq (.seq (.w4 38079264020045798 113933806606812674 55946216131855910 55522637904414258) (.w4 141234375392433782 51167816037373526 353138686230530 325465344072156142)) (.seq (.w4 121252615736829191 195843921578137006 61862344614289062 30755124899680070) (.w4 296754745967971654 307728842677486858 96759697172008834 192323638440303358))) (.seq (.seq (.w4 223142975196697966 113929013403519370 54820165901157926 55804121475909138) (.w4 202311833927223954 201188549735026350 51167816037240718 353065671786498)) (.seq (.w4 325465344072156142 252555323599651955 20346390966536958 132225741787041198) (.seq (.w4 35395489062921070 117455366446585918 123225513274149491 94090718393993086) (.w4 120125611924328262 51020988132167294 52848312280753018 139684901679339266)))))) (.seq (.seq (.seq (.seq (.w4 223142975196697966 55383678505388814 54678187204740642 95210613879016230) (.w4 132229044377028142 195138667391946666 35114005539791726 218355293367894142)) (.seq (.w4 139931163309450246 114209745497162822 332918194462458058 307866028489379454) (.w4 320248543668936678 95494055949042746 223149125522490482 100417883767770278))) (.seq (.seq (.w4 55101580748850742 55522637904414234 141234375392433782 319128214243317334) (.w4 71929997885454 35395489098302438 40084932223244350 7389952953090333)) (.seq (.w4 287319566062912346 223149125522498446 100417883767770278 55664582241879606) (.w4 325459477131888170 324476419190493098 45388765836386279 287319845519038210)))) (.seq (.seq (.seq (.w4 10627241628733274 319128918520168450 223142975196697966 100417883767770278) (.w4 55664582241879606 141093367386408490 140114071892201390 191051901762642978)) (.seq (.w4 287356666166973746 110270701969678237 97047133314949014 26673866706456138) (.w4 25271216165162306 322365116395356870 73685977508419158 94789737200289574))) (.seq (.seq (.w4 275357171658589734 138276250954959454 56228738225120290 119416568558716682) (.w4 218081373328312170 117304917913046602 287316705723228198 211121288971298)) (.seq (.w4 296748977827284414 52848312032632222 193168093508344366 201194077357935978) (.seq (.w4 64391668274767010 55241154337377038 289612498903830414 130542655787829881) (.w4 117304917741866570 329965181405045794 305049276148065286 218375488738822))))))) (.seq (.seq (.seq (.seq (.seq (.w4 40746288203373166 193168072019480190 138278617543415158 325459704683367798) (.w4 198516507679362390 96619625195048226 210475939837712002 94364574008017234)) (.seq (.w4 332360892513193390 202037351370392718 37792325802986838 201194077259894662) (.w4 119846374740272290 139685451261480794 22457710792909858 212289803453806))) (.seq (.seq (.w4 26248329705357334 94329987870163686 109426414503135122 98906764010528666) (.w4 72692628679631269 223989942659652518 128710487046166018 118293503267250654)) (.seq (.w4 134756830170776270 117586281352076570 64391019612542322 114494166838871794) (.w4 41032870168167930 322360310277152806 119844592249668658 120824810989095522)))) (.seq (.seq (.seq (.w4 40041509853530770 100426370702053254 54820101477172790 66079143549404690) (.w4 73679470378683150 141095506143151654 329965851307085742 332783693566381742)) (.seq (.w4 123217730692744335 25263180171910198 238205004601827806 97749450789948770) (.w4 192178292453739042 223145187104855386 55383678505389146 55804121475909154))) (.seq (.seq (.w4 114493647020170898 93526681927229478 54820101476386334 55664582302434834) (.w4 37797853279356458 202314406598085966 201188549735026350 140114325410096290)) (.seq (.w4 41070094469637378 7397400506076797 329965181405045794 67490206895023110) (.seq (.w4 3870304556586995 3448156530482230 223005132451161282 97749450789948770) (.w4 41028626458414718 289571082512048022 223145157039165274 113929889545653006)))))) (.seq (.seq (.seq (.seq (.w4 37792291314796070 216954146486813690 139832867348352334 54959670769558770) (.w4 120824802398898782 202311833927223954 201188549735026350 325459704878933154)) (.seq (.w4 284539511282245671 133493152188272373 233701928807105770 24419060228096982) (.w4 126874852195500046 4855583119447562 202734402934472826 210479835267530862))) (.seq (.seq (.w4 331085046585295426 73679728138455674 55241154337377038 52855068109505802) (.w4 289576064602674946 322360310277541762 216954146434781066 95210588108425826)) (.seq (.w4 275356175226439214 54678187202776398 40047707704858822 100426353521927426) (.seq (.w4 141095506143675958 324480349141405614 331130057952399022 331086695912905769) (.w4 52855068109507090 139690639504250626 55101580808493078 54678187202774554))))) (.seq (.seq (.seq (.w4 141095506222193846 120827169082642350 139832867348349946 329965181405046002) (.w4 331128962926322694 255371933065617141 120126638483248598 111255314675082434)) (.seq (.w4 55664582291688282 55383365113939498 266771892801963554 284501986102019550) (.w4 119844592156745766 93381000759806562 140112061711058454 223143597918459510))) (.seq (.seq (.w4 40040908618796718 322369372658279682 325465344176100950 494022454715587) (.w4 204143487151445994 120125646345799082 141095227098601122 266771892801965354)) (.seq (.w4 35818844178154974 324480349141410762 84375488502801442 278878138802309474) (.seq (.w4 215822998030583622 269057661580150370 87470537370312245 133493182090776310) (.w4 124355882 0 0 0))))))))
def a0 : List (Nat × Nat) := [(2368,62267059195993093846229057),(1794,13252943814413316532114790034795280368601350634290418856445959651141091358),(284,4056915243874451694325994653057089),(2041,94907539546491856135249931),(1532,8397474716031863516215151495880734),(2057,510091749339534410343984660545),(2021,4315541325971760373814066395952457222209159314),(2352,633887567173310693841526587457),(1530,339762413283315615629643782532788813137225810937749569),(1911,7710878784034227430701269166628938159540196401412624074158122034147867867502294827038),(948,176087468971943119847081005640204509497582897049412921700682956840)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 202597934755548881 3448156530483050 215406935872572026 331088465466953610) (.w4 52848312252829310 289576064760485930 76352336055963522 66079289525210202)) (.seq (.w4 55383365006461574 35818844115633698 239473239780959178 333337963199404054) (.w4 55101581006802822 54678187202774554 55522637904416106 141099264311236214))) (.seq (.seq (.w4 324480349141405614 108301077223743527 321237537043191702 44265584391294710) (.w4 46523676339667906 47640827407565782 774071232955590 4855583046959106)) (.seq (.w4 91268379531739254 3448156530475386 118577216011837654 322360310182251850) (.w4 139824346398135894 49891711587034146 119417028228875442 3167789859275846)))) (.seq (.seq (.seq (.w4 128713149846326806 305613451085547374 203161369998596642 114214697577287562) (.w4 120826438974380654 66079646162297802 55241154355202766 140105872664365862)) (.seq (.w4 93523718378822838 54820101476386334 325459477131888146 141099401814413230) (.w4 57494852550337542 19634298282543634 496693684405482 217651910916642806))) (.seq (.seq (.w4 118579329213997966 258606288148170874 40048652640650754 113937169584164742) (.w4 202311825337026954 223145427574656938 332783693566381742 287316704634184866)) (.seq (.w4 211121288971298 40322216027162046 322365541715477770 262027921299936854) (.seq (.w4 223005733850646337 261985620110415502 331086695946587994 85922566868503822) (.w4 55383678511155030 35818844115633698 119844592267502538 332778058576626802)))))) (.seq (.seq (.seq (.seq (.w4 93381000759806562 132229044376241686 329965181236356130 331128962925399978) (.w4 123217387103131893 118295680910697458 325315466889465154 774844316714182)) (.seq (.w4 11048238580957198 332351885966770482 138282581713813714 62559778701514098) (.w4 132229044376765990 37791672919592874 322359326649943034 12175027848025686))) (.seq (.seq (.w4 110240638507748990 208506516857751994 36943592880019398 120548928042767878) (.w4 262126344564054638 3596947101253978 223142975325146750 55241154355203162)) (.seq (.w4 140105872664365862 216956675955688498 275354573203245666 93389496191094094) (.w4 132229044376241686 329965181236350890 139831531626636294 84909995144586274)))) (.seq (.seq (.seq (.w4 278873521532241722 223600324719745234 310257083763459077 87613199052249030) (.w4 140107474843273654 325459708922105166 128676072443153750 775368497897238)) (.seq (.w4 20336972945358986 65093070606499922 223569714485986914 203162344859178666) (.w4 120129352863652494 120261835522905762 35825582990893094 333337963199398962))) (.seq (.seq (.w4 72271820651170402 76352709613914862 54959679323440670 139828868747953682) (.w4 325459747638939310 329965181405040558 33681618102723590 191623747661267670)) (.seq (.w4 38915253444744998 774071258383690 13299810765701250 57494886911770706) (.seq (.w4 325457746142235890 118581236173841354 37793949301673290 774203325908482) (.w4 2885739146444910 57492387240805418 201194077259894002 289612636249203718))))))) (.seq (.seq (.seq (.seq (.seq (.w4 240172859851476925 46804661947142094 143481871658713130 192600376081450010) (.w4 141093650797765666 322360310332985266 329960194949977686 47358668417893890)) (.seq (.w4 44262706754290402 122096705495302898 3453894765778214 201194077406565746) (.w4 42125798497526790 36802898336482738 289573749690672322 145315874235158522))) (.seq (.seq (.w4 148271443097096242 151227024844722318 154745569430802658 159108556127670598) (.w4 164175247446446538 167271583895327330 170649390961463978 174167922662380298)) (.seq (.w4 178249442972734322 181345762208715746 185145790362096698 188382838496367778) (.w4 190212511747216634 190353227759163062 120545075527355518 97749175772447858)))) (.seq (.seq (.seq (.w4 118577228961745442 202878391791066214 192042249404093782 181064652318512130) (.w4 176136632610657930 198093600587978074 193308878194152806 332777834963079942)) (.seq (.w4 229196160260970130 250023049365228138 35822000898645042 322369389889266542) (.w4 40084902163584598 131382068225836329 77114190005554 30337095919406478))) (.seq (.seq (.w4 207242842927465738 55382012088222834 132507246588003378 253968427941170854) (.w4 322363527208963434 332783693570578006 194720054159414918 261948873305171202)) (.seq (.w4 131945439258149938 329965181405037562 30337695947400198 240177910653424739) (.seq (.w4 122943643147374094 42714951020781106 71156905346366 51158083460071442) (.w4 51018909387523522 37789628425903542 193027347416421722 35823895169799538)))))) (.seq (.seq (.seq (.seq (.w4 55382020779484106 319125688860476962 141099487836837278 324480349141405614) (.w4 26529487056970279 36806532065726206 493369370416226 211459646112595974)) (.seq (.w4 52997751124725666 307586060864521262 253821746075077426 197531389350844022) (.w4 40042802770676438 332778101347259750 333342683554055162 324480349141410762))) (.seq (.seq (.w4 269305119269031254 36249131271524258 101793704845968774 214136024951757550) (.w4 120406236310209714 52990256472198466 140247529317534554 62282362379765286)) (.seq (.w4 253969385827796514 45391883893283886 141233756973501794 194720054011303334) (.w4 120129348545749962 50705996360256830 193168093362848682 67491529510721282)))) (.seq (.seq (.seq (.w4 132508114250964018 120826838211560930 87618314369536683 214134680665525570) (.w4 97603138374666634 281414553014699754 120827177651739698 119278687317074798)) (.seq (.w4 171634578057824786 169382852351300386 167412596232229722 200063753658504086) (.w4 164316483155071946 161501776335016946 159250028058580002 157139025860826198))) (.seq (.seq (.w4 155028010778039434 153479945649198258 151368934861509866 149961590041285902) (.w4 204566490016453918 190353189067495858 116185456121415914 107035337476737382)) (.seq (.w4 169098714444794822 55381874609688630 62282362465095926 325879340112348722) (.seq (.w4 320958016446340926 120829028775433578 202878391903522730 192042249404093782) (.w4 181064652318512130 136681098 0 0))))))))
def a1 : List (Nat × Nat) := [(1861,42207167503097886609679643956558176315),(2368,7600959374510875631681),(2352,39279975327261037493934952712458150395048572092431),(799,5152326318253828064951304131813441),(1304,777482564407821837310735015947),(2185,345764107354192401466459506888001721188417),(284,552183524063966768783223054401),(1237,21925011366671277196186940458427438474182011772993),(234,14094456449848750882881),(1194,39880917031586873549918685111190560784),(1063,2329656641712248756023495018350701877324743329305649086529),(1042,156295498702864671265371561216021593643043183244236263732144131286251664286917099165925402)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 90708951409168457 131240076785913931 145738146809056810 143767744683642910) (.w4 142078838987100138 120971200800821182 192605787895439966 141093650797765666)) (.seq (.w4 255794038141423538 171353834457077406 1760779825125010 149675897266832702) (.w4 634622413181610 51439558482658754 324474589514761130 87478375739597407))) (.seq (.seq (.w4 84938718783803290 55241364754073994 202317890041357358 141093019593936562) (.w4 90708951411139438 207241082081051090 49752284829648062 120120453529010182)) (.seq (.w4 224938259837554606 235672674608024570 191056953819990742 36809667279131954) (.w4 33004519420265506 118575644051575638 319123348096361714 201194077536982430)))) (.seq (.seq (.seq (.w4 90708977301791906 253930929653875826 37651321977375446 201188549716149298) (.w4 97642574930977798 228630633316425093 122091525712710774 90708951411133738)) (.seq (.w4 64850735733085586 214136141091245609 775574496945358 4292641571274758) (.w4 20336972945358966 64813176066211922 76352709563319810 55384245592852126))) (.seq (.seq (.w4 235949386466008114 119278000103164634 141233756903507058 35823637478575402) (.w4 322369389889266542 120129348665677398 10062956026037363 120543963137640982)) (.seq (.w4 70693048615958 11900351505956982 141092894754275906 194289195854139310) (.seq (.w4 322363166303655318 329960194949977686 25793124428875898 227793552730031498) (.w4 131385001766093558 141235964435309798 194720054280135626 75507425657262935)))))) (.seq (.seq (.seq (.seq (.w4 131944167950453878 62560792247472982 55382012067645834 208934695009191446) (.w4 141234375381818306 35823637357595946 120129619122660206 332777835108963730)) (.seq (.w4 322360439116595302 97646702399526486 42152306062729825 120542781944692738) (.w4 325461319671679082 201194077259894058 37793949301679110 54119506657092770))) (.seq (.seq (.w4 127581206914044759 111966819125104318 77196816735215350 101967692762383978) (.w4 85640932841162262 90852987331872286 120120539490880830 194575511329510910)) (.seq (.w4 322360439116595302 329960194949977686 196972287764669294 229051913897186802) (.w4 332777835018783442 91133904006714199 76070783632610898 232148731213579806)))) (.seq (.seq (.seq (.w4 120545552216563086 25263502493158722 25826465172095946 211121265639426) (.w4 11048238590658706 332351885963624754 174166668399673554 118575644119078258)) (.seq (.w4 194434769477108730 324476419359178854 194720054285239346 332777834978288898) (.w4 97604422652592474 75475794263608926 55100498436103482 119557417751222590))) (.seq (.seq (.w4 120547506669028290 43840782071432358 36944902850151506 4573970519752718) (.w4 20346447643476106 12179107878469714 97604422652593666 118575644242153386)) (.seq (.w4 194291768462478666 40043764662867350 37797917857883082 319132324706455222) (.seq (.w4 266735704749446558 37790994376230366 35827846357126838 322369389889266542) (.w4 40049717791495766 37789628632042199 329965181405037562 137822501760738310))))))) (.seq (.seq (.seq (.seq (.seq (.w4 133774605491839030 229894805600928026 123505179770814802 76351309660890146) (.w4 202311825337026166 174166951970802390 11198412112330870 36806531892707346)) (.seq (.w4 211459654654821410 319123348107887478 3592472018097566 329968943683544010) (.w4 301109065402980807 232153043435454558 192046247951273310 196969861106308442))) (.seq (.seq (.w4 120830884205499882 98027330782955166 202311825337027310 202877399595289302) (.w4 49611178007135346 36806532142923778 35819269187372066 633660359642706)) (.seq (.w4 322359326796481986 120129516164290134 319127570060739446 39803680593089950) (.w4 215121372172324277 39762568862573798 633660359642706 332779686255723970)))) (.seq (.seq (.seq (.w4 322359326655054842 55241154340784866 141234375360190070 202882991818610262) (.w4 207236902975769942 333342683554059094 10767940449109099 7389523690595358)) (.seq (.w4 324476419359178854 84797096325191651 232185358823660198 11330374983157189) (.w4 128988977043934562 325884738916912182 105768403850039138 140812150028967698))) (.seq (.seq (.w4 121387679335782074 203020031221765478 253968543900309142 100841449175977322) (.w4 55945610541467174 141234375457703474 324476419359178854 52604306515362678)) (.seq (.w4 140669879435333453 140810530824198822 135047762922639202 128987989189401794) (.seq (.w4 123497487502743882 48204103738261514 51863338599777354 320536082954649602) (.w4 31177023882462678 332779686251793122 194720054011303558 197673548405869910)))))) (.seq (.seq (.seq (.seq (.w4 333344491622045162 98448495237598570 97607622241355302 322359326731079594) (.w4 98068914864592470 120403595187916369 90855993955256686 36103287093792610)) (.seq (.w4 331370713447471714 192744270272603350 35827846347036018 253823726184768366) (.w4 85926264811361778 3590491779304242 100423467286602698 141095506143675958))) (.seq (.seq (.w4 253963789272683942 141233757104442070 241761722976769622 75507975396335101) (.w4 120967145134066986 121389436036516802 57775253749173398 84656668074641638)) (.seq (.w4 119277794086029678 194856951945172326 76357833595885206 58198028887329162) (.w4 106047383301983398 80573880729275374 55946216302251382 141234375457703474)))) (.seq (.seq (.seq (.w4 195001692470711894 88598167052586346 109849846741411070 88633137813201774) (.w4 257201679235483397 107313527034677502 35821232116272494 324476419359187822)) (.seq (.w4 47359647769005434 24283528240497982 114212575770772682 133210736510179938) (.w4 192886609927806514 253826273108497774 100841960257033694 107454758185536346))) (.seq (.seq (.w4 100423467224598038 319129631487235494 80579064815883678 141095506143675958) (.w4 197528056442193366 141237820017153514 40049717791495766 97605101354034434)) (.seq (.w4 237884244561300842 114212528522855626 107351223831829090 20056125052751393) (.seq (.w4 116042145821696654 34693240530997146 332361713033871378 121388787416498386) (.w4 82404309916388502 35823585808029934 116321202771529046 82545830))))))))
def a2 : List (Nat × Nat) := [(284,67405215290291300588216385),(693,67405215290293499611471937),(1237,76774390122063405651599391),(1528,3204935188906474605824139891834911),(696,628940945172263463800436957215),(1717,552183523658007770580881252383),(410,71454077761783206923510496164610031754),(373,1563332545817807514951060669185646395130407746051939385459),(762,201592789634952971328838683937300977810718661070126683546995662892),(629,229633775407081395931052858968724271871836424987554183738688584065377901633316382871496997159611167784135681055433726807920954174606219421246616666453925894)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 322359326674586069 319129631487233398 197668776708871582 100560609885889778) (.w4 197387404941923822 70020532088020018 100419189608089194 333342691898754614)) (.seq (.w4 55382531741781354 141092310824453666 329965181236348018 220612469489116166) (.w4 287458860554198670 101827659606855482 26675576002383074 325315466789978862))) (.seq (.seq (.w4 330099798289089862 30188417047536862 193308835277641042 202876742634120226) (.w4 253826002633299594 102248862742546078 82966894773077542 238199876277438146)) (.seq (.w4 202311842517420838 195001692294942634 121389715213454698 42293137862986731) (.w4 138838724310140286 48593160308856170 206815205913462082 134478902853960370)))) (.seq (.seq (.seq (.w4 12177334164589742 121389358872334026 193027351711520090 100846156491981818) (.w4 322359326650992166 55804121475914354 37793966431999606 52571394285181654)) (.seq (.w4 197390355496241874 141233757030520306 97611350528824918 119707389606823026) (.w4 47359647769005406 24278627682813246 138698446207780042 192745859628732106))) (.seq (.seq (.w4 329960194827556202 319826974230946670 119707166136926778 132929648105266831) (.w4 140955846766008447 43143299946485094 296892464243875650 330099798309012886)) (.seq (.w4 83247145639552230 88597523937823698 192886592679643078 113930662611588466) (.seq (.w4 37791716037951590 52571394285181654 119707389480471250 40042145511048810) (.w4 192746018382875998 238199884867636018 55804121475910370 197390278226941558)))))) (.seq (.seq (.seq (.seq (.w4 97609194260470834 324480349141405614 107177302255445250 188245017291720662) (.w4 189790269262078826 192745786538005774 203441990284547434 188805119617210010)) (.seq (.w4 193167977525482722 140533634300679395 184301338593301862 185849404790871106) (.w4 190212455909758878 285771161807165110 120829011595037802 203582972585255970))) (.seq (.seq (.w4 319264312066936094 159531494443910430 161783281374270538 165020192069325838) (.w4 200345262994428902 167694109862204342 169664365981537150 171071680736990014)) (.seq (.w4 172619745865700114 174590027754443494 176841767440683706 178672351223681666) (.w4 179937906288562794 181626657365889558 183737650973446606 185285703217648018)))) (.seq (.seq (.seq (.w4 186693005088067914 188663278386745630 36807472617296102 216669939750997098) (.w4 37226399289121026 10625695403278386 54113935796666682 203586709197624566)) (.seq (.w4 55383279248280918 107455239235241506 189084081978934806 3594700971906734) (.w4 116745352309316210 179093936626013218 175434663141643210 171634626398065498))) (.seq (.seq (.w4 168397573968696054 165724497989538454 160234554824135234 155590084560097706) (.w4 152071522793361710 148975203556987082 146019613219295346 144049228250681386)) (.seq (.w4 142641814711114854 141515867558055882 156580250654150578 98026634953299802) (.seq (.w4 332775013318465006 55804121457429834 169101991527913078 120826112549393898) (.w4 201194077259894702 241717789608584198 203301244313740450 173746290039001906))))))) (.seq (.seq (.seq (.seq (.seq (.w4 194997290000914054 333342936828548446 53420009868858722 7398860856561730) (.w4 319123348094780250 241726473876215198 264799725452205398 57774884495100374)) (.seq (.w4 76353705980003958 98030929923081766 202311842517420838 329965181236350890) (.w4 120833306564699142 492633959008982 10069342529847330 141515867728973878))) (.seq (.seq (.w4 324476371945983914 67631060284312822 5559833135091498 10626361132384886) (.w4 216671198335533058 152212213033930918 156152970085339394 160515969667240318)) (.seq (.w4 298720269128764994 134479658731110958 116043060859703898 137291071316886374) (.w4 75650869054479922 156574061485694294 88600667994921510 100558698626092314)))) (.seq (.seq (.seq (.w4 193308830983198042 120125663514660138 100840740662748066 61433599493342838) (.w4 70300834353186326 3590483189106370 55804121475914354 200485622502463094)) (.seq (.w4 169804935965250186 171353142829585134 172761471261541426 176982762626159430) (.w4 180079094748091330 183879110015521814 186834696058639490 204286234811897046))) (.seq (.seq (.w4 203019352607888642 192464466170942818 172901869411308362 35822851368490402) (.w4 52575289704653678 197390355496241874 141233757030520306 97611350528824918)) (.seq (.w4 119707389606823026 70722712023108055 203582727772899294 142923267071511838) (.seq (.w4 143910788568390510 145878841368842246 149115893797818438 152212213033930918) (.w4 156152970085339394 160375227883786610 166004903516246522 168819734891140670)))))) (.seq (.seq (.seq (.seq (.w4 171916062717448918 175716082280108842 179375381535462306 182612433964700666) (.w4 184019009988138086 161078159305146926 7107468825267778 141938097371025326)) (.seq (.w4 141375112889438138 194720054280132138 172901869411308362 194997290000782754) (.w4 192605448473220446 134483511428157811 2885739404628311 332355695591227738))) (.seq (.seq (.w4 322363527257461078 30615404278424582 156148468962365246 74804111940328130) (.w4 324480117157332958 59612121172747118 118296063202494034 15983512501127247)) (.seq (.w4 4292499850330578 122934567634281458 7394535925157614 74805597938061654) (.w4 192745863849512222 169097778085174374 54819418590348282 185425946801276434)))) (.seq (.seq (.seq (.w4 188523593164854442 193167977541473534 241717789749215334 97462315037696878) (.w4 197671826270653154 332775013246901298 199075369969585482 141233048360782294)) (.seq (.w4 333346643523999318 119424673201293391 114211849894955966 332493667114748222) (.w4 133212136619966810 192318003500883506 322360310258537830 329960194949977686))) (.seq (.seq (.w4 114211840274834286 298859597800607042 12183939606054122 192326077987096066) (.w4 3589899153773926 37797917857883082 70760567898842274 12173812080509213)) (.seq (.w4 332352341233435366 141235968882049882 70687528763728842 157135529734111802) (.seq (.w4 118292051728861262 194720054011300310 111258995588009302 141095506143151654) (.w4 88636810198319206 0 0 0))))))))
def a3 : List (Nat × Nat) := [(824,343035533003641158586152290861486814216224),(591,2765619112912603933967107868516679414517866554),(1955,57163294506771961913135654438898573344),(1567,71637525538554336927645736),(503,1049900097941445854912801194146),(1109,1373255202052511125145951637052057344569188210479049326598),(1116,1712061526835269696955764936539429899472791210305125433594708784046107),(502,114894504164020464496325643142193231761253217032762061226048342923000380997663),(494,1373255202052667230359184374069399747903771591950119059462),(629,472488269820754448800215554031470143879569232482736618849612031793004413422977028)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 98026634953296341 253966830202590702 329965181236350314 333337963178697734) (.w4 156115763825288434 74944875289710962 71848749291079754 253823726036782370)) (.seq (.w4 55241154352715230 54678187181934526 322359326730950262 194720054203057202) (.w4 197528056442193366 120830884205630954 324480349141405614 332783963883506390))) (.seq (.seq (.w4 10592758455274826 209065846073787826 133212222519312730 3594688089890354) (.w4 329968943683544010 34130406451613503 54113935982002462 332358311237979882)) (.seq (.w4 35822000966012734 201194077229884270 316417249316512774 35968244443186102) (.w4 42996490272056350 36240352116278590 492604831892190 11048238590918662)))) (.seq (.seq (.seq (.w4 54113935796666674 69598804842976558 193168093494715622 35822001089222006) (.w4 324476419359178854 305719134312137778 38914957323739938 36241236882818246)) (.seq (.w4 211121265639426 10766755024666926 12173893692752158 69602988141250050) (.w4 192745859503295774 319123348026369058 324476419359178854 142465713514161314))) (.seq (.seq (.w4 77621103777222622 105766492466778082 27800410753667394 109991176991740278) (.w4 187256122546131374 163190102231159290 165864775914558622 166709145043276914)) (.seq (.w4 168679414015267898 170227474849403914 171775544272950242 173323600811725746) (.seq (.w4 175575336202736506 172337446259725114 178530741825770422 145316926526787602) (.w4 169382019136688866 181486130299081742 148272508268384350 200062890385805950)))))) (.seq (.seq (.seq (.seq (.w4 185145223395087478 151368840383500474 161641650556965398 188382018126812358) (.w4 155028109565169954 156997429408240014 190211463745312022 159391448441491862)) (.seq (.w4 153056917173899546 152775493609914926 191196793774083822 121108798477243690) (.w4 192886609927801678 102247522716290346 149538170690801886 147145560372224930))) (.seq (.seq (.w4 144471457896140858 143204777653899262 141656613636607958 3594898495836086) (.w4 210336954602556742 197668776708868638 80575865263031410 163472491914266166)) (.seq (.w4 166850406485791310 170367907394425502 173464222335439614 177827213327012706) (.w4 180782795075163094 184582823227888682 187397663192454290 193024903575704818)))) (.seq (.seq (.seq (.w4 197530839680488702 192605448473220466 173746302924035074 194856329174259334) (.w4 241717789608580434 319123348072371858 255090372288779678 253966821665212474)) (.seq (.w4 100841401963848962 97607622241355302 329965181236350890 257166014874854406) (.w4 271979433282307158 192745859382318378 201194077523739642 116008594901771426))) (.seq (.seq (.w4 192326077912252762 319132324431730022 69457586258873571 321659715153363574) (.w4 41737064130481886 38914957080863774 352631861085382 211121265639426)) (.seq (.w4 11048238590656822 332070410993074482 193027342992474458 118581236286690678) (.seq (.w4 194720054167541406 140528012372115767 101266341728682294 74106072359439490) (.w4 52568155693976094 98026635129455666 332777444386078822 40043481373025134))))))) (.seq (.seq (.seq (.seq (.seq (.w4 197531088782433326 100842097946467378 54819418576848422 141092310824453650) (.w4 324480349141405614 190770449320544995 49617813698057514 131106030661469270)) (.seq (.w4 35823590103913834 324476419359187822 113336240299509250 88633133512461266) (.w4 70863694065110409 221313654159771590 130114511788377290 206819565372638034))) (.seq (.seq (.w4 1901409962623698 774840057266310 16677905618763794 15411564591120846) (.w4 129689696492388910 238202174258748002 130683079486014978 325461341139178854)) (.seq (.w4 194997981423150026 197390359936306518 100842097872541166 55241154355202798) (.w4 54678187181934526 202311842517420838 201188549735025366 98027652846789638)))) (.seq (.seq (.seq (.w4 319132324433831154 130218966655243678 19634298216354914 100564187594296934) (.w4 127409366365312358 129699622386991906 194720054159545762 316737767589776754)) (.seq (.w4 121111362750847046 55383279080510878 221348524917458466 301111745629195877) (.w4 325884408244936130 36808683800433970 49751202531968318 51721033413493470))) (.seq (.seq (.w4 295479364085417398 235108298686137610 98027652846781910 55381900382898834) (.w4 196968147418682862 253827810568767018 120120668320372342 332778101347257706)) (.seq (.w4 194720054011303330 329965181405046018 321656205057041414 227502865052140162) (.seq (.w4 46803527787806730 130111810180154810 119559256172864390 201190138921293154) (.w4 52850627026947370 47185003683185930 19634410824728590 311103862409987450)))))) (.seq (.seq (.seq (.seq (.w4 127447491678636398 192884728593982718 120830884132623730 319123408347930430) (.w4 55241154329122206 141234375389812342 45389453057005142 23999737203887750)) (.seq (.w4 117730875519075262 229620533241643810 258046155708499046 34560826617955326) (.w4 51167858838930542 47217429490892814 90425255798572342 192036403833799214))) (.seq (.seq (.w4 322360310258537818 129411760829699670 121251288602575922 121108600944133598) (.w4 96055773460728331 30759016107544178 51167859103436102 119284923615612846)) (.seq (.w4 121106221602901598 80862347011393974 85223883039512602 119280963758135974) (.w4 87472044935809418 240172519347030846 217096236710300606 194997736611061554)))) (.seq (.seq (.seq (.w4 55241154352713310 281020670183935346 130678647068367373 46803789869812402) (.w4 129696916291257518 52848312050321930 281408295432428590 319126247053009966)) (.seq (.w4 55383240437208478 141093281487062562 49373576275103662 127441148238040717) (.w4 82404383076983630 57780343322516154 238200971548105654 113930061328750338))) (.seq (.seq (.w4 55945481721022070 325879340113397286 130821669678161726 141234375381814878) (.w4 332783693570578006 333342683554059686 322184801788298354 323767328549176522)) (.seq (.w4 140952372130156254 201194077229491454 43145872519046150 23995830112944154) (.seq (.w4 129130362977455662 201194077310750266 47358303428518918 3167750985287058) (.w4 140811793552056722 65657596807809546 90462643516934242 0))))))))
def a4 : List (Nat × Nat) := [(494,754962436754084463488071470565351368956709748726410365196779515011098),(1331,41875225637069026235728677433338224667),(77,95897281614931241648198764118539512253750898885297923518408090756014506360838),(1717,41874819939345446364532744795674124318),(629,1262775918427266851116041093303),(284,8228175694614764609601),(574,410085396178308763713238365654386181108324340484620332),(350,510087819924715731983891177502),(642,132381672468143180514428968423467490798062385066520861914883714675178530983286947309940426674629819679605608499363851)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 82404318514579933 329124647642532062 84662998989216462 66078976045685474) (.w4 55382531767601934 62280043117743414 284369851472610850 72131109034073138)) (.seq (.w4 141234375381816830 118581236173841354 119280963765603658 122064631823927826) (.w4 131386294644047954 232857164852823126 333198329524853090 271416298646210030))) (.seq (.seq (.w4 141240113581985462 319123348096358022 324476419359184286 329156125314846014) (.w4 127553381089614897 127691541481200450 292103171861059798 3308681965281122)) (.seq (.w4 69737592369909010 317443453180513446 55381874790043194 87190226339695030) (.w4 54679660347592002 284369731287189026 202317885720831022 141234375381818142)))) (.seq (.seq (.seq (.w4 203721167566218186 194720054167541158 79910033437560126 285910511897347997) (.w4 117729423789459734 329257937651834406 69316689847322322 54824869134534778)) (.seq (.w4 62278999431775782 328694089879456626 253970742998803214 141093019494063150) (.w4 119280967873799174 229017576716438034 120547820173596614 212405503853866))) (.seq (.seq (.w4 35959538557583374 68645863185252910 120400927764186109 56656719826976890) (.w4 122091444049610790 131381114913494606 99434508221220766 194437123058632822)) (.seq (.w4 117445530745509262 119701543958415582 322360310328530566 207238720011834966) (.seq (.w4 194720054013142154 323766615588243679 117728968559762486 3170272220092490) (.w4 244259972268230174 54123616766860834 120829003004840158 324476419359182766)))))) (.seq (.seq (.seq (.seq (.w4 194720054159414918 79913752987765266 325887685264476437 120833177608457910) (.w4 119707136080678830 66782958966904578 332502437453172050 55382823957630614)) (.seq (.w4 333198905024253482 250021301313275374 109005228695686846 207245995646323718) (.w4 203301493256162666 319123348104353186 324476419359184286 207070074682019134))) (.seq (.seq (.w4 2889158167563602 118715797599101142 75507975451117154 76212384435211126) (.w4 203442235097287978 324476419359179770 37793949301675518 319132324706455222)) (.seq (.w4 271451483277432222 50182327019963709 119419768503075374 55101344776264014) (.w4 132795988717149730 194857244130610538 119285194192528238 271457586238917138)))) (.seq (.seq (.seq (.w4 122096778662844781 224971480087201582 54818941876504970 85505654379842190) (.w4 52848312257154062 281410541645008566 322363527208963434 118581236293768790)) (.seq (.w4 319128201416877298 119276243609785758 297275370157836818 637044586119522) (.w4 224970324796048994 44262539287266602 87475979144596110 228634893921619498))) (.seq (.seq (.w4 201194077339060582 90708951340229638 132505498666472854 194720054285247730) (.w4 295766820973159682 62278093398543758 229194150378014818 93945441104104102)) (.seq (.w4 55663366766266494 224267814146738578 194432883923813642 322362904491791762) (.seq (.w4 118581236293768790 319128450517509362 121248114634986910 34974718837885310) (.w4 44271013249482890 20340499235537250 24418106720422775 127864133611881054))))))) (.seq (.seq (.seq (.seq (.seq (.w4 4293844162252294 207105094794675498 96056928605247206 2885739230206334) (.w4 193308826784170082 322360310336525970 329960194949977686 33674595702612846)) (.seq (.w4 70023727416937786 233984400298678654 51158577413038990 47217429490892814) (.w4 19634299155842358 122374989192037610 119707071771904886 40046028297020658))) (.seq (.seq (.w4 55383240469716018 69744051988006434 141095506142627350 195001692350779310) (.w4 194720054285239346 44270853481932034 128849347570630746 42682821384670934)) (.seq (.w4 40322873148243986 244675785092834190 117728968522664034 232436494043645762) (.w4 52848312267638370 118581171741066290 194720054167279262 66079173579181430)))) (.seq (.seq (.seq (.w4 87471993528983014 80574804170967270 84659498435282486 202311825337026954) (.w4 119277630658252714 201188549840144106 224268875227145222 332783963883512970)) (.seq (.w4 61123881879807138 127160403151882570 8937889507908286 42292918773547026) (.w4 40321679144846502 3170246488294446 324476419359182418 20899523483050579))) (.seq (.seq (.w4 302797434198098042 67204210244914614 322365116395100542 194720054280132182) (.w4 52997097412071222 137012066159366034 80158287021018706 84937524612499894)) (.seq (.w4 61434372786686310 55945773791512246 55804314707494422 253970742785410578) (.seq (.w4 193309784474852398 201188549735026026 203441985989583878 90708951411139438) (.w4 333337963394304382 224301877759649010 234683882934963793 35818839727744234)))))) (.seq (.seq (.seq (.seq (.w4 42723729950319562 119424986653589522 4996426986784206 37929133430480670) (.w4 3167798341337186 241437873665546378 4574254250135442 50174450049941522)) (.seq (.w4 80294381514072466 99574498246986094 62278028722375050 253970742785410510) (.w4 120827177651736482 201194077358072866 194720054089425926 33680071689047358))) (.seq (.seq (.w4 43840782230951746 4573991994328394 20336947473481866 3176761950801342) (.w4 324476419359184226 47182491040681290 20345206440789314 8096350621344146)) (.seq (.w4 119704601945381002 283132286659928942 8096123150077517 87335928956524534) (.seq (.w4 324476419359184218 119417659689733418 46937474978715639 20340855879442834) (.w4 324476419359187158 123788768122798311 319123348217990550 324480349141410762))))) (.seq (.seq (.seq (.w4 240873966102813375 283100044241862886 84937524612499686 89300906406381926) (.w4 85923275419486038 55381908972832890 325879340113397482 271418420545133618)) (.seq (.w4 224273814185248010 90715355138951550 120829033001715066 329965181236350890) (.w4 194861208189608966 40049988248478574 140536468982367611 319132324682990714))) (.seq (.seq (.w4 329153501315798430 26669975258202829 251288355389374470 330522917091615622) (.w4 141234375449318770 319132157080183754 128390384131446174 131945632552396030)) (.seq (.w4 52848312310892926 329965181236350890 333342683554063366 140817943959217291) (.seq (.w4 319132410603185290 329153501315798430 140667121790427153 127160025245885334) (.w4 117728960048202486 282959727666990674 269061466 0))))))))
def a5 : List (Nat × Nat) := [(2335,347129557543066344159580678888927945441418),(1735,5172640907346476612618491670716444),(581,1551072579846434584458839630341585592402491840468481892382),(350,62266579580647176726388766),(2338,5111677307637914212166634354663489),(2052,1617701302274753560790840263035552261076218320117404330890234568359995)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 121251554782683153 191192648072659806 198941010508716086 128995445142260382) (.w4 42150884423434974 320531182360004022 140246056099185786 55383240446386194)) (.seq (.w4 253962483540102154 132510472186436654 193308835278427482 201194077358067050) (.w4 194720054089425926 191192648072662390 30334828058056758 128848110783076407))) (.seq (.seq (.w4 253827810618314490 141093019410437750 324480349141405614 112560748696636746) (.w4 67487342963270641 251289717011320082 141234375381818418 319132157080183754)) (.seq (.w4 1340855792539038 20336689700873202 208928527405350994 55100399786723106) (.w4 66782972711477134 131663814007786170 26673188158377622 218076382511039214)))) (.seq (.seq (.seq (.w4 4151762372990050 320539394337473974 141093019333893398 194857256897154990) (.w4 201194077259896470 319123408157352966 288865080025486750 332783963883512970)) (.seq (.w4 69458014720992418 101266943139847470 138696900019816442 115478860974722858) (.w4 67483722329424666 96060343161263846 203442243609893862 319123408344646650))) (.seq (.seq (.w4 288865080025486750 253830215736304778 99575460551269426 131947569400055334) (.w4 201188549735025790 207134043068900514 192327164526140977 288867395144979814)) (.seq (.w4 332783963883512970 34665994337068194 24418098142445586 122938428787598322) (.seq (.w4 67483722410692110 128429252508452726 251289716987467518 55383240643644762) (.w4 131947569585128994 329123431988530302 322363527208963434 119707136200611414)))))) (.seq (.seq (.seq (.seq (.w4 333342683554063602 333199922071700594 141092826266144618 319132157080178606) (.w4 83219856607090078 232430330818528490 319125873661904482 222860142885934494)) (.seq (.w4 202311825337027750 253964115636719530 329404907152411506 141232854973751186) (.w4 138559744817436246 333346785143629042 32446400447358114 70383807431638))) (.seq (.seq (.w4 20346447643476098 3166982399004070 319125873655877186 202313285867867446) (.w4 253968543811964842 284370147861929522 201188549688626854 332778019724010502)) (.seq (.w4 192750060159964930 192327950648935802 47921138452824987 323767766657728650) (.seq (.w4 122938059404149114 192890376726059766 194720054278165870 91271407555519634) (.w4 120830884257926162 202311825337026390 201188549735026342 48030102930531334))))) (.seq (.seq (.seq (.w4 774797107987822 71855990425063114 28221618194424818 232428952011735402) (.w4 288871994978405954 55383678651404134 329397777371564914 202317885720829842)) (.seq (.w4 192745859498315618 141093019485410666 329965181405040558 194720054287868934) (.w4 207238736926811394 316421874734933130 325602340644656454 47640951939736610))) (.seq (.seq (.w4 4855467011408978 322359305137103858 33822119360140886 34560989829464790) (.w4 13309573226102798 201194077229223242 33815616496411654 25582691409658582)) (.seq (.w4 256072605261825229 119979917862961398 192037713791096642 324476157245199706) (.seq (.w4 20346305908384802 43312183239939907 129271315215753997 232473048569417066) (.w4 26671074924238657 34560113648540110 8938048178160862 494099513933974))))))) (.seq (.seq (.seq (.seq (.seq (.w4 4855582934892566 193168089321898106 37789108882182062 324476419359178834) (.w4 194720054082732610 255231096831514435 128849064193630990 112526015108546914)) (.seq (.w4 35822000917515626 322365159462338642 131773263771801174 25266057827131454) (.w4 70392390425654 329687447048487050 132645896677949794 329403184883898734))) (.seq (.seq (.w4 255229086809523694 193168072019476562 35822000898643318 91278163432907722) (.w4 194720054013138690 77203637112839255 229053988407412606 54123616824530326)) (.seq (.w4 203442243608317306 77203637112832923 122097143566239614 118577263322799558) (.w4 91274469762995614 57493323690319303 120831318107295166 194716532406947754)))) (.seq (.seq (.seq (.w4 51299597513102994 134898233546843126 127017402230449282 279576706454849062) (.w4 132367372525438562 141234375448534470 203721133206479818 323948456206341778)) (.seq (.w4 118573638266328865 240172253054077474 57494998582370962 100564539965507682) (.w4 100840426999849022 55389820472592506 253962483613109106 120829015899184174))) (.seq (.seq (.w4 91271914370305962 319826970090510082 54819418712638010 131385379676293234) (.w4 41591602385587598 38914961464951806 300686754164180166 492604831768150)) (.seq (.w4 9500053382567530 39196711402144006 7258149287038298 193308835277505270) (.seq (.w4 322360310258541602 32445933450363954 141236393988922454 16370619264472662) (.w4 47931141431166346 38492448256361202 114218507111697970 128849012493060218)))))) (.seq (.seq (.seq (.seq (.w4 67485667974912738 279576706493778802 253827810782152290 323911222951089782) (.w4 141093019485410666 203721167374459850 32445933450368658 141236393988922454)) (.seq (.w4 76606264280553046 77196215605593654 127866182422693474 3166694538546566) (.w4 324480117157334954 66961802469510442 272785913253273353 121808685176397254))) (.seq (.seq (.w4 203727446637610334 37797853279360658 91269251369739118 66930577891591282) (.w4 117736978747434242 333204187954715563 323914933808202090 141237858517976942)) (.seq (.w4 201194077259900146 207238736926811142 37796831089730698 333342683554063522) (.seq (.w4 296889393182055511 36522604488360958 16677905619288086 44262410411383202) (.w4 77196881159720594 192323638533757650 319125873535554922 122095704826516894))))) (.seq (.seq (.seq (.w4 26539120743848659 118715651324182966 220467073182273174 141231884249663606) (.w4 319123348104222366 324476419359184286 246822096140831266 245802075750603917)) (.seq (.w4 241577550406682142 201194077259894122 319123408129434630 76603751531877790) (.w4 131380273099900470 241579452850445802 324476419359182222 194720054167279262))) (.seq (.seq (.w4 241442790434245154 55100399669283590 311911781142038642 233420969317827410) (.w4 72389531730554 76914551448997522 241442121544567578 250030118953486050)) (.seq (.w4 56790473601915722 120829028775299114 198093957244589478 257169944797711874) (.seq (.w4 99012527590935890 319123348006838122 229060164532773834 63685553957145335) (.w4 61997799255646158 56204142 0 0))))))))
def a6 : List (Nat × Nat) := [(1549,777482564407821837310802485259),(2202,3033245750144103283895608448117821267193110556),(2338,510087517693265331927030587457),(2052,510084192556907017496347230238),(2313,2596433189632182880018754924126225),(799,2596433189632182880018754924142609),(181,96718788228419618752299040),(307,5760590592536839165202076203581451),(1651,5172512147980462716782045544841244),(1488,23295358707998034845549291335670860189992896167953),(536,39282473104653170767197178504268479941767528038430),(475,42373219563301601741818580934301163526),(343,2319555200138740846845600233107678562069053574),(1813,4178609705426551361850630631596062),(1716,12806648546652166076600181062552664649236217515735352095498256),(540,1067177462178119224826279469202),(1715,1004206674380635245932277612301141011600847636742140970488916167959832096053329926),(701,359198923134424297724933502172489901230114128943243276),(428,67394037929637015163952842006661117390918936511782719961022668720098541916583934193786908)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 241441537208684221 64248396536552266 99434065673782806 13300085852408566) (.w4 117734281429319762 322363527208963434 202876742636082774 319128463402407570)) (.seq (.w4 323731801761977758 66505834577494098 54116997250256270 55101761349029554) (.w4 49759762490792778 241578911685476358 120829028775297390 203305204163748810))) (.seq (.seq (.w4 12918606941066902 98728402539839617 127016328694792918 325456062549266326) (.w4 319132157080183754 20055127749137822 6975870873567422 633496940381138)) (.seq (.w4 48765541863063562 47922585856574818 121668733379477878 242849908583370170) (.w4 113934386425700414 103091900583446358 316176304616573970 253827810824100838)))) (.seq (.seq (.seq (.w4 192184829284390518 141093019485410666 329965181236356130 203727669955994630) (.w4 207238736926811394 255271434970801290 229898310329765593 48624817263411310)) (.seq (.w4 199496134956352850 231020692364660254 242843685073259186 312511873053429174) (.w4 192886597097825050 118581171693360494 121392026090933578 66079173801615250))) (.seq (.seq (.w4 55383678651404190 108722495227758114 253823206424910898 324476419190492854) (.w4 47359218406364930 229895428134076546 118299361702380086 12463606678490878)) (.seq (.w4 193308835101869110 222862105663836078 207237637429464230 322365159462338650) (.seq (.w4 19950353172862550 37648474471601913 67487746818121302 123498621659319570) (.w4 3167407391048246 59604656572272210 108722855931086374 253827810782152226)))))) (.seq (.seq (.seq (.seq (.w4 288871483895912010 120833177727076898 332777409857654698 319123348104222366) (.w4 201194077536982430 49329711888934050 129556187514709131 77198161226700990)) (.seq (.w4 47221385265742542 500920168284890 9224471100850178 39196711402143994) (.w4 333200004737339010 35821309476410738 55241154355201074 319122351613875830))) (.seq (.seq (.w4 127438016921408926 108723410169040502 253823206424910898 324476419190492766) (.w4 258051820780692087 120832606353819118 324476419190493098 34974852062088798)) (.seq (.w4 30335584090391274 322365541466440970 333169636105459286 315750802277207418) (.w4 203298894681283750 253966740121654934 55241154341834090 141234375389812342)))) (.seq (.seq (.seq (.w4 131068034436765270 54115194453041934 204712149476775746 120827022870781970) (.w4 324476419190493098 204741836298980958 121387735320304805 50174359859405431)) (.seq (.w4 121958093896098802 258051820872339086 203305139731764586 253966740121654934) (.w4 55241154341834090 141234375389812342 25515064199157334 43840782301078306))) (.seq (.seq (.w4 36522681786893642 16536674209824782 26539043171664350 3308681761849782) (.w4 112523343824227942 319123348217993942 130262447707333578 320531195248681763)) (.seq (.w4 121949959228040178 258048578172032770 203442243798115106 253824035422413678) (.seq (.w4 310398779095587890 202311825337027342 324476419190493098 96197094021369438) (.w4 198939957297126566 62700473116199582 121952880070958798 13162273136249522))))))) (.seq (.seq (.seq (.seq (.seq (.w4 258050180206231930 60875211038330130 99574695790839506 55381874608899742) (.w4 37789701448992282 130258719724739634 49338533570088582 141234375381816666)) (.seq (.w4 203301493314364658 35823899343263138 322369389889266542 40049717791495766) (.w4 70019269197202811 191622489328125882 38914957098812578 10625703993214150))) (.seq (.seq (.w4 7398860713296194 118575644118942554 322359326709056506 37650948486796886) (.w4 40462399598175086 297032779619468802 43418943518999714 192600294379816110)) (.seq (.w4 54117234433664034 75226349004227818 70722956869444314 191194796546266662) (.w4 118581171741068550 95775256034747634 40465698003158566 194720054140144658)))) (.seq (.seq (.seq (.w4 19640625711619122 69737592355884782 141095506142627350 49338391903014830) (.w4 10591096527725826 117587350498770946 77618886306267482 222865430012692422)) (.seq (.w4 44262539271671110 116750875608551150 322359326636844274 55241154355201694) (.w4 54678187181934526 37650948316010102 253964115712345214 49333804786584938))) (.seq (.seq (.w4 141237815719437166 333346643523999318 199498969814049079 70025797535341694) (.w4 222865430064335166 33851603113151814 42996357374477478 211129855312902)) (.seq (.w4 325596310311075970 122934284144157318 40040908816190794 76359925058702606) (.seq (.w4 55383678498048674 120264489692759586 54114799087060014 120830884122791286) (.w4 319123760393948018 201188549840016798 83291581666501794 63551873073220993)))))) (.seq (.seq (.seq (.seq (.w4 114218172024032698 88742238724620310 122375023559255106 332361712831234334) (.w4 299140072000520402 174164293355899762 319123348094784870 322359326709061022)) (.seq (.w4 333344491674471690 55383279071858026 141234375457703458 40462399719020118) (.w4 211432022215820666 36809594269009378 775192247469510 10063067582889998))) (.seq (.seq (.w4 192603481237684434 322359326709060966 40462399719020118 10625986429953186) (.w4 242140135169392642 119981648922219726 322359326709058890 37650948486796886)) (.seq (.w4 54123633861132634 220932411346324854 242142978411266357 71003748701506890) (.seq (.w4 38636140718786070 775368337458262 54117152727171394 194720054089941338) (.w4 122232856042441247 122275359096899490 91131253953990037 2050497146981698))))) (.seq (.seq (.seq (.w4 41734517226675854 38914957151765670 2322651745944774 492604831630046) (.w4 11048238590656518 192741169280516402 35821343766548398 201194077229878542)) (.seq (.w4 55382317007840262 54819418590348834 319123403861460498 54114799087064478) (.w4 19598875391757330 7394436965147434 103096951283451950 45817798595382290))) (.seq (.seq (.w4 322368955949581358 202311825337027882 141233757030518698 49338392022947414) (.w4 332783964027552882 47921134157731023 279716503318889662 83250457115430414)) (.seq (.w4 38636089156376766 103096951450047694 174164293367565330 120261332741063958) (.seq (.w4 332777409905890666 322365159462339578 253968543756649586 55383678556382466) (.w4 45849542724879906 0 0 0))))))))
def a7 : List (Nat × Nat) := [(701,673473536440583359373001236491),(2052,628929759250845347051540545595),(2205,79758182939727826163358066257429012510),(1833,653379035007467437431959519741533513056286),(350,7600846768575191982110),(325,18818907788163415316096001990777579805146259439620)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 329965181236348181 71855989389501446 301114580232769226 211129901188426) (.w4 2894608245522570 229476711863092450 138419024313388902 30188511475996862)) (.seq (.w4 201194077358067014 99577981575963654 37789701449649318 108723410050163566) (.w4 634376343096178 310960225702314946 126597603468575298 324476419359182246))) (.seq (.seq (.w4 634376539049290 310960225702314710 127301359629828674 114918900502564286) (.w4 213572731382599034 322366744224143738 203442243800077910 140357202468610926)) (.seq (.w4 121389569103961206 10353265758512194 10625858658304982 4573970519228430) (.w4 11901807500132474 192886592571507266 7392306695310698 35817800617627386)))) (.seq (.seq (.seq (.w4 141239907368510318 256394414556124758 316734006118261981 332355695716015690) (.w4 174162962020507186 325461336843818330 40045757821551610 253829897917366374)) (.seq (.w4 73679762693889074 202311825337027342 329965181236350890 51967638666683398) (.w4 263678137632621538 140817493051638914 210898830819402974 30188416827594678))) (.seq (.seq (.w4 45810372563767186 253962483563432718 141234375381816950 333342683554063602) (.w4 49328599299720306 329968943683544010 114493621312980247 39621655491316738)) (.seq (.w4 49751808124854518 11901807500263430 59749620188119122 99714192031288402) (.seq (.w4 192043043901606666 30191775582066010 3592832794431126 322365159462339578) (.w4 193172105002160046 332074155202419054 99296815760608438 229056818760451606)))))) (.seq (.seq (.seq (.seq (.w4 201194077358067626 319128201416877062 201014875207701918 236792505893849062) (.w4 42996490282797098 774058416086414 10629732724836498 10072864506446146)) (.seq (.w4 12175027596233854 332355588303162714 37793330673549522 193163600902950566) (.w4 319123348224806830 117587393749521822 201194077272473702 230986802156086278))) (.seq (.seq (.w4 95919592901248742 55381909004814990 86063596287100462 49723930710056602) (.w4 208504098718811530 275638423286514774 37650965544375658 214881030078669678)) (.seq (.w4 103091900516997857 253969385820194338 90852605189364782 120828448825478518) (.w4 324476419190493098 194720054287863114 120261581848782082 329960546872787290)))) (.seq (.seq (.seq (.w4 243837824092116955 319125873468574230 253821565672166814 201188549865708594) (.w4 333346437360460962 55241154361623830 332780347607160394 198935113668926227)) (.seq (.w4 119979900868824994 323485119171462310 243834022943983074 281406293792721570) (.w4 132510472293784626 37647649687410650 192745863849512282 329965181236350314))) (.seq (.seq (.w4 319132410407363590 49329711897187742 5563336836875542 118716153803382838) (.w4 633437023306046 211458078449664118 207237190730327018 3592394577745246)) (.seq (.w4 123507048266277834 249600450355306551 121248118724565626 2886276123402294) (.seq (.w4 263253240912086922 229478910999727482 95773636900886454 55382531767601934) (.w4 325887350226881198 140252653356130110 120829002949269066 201194077358067626))))))) (.seq (.seq (.seq (.seq (.seq (.w4 203305457681638562 333342683554059926 119276526876689522 57744558815773974) (.w4 238483116666849574 202317885787802482 85922012716013922 90849748958775418)) (.seq (.w4 95919592757435003 86203410329307758 229057239562258830 238481364139185782) (.w4 141095201250543334 324480349141405614 228666006717797790 58202229529708137))) (.seq (.seq (.w4 54818941876504698 194294036385172110 228635800334571314 214842779080788502) (.w4 141234375381812502 202882991818610262 333342683554059682 45846742327297138)) (.seq (.w4 108301549640819965 55382823803623870 253968427865410190 324476419190492522) (.w4 231903836603622254 131382484834132265 333200056194898378 37797917857883082)))) (.seq (.seq (.seq (.w4 99574395270275950 54119858760488923 127586519885876602 99574395270010266) (.w4 21604649762987279 43136192671717994 220610198561161910 193308826819039142)) (.seq (.w4 47188976518235186 302381754420364610 129130543369225418 263961223275288702) (.w4 242142463011391502 318000029385689934 82409146052447554 249599698889803718))) (.seq (.seq (.w4 267052530330832006 261707533848618030 99573549075598502 141234375340394890) (.w4 332777444388050518 37791655645484454 90853124793503094 174172711500055830)) (.seq (.w4 333342683554055546 107178424355298575 44265318351575474 87190883647819422) (.seq (.w4 110981424712191298 284643251758238550 114492878399277834 119700921187637698) (.w4 194997736687474334 121251288602580634 194294147942517270 2014424611100046)))))) (.seq (.seq (.seq (.seq (.w4 70435330794410 40468391174407342 333204918009136218 35821309427914086) (.w4 3167746797797478 7107593383125870 292145743688049610 131237714349071617)) (.seq (.w4 107180112363586510 131661271226712718 87187808313876214 324896514317159746) (.w4 106470527818468434 329680601131845150 132649135292615338 281546975413999982))) (.seq (.seq (.w4 11479019618633218 194294027700731994 71286778593220094 109009171274466850) (.w4 174166342038657470 322363527208963434 119707136200611414 194857244013044978)) (.seq (.w4 333342683554059930 45811557955208306 50314959913261503 140809062119440622) (.seq (.w4 84657243821640754 57776443455904442 103098360025783222 119279327198775830) (.w4 281408295432428590 128986005017923502 201194077407880046 85922566962881698))))) (.seq (.seq (.seq (.w4 55241154355201654 99117819787679306 52994272303582546 2042246511005050) (.w4 2322441303033286 10766763604246550 207237190730324298 7108933324311686)) (.seq (.w4 128987593855271238 119282097463170634 141235964586956134 203442243807808810) (.w4 333342683554055162 49328599299720306 329968943683544010 315748851203540246))) (.seq (.seq (.w4 40468352278269842 9359350311355598 325315501050364222 7388814800257350) (.w4 132508573801972570 319126564976790890 322359326709061022 288694850323420758)) (.seq (.w4 34129156614327546 11188817164042394 26107587922034690 192037224156177438) (.seq (.w4 7107593311294806 8692170156310683 2181910257532985 298721682067490226) (.w4 298751699592349186 0 0 0))))))))
def a8 : List (Nat × Nat) := [(1569,2942582272671118986536640200681505712815902318556034351135),(1958,347130056003616762425365777456357226815634),(325,7600846774624586719297),(284,7600900827715719815233),(1647,39880917098438658280963103064496545823),(38,25922278674704375563643099690689462283),(61,37783175123044308676517917),(2122,465105570835669800276782228827817731771751530235300893568238123843595)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 138847168299867697 11470322201854198 120829015889870938 3589899153772458) (.w4 37797917857883082 194720054140150946 246363093051285803 119421580953982682)) (.seq (.w4 34138768766338210 71156910720082 11329692082831382 101260930145386802) (.w4 12175027596237410 192747083561504090 194997736611059062 108722855853231374))) (.seq (.seq (.w4 55383279064909870 71846713319294498 3592725420248626 322365159462339578) (.w4 193172105002160046 38915545779569747 253827810795523650 141234375381816950)) (.seq (.w4 118581236173841354 45811274593801046 319123760539051250 5392326381868446) (.w4 298719345684840538 3590204002212286 333342683554055546 329965181405046002)))) (.seq (.seq (.seq (.w4 47358445388145670 120410222079968266 121535993132810594 91270569796900846) (.w4 121114695497223022 304630083965226282 193171379075484938 73959910240097654)) (.seq (.w4 93241315540535430 124912859863786222 125327826452549550 324476419359184286) (.w4 120829037488704998 108019413461928431 114356182354955174 196123679467572078))) (.seq (.seq (.w4 194997732315960782 325459262384707210 301924071127059270 125468568437984594) (.w4 44685701079307866 775166477010374 218073530652491790 101549070920778590)) (.seq (.w4 289289517317688822 192745863924883810 141235968882054510 35826854211559834) (.seq (.w4 125191938096037978 329965181405045794 332777603024495622 117728105197898223) (.w4 203724057831869934 125326830126569106 121536753423291806 125750150862641103)))))) (.seq (.seq (.seq (.seq (.w4 214422757167533522 492600570478858 25124023254975206 3454221183290750) (.w4 26669975317449970 124209996966335858 194714139841339858 201194077529640422)) (.seq (.w4 332777603301844130 59324319807605231 78040966865035286 322362775461498238) (.w4 125195159506982486 304630083938755618 113654688568681634 66505015489660566))) (.seq (.seq (.w4 300266994154145378 257622280174799394 100137061672753842 59463416390026806) (.w4 634432239275306 302378322741631138 294778373876813150 203582981098638230)) (.seq (.w4 125191938096038906 324476419359188002 238339608808294039 123923153106305206) (.w4 287885548298636570 4575271964706654 71855578124461258 96897762880585746)))) (.seq (.seq (.seq (.w4 49611495847960606 325738551343121494 240459080680276346 100137688711235418) (.w4 105625166577207074 193308830858939302 196123593566129514 125750039027062222)) (.seq (.w4 91277424607038838 201194077229225570 289008141077259270 125336029952806342) (.w4 332783723444639134 221873892766753954 40894352901737814 16255688858730514))) (.seq (.seq (.w4 124482778790560198 37930563551037590 201615271897530450 125759032601152886) (.w4 120686014953755990 35826987358822742 325459262376447466 324480349141410762)) (.seq (.w4 332776520783433182 120404217862198883 16399583162862734 4292495542527178) (.seq (.w4 196405150219567222 203582972577910118 322365159281853434 124492210804692566) (.w4 300273449523809654 120833065981515130 262976915732596375 59320969735376146))))))) (.seq (.seq (.seq (.seq (.seq (.w4 304630083964176930 118718224051670470 37928841161803886 194714139880656254) (.w4 322359687679905254 26538918909384278 124913684300107218 633461787305202)) (.seq (.w4 302102250811228270 2886276286977794 77338958671446114 35826854209718442) (.w4 325459262376447466 329965181405046002 113648551154656262 289147208051532054))) (.seq (.seq (.w4 300267097198235118 203305371763805642 289190286426576534 325459262395059581) (.w4 3870875898650903 125470767268567650 100706754850526646 55100747566484070)) (.seq (.w4 301537767627885146 51722034236296370 37225067817926774 120829015918707738) (.w4 302661962515156910 2885223846708218 37938655346238410 300269584227442966)))) (.seq (.seq (.seq (.w4 124203563040842142 125191938096046546 298056885825250338 104927135571839773) (.w4 328273642875849726 207239093456800946 301398426018062362 89442460051251614)) (.seq (.w4 125195159384952170 329968338021458978 85926873522480370 234542084578280998) (.w4 301538802713172658 296605938249960358 119280942173721990 75090606714620434))) (.seq (.seq (.w4 55101348830185830 293370354734138918 193449594157603506 75121402627167626) (.w4 105063655607837829 293370354692458890 201608743614225074 105068212524851347)) (.seq (.w4 124314803763087754 311663256291449222 57497408060067198 274790953212251378) (.seq (.w4 76773861416960130 50175760014573582 229340965110613378 118573939071323458) (.w4 125327826630284678 324476419359184286 207237547268050238 72134115392687606)))))) (.seq (.seq (.seq (.seq (.w4 125195292464455826 3837298914698274 302515826073206914 267756780347004506) (.w4 57491364951302510 274793745024486642 104781394688285046 86344122047597146)) (.seq (.w4 293369495727180174 118577658327402582 194714139841336698 125758848079963082) (.w4 125195292464453218 300793399344440354 237503786697031770 125468620082192414))) (.seq (.seq (.w4 229335441791585630 300968800425282454 201610289689463662 304630083966143850) (.w4 125327826639197842 322369149306344862 72166787441170006 119417569209816929)) (.seq (.w4 275502509115641286 193869508820277286 124203601691088266 75930235162796498) (.seq (.w4 201194077229219938 78042646032622598 300272667816560642 325459262376447466) (.w4 125440695276217586 264384664150287594 85923357191245302 120830471798064678))))) (.seq (.seq (.seq (.w4 125327826561996154 324476419359184286 302658169950899666 55101928868881570) (.w4 325459262278410602 53560760362312946 125752396942740974 108869597892905870)) (.seq (.w4 55101928695209622 125327826562523498 322369149306344862 124203601882191446) (.w4 77339048820548050 329968277859534850 302200933339177302 125191938096039374))) (.seq (.seq (.w4 302271322287711266 98308170112506373 115625130307032646 302237594072588430) (.w4 36950271552458222 302515349335244802 2886276077000450 78041254541066338)) (.seq (.w4 119277789554740526 203580601607719406 124206775742437002 302665265281437030) (.seq (.w4 196264412731351382 322369149302285554 332818877942666838 124912859606098181) (.w4 125757851647937990 277053442 0 0))))))))
def a9 : List (Nat × Nat) := [(2053,631411687131633428588792012945),(544,66632462228602029271813185397845147790),(1432,5132048865548083806480643854164115),(533,42208100632627024798847536904526880915),(2084,42207897806052991181372605237136973971),(1959,11115357221839808087728665723797651),(2364,113261442654273),(2113,64034039992674153315645409929845048054081026036795596082691515865770709053015253252669451)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 267613461585142021 120829458129950922 125473374411755438 124203210850377982) (.w4 121527978691199074 35826987359609118 325459262376447466 297493768245552074)) (.seq (.w4 295622880558517713 124209902428561510 298296815276064866 194714139841339858) (.w4 240459901089555402 124910424460430110 209209478389637482 300272668010286562))) (.seq (.seq (.w4 325459262502413554 124062129924120679 2889428621270614 39064555365928318) (.w4 125191938096041462 299533470692484130 280282515665126050 118158585680166926)) (.seq (.w4 8381476272406790 215539684618739090 119418449748233670 309414454153781330) (.w4 39063563197679610 240453810910334454 93100191506171890 100136456049205610)))) (.seq (.seq (.seq (.w4 55101572158785578 115337573703682990 35826768394652526 125326838609806390) (.w4 194716265929968126 125476574124510666 300272668016971238 141233756974157282)) (.seq (.w4 324480349141410762 325465597548629290 266067741726248423 50174423483779618) (.w4 44411815152911682 37648470113848698 139123265961795474 192883513355079338))) (.seq (.seq (.w4 297171516774487410 194720054011307042 125371819986985930 331375553875608577) (.w4 40463176842284786 139122986656407370 297170825303756458 35821511462954226)) (.seq (.w4 201194077407880046 297487549247726754 202313341512386073 297421618224109370) (.seq (.w4 125334853137530982 201194077358067626 125196151644431522 117728185805016438) (.w4 134616711206344614 3309149895593386 55384125167304786 55249632560618638)))))) (.seq (.seq (.seq (.seq (.w4 40463653588239446 130397532961314422 141095227098468010 322360310423818158) (.w4 273383720336168534 297489808395543586 219903629187417253 257199295528632338)) (.seq (.w4 192882353477059966 201194077259896178 194720054013010950 49048291565735158) (.w4 36100452113651874 3166810394657018 209216389060820994 37648371480988970))) (.seq (.seq (.w4 201194077229884270 332782134227837958 69921417072682018 106476798454078821) (.w4 121394675894128550 121255248396619114 321207022391465610 15692537043681982)) (.seq (.w4 42150879919800382 11619731416876198 140811802029916362 121254415221065666) (.w4 3598544826467322 325463784833360842 120830884122793374 70301852261221934)))) (.seq (.seq (.seq (.w4 118573646831224374 77061838873102458 253822252925651458 59612481885380870) (.w4 141095506143151654 324480349141405614 39199334425791974 264241104820438102)) (.seq (.w4 273392310040332282 297451432746886178 253823206622301674 202311825337026206) (.w4 329965181236350890 122338195394470918 39062502266175570 69880284115568106))) (.seq (.seq (.w4 322368955949588734 332777616139158654 55382020767818786 141234375457703458) (.w4 125195898246469206 331368042217244611 35826828362973186 3308565782791214)) (.seq (.w4 324480349141410762 119424238517330798 325887358885759342 9226678655327110) (.seq (.w4 36380642887794750 44270588099232770 194995408934866850 325465597526475770) (.w4 120830884257923174 55241154344323466 125190306023151222 201194077229616422))))))) (.seq (.seq (.seq (.seq (.seq (.w4 194720054280135842 291544997953571663 137158404192018242 25122601621720914) (.w4 493893345936070 274367813007900694 247913322730029494 39055849298136666)) (.seq (.w4 107455204813638478 55381874637604562 55241132870274066 193168377019571250) (.w4 141234375381816694 90152100163292534 322359326716141830 273383806235514454))) (.seq (.seq (.w4 194720247561391594 230039149592290466 257201653479571538 53270331506238666) (.w4 118573466514034366 322368955949583734 325463785097860694 125189820837467550)) (.seq (.w4 129656544979657970 3309150008579978 257201649113825362 202311331674523170) (.w4 130819444770801130 141234375546308546 322368955949583846 273392473484629590)))) (.seq (.seq (.seq (.w4 194720247561391594 122935190386542531 77934352991150 190634749851666286) (.w4 43988314209845330 118577233256846698 194720054011301238 117596073755354058)) (.seq (.w4 312509595483867682 4541892591552358 252844765526295874 82686381937721702) (.w4 311384005955096282 118573685500877830 91277879868853622 113936396421105786))) (.seq (.seq (.w4 103093897686223890 205269395602742318 202311825337026206 203723718606131114) (.w4 201194077407880046 634853310178310 299420361572156798 205267669258669822)) (.seq (.w4 242140667714014518 97886627612009214 284361781092617234 192886902042860594) (.seq (.w4 141234375381816690 203301519007359230 324476419359179770 319132187212186670) (.w4 122061977426138526 231162950508281938 35825080401071786 324476419359187822)))))) (.seq (.seq (.seq (.seq (.w4 242179975477796442 4017742466711581 1618612156310094 36239918284080314) (.w4 283376283589084170 37648371393963042 194720053980627042 1663567722652618)) (.seq (.w4 119415765320271053 12605873171267706 101830150687883470 138841619000918590) (.w4 71854191119239274 2885168029436046 205275026417451106 76351824808578214))) (.seq (.seq (.w4 315185906650121886 97886627667576358 284361781092617234 132791994515135538) (.w4 120830523374243746 121248964859596714 322360310336394910 273383720336168534)) (.seq (.w4 91274203582899234 247067012372929251 308010760172407086 60453874540940110) (.seq (.w4 56931236826516646 54826870353627258 103093528173676070 312517241588483602) (.w4 202317885720823654 39199649090702938 91275650801402966 125335076419472654))))) (.seq (.seq (.seq (.w4 192323720106287982 141240001807846762 118581236293768790 316276146565227762) (.w4 88180460253840142 316311617562287622 238199726212976474 195273275892505138)) (.seq (.w4 319123335149852074 192459707375092830 55383678512467306 55804121475909154) (.w4 202311833927223954 324474585411030702 270435507575162346 319126182645794662))) (.seq (.seq (.w4 259732377048253202 120829028775298430 55241154317717390 141099264311236214) (.w4 88180511563949062 233698527276375767 218357870388913406 322369149222847498)) (.seq (.w4 198200958843557462 211745523604462526 270013249030395310 119419978972071926) (.seq (.w4 49477153584121058 77061164366235026 120829028775300390 76352052448923534) (.w4 93381009350003506 7383 0 0))))))))
def a10 : List (Nat × Nat) := [(889,113261442916467),(2119,5172613684755387174349585291296906),(1890,631422265232636130182718111878),(2113,41875550143239657086508117260507930688),(2354,343038857615120990572824610631397801304095),(723,563547813271139231444648535881809526964370),(11,2676363034775379583682914165761978374981787665),(890,9408974497961156665459),(2247,114852675792885824165994541),(1493,23295425608878649237482107483316142094654026555485),(1973,9168708942051069909854389680709777),(1720,48051906878300172824165516440892166192006444056655),(1845,14909396605069686360178755349222566028133229534330959123841103409919418440)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 100417866587380949 132229044377290294 201188549735031842 35826827497546758) (.w4 35537326262127950 44122712327127054 53275554118045430 141235964586820666)) (.seq (.w4 132229680167855050 210236555473134598 284932397554666389 319129949564896302) (.w4 306176783288834942 120829548416928622 297171469546756294 113929889581966578))) (.seq (.seq (.w4 55946216131855910 55522637904414258 325459266613220982 329965181236350890) (.w4 243235979974091782 247665546155727462 242140358396806545 247631877860820194)) (.seq (.w4 39061952624135926 193168089317578774 223142988012129642 64389649468428142) (.w4 55383678541695726 54678187202774562 93521764018752294 132229044376503838)))) (.seq (.seq (.seq (.w4 324476419190493098 210195422478536166 332782860156342146 287990707620226082) (.w4 288055689105179742 208792321305026045 138284235373616646 76352052448922114)) (.seq (.w4 55241154355201654 238199876277439074 55804121475913134 307304577218319990) (.w4 141095471863500150 138982090236827846 288023197713370798 218355293367895222))) (.seq (.seq (.w4 130543922698718542 297171469547804502 325459266797380850 123216038575644171) (.w4 196970105982750454 67773358028432382 279719630287474250 113929618961138746)) (.seq (.w4 322359326650992166 195138942259889278 55946216262277746 139965053707945522) (.seq (.w4 201188549716550174 120833203511693226 140108204908940774 332782860156342146) (.w4 35395489062913206 324476900206909502 307448466093614114 195273400514716158)))))) (.seq (.seq (.seq (.seq (.w4 100419103688955306 55944850372496550 55241167185708582 223143529255995906) (.w4 141093019422363310 324480349141405614 125195928313864446 94508322500677099)) (.seq (.w4 77901384745555458 90146044321929830 284925937933683898 134758496827378543) (.w4 267471684786003542 57493246181182894 269164112456912114 198234759043422830))) (.seq (.seq (.w4 92825442582600306 93381529081153658 55946216131331606 138277883092076082) (.w4 307872994648984582 54959670769558774 332778032603138562 202311825337027750)) (.seq (.w4 120827443884136646 325459477060062698 324480349141410762 119980626789177971) (.w4 88314996822706742 224513702128453774 273246611912858890 178108117097582958)))) (.seq (.seq (.seq (.w4 160235074481754538 174871253626586182 175012416303207314 173041795123843642) (.w4 171493708520166962 169945660571325074 168256857954390734 166286580360090358)) (.seq (.w4 165442202705007394 162627513034150738 160094306960610202 157983296172790730) (.w4 155590797523358706 154042736689222686 152776172306895962 3308681757922414))) (.seq (.seq (.w4 181061001540213482 198375548049236514 185147435345581558 188664326357980322) (.w4 190212511747085566 53696581107521206 139966574068173442 37652984247292614)) (.seq (.w4 260299360087770106 275357115943034786 108300793777562478 95213547599634990) (.seq (.w4 107456136893500002 94789668483304030 111255988941818474 55666287360543310) (.w4 55381874609686046 55804091369328818 114635247719613970 320958016384862722))))))) (.seq (.seq (.seq (.seq (.seq (.w4 132229680109916034 192605122065928870 193308830983329126 297177044416400746) (.w4 147990011236656370 145034425029955670 125193802129281034 142219585065783282)) (.seq (.w4 201188558325485506 199640441658090658 92081855896298502 194997736751171462) (.w4 106047383301982798 247178493598172694 247243282312533626 147849213322530869))) (.seq (.seq (.w4 147427048233570402 24562403781873734 163889563449363898 163471590073111050) (.w4 160656754403643842 156293793477104058 153760338294280506 151508602903138546)) (.seq (.w4 148552973911658686 155308536436035830 159812260750102878 165160435635655130) (.w4 923385949753943 138700546557150278 144296104027426506 145878798419693586)))) (.seq (.seq (.seq (.w4 165194992945139694 165155552109858185 142921623252570666 142504788196788478) (.w4 118714435892741894 68054609602221690 193303041418005778 141515867558055882)) (.seq (.w4 255799454095183794 64390233565373346 54819096508958290 55804121447859730) (.w4 197668424716853166 167834551029142130 171212358095278786 174730889796195098))) (.seq (.seq (.w4 178953147594773386 181767987559076846 185427278223971406 188523593164854442) (.w4 193167977541473534 180220231690818586 202878391780578726 192042249404093782)) (.seq (.w4 266072564744786694 197389488010896418 322365159462339578 284370083222195466) (.seq (.w4 58197281691077490 111256680467209758 196972124426012198 202312839134256550) (.w4 329965181236350890 125330231747879942 120833289336064514 24568512423695491)))))) (.seq (.seq (.seq (.seq (.w4 118852815484420494 274930814499490262 2885236746689894 122374869002028806) (.w4 194856926241823598 197675541268469386 60450228077659942 55945297008330262)) (.seq (.w4 327286792363771442 135039396117023602 110557575770210638 273385270822636914) (.w4 194720247561395594 285350894905786470 253827810766034398 202311825337027674))) (.seq (.seq (.w4 142641265086369706 141232820607847610 324476419359182186 68055007886419106) (.w4 92820198321099906 141095506143151654 324480349141405614 81988306996399590)) (.seq (.w4 270996109335135850 203020018260708418 271028364370577922 39195745103976185) (.w4 127864133493784666 319126212783836910 7389483842508190 144889422526882322)))) (.seq (.seq (.seq (.w4 145874902884483074 149393314326446534 193168067684012586 324480117028885878) (.w4 32550083070206830 33144445183000786 15974200997118682 32621812243825078)) (.seq (.w4 32584703557701029 150241394138484866 153619622278140098 157701125407838502) (.w4 162064120695034266 200344880741290534 169664194181796486 172619775929684714))) (.seq (.seq (.w4 176842016547738434 179938352964506558 183738363937100818 118720796826342526) (.w4 264243484340455726 120406996693091946 279299251608294618 192889448937622838)) (.seq (.w4 121108309120847146 172901869411308362 192464466170942802 171353769924432922) (.seq (.w4 325463561711977518 61435579720603282 35823714635549638 204286234811900782) (.w4 144189970078831874 260149238 0 0))))))))
def a11 : List (Nat × Nat) := [(1759,694258450431205982987412139402256813777058),(2046,106390084321065884270714909),(890,1148556457270435955),(517,209002984729753820075348325507816143856887832912570587713105068096),(1013,1148531168100343923),(1055,50475961904471946518539),(1312,77076621928281924445642867),(1925,63167701212949433066501702949104515037379626572559510808865223619480157863435205942001728),(960,1520415186323421369565824898297244822157119029415118209035),(1984,74844898828188590023373714018866287304570010923111182345817857879425499357184826088734515559158184158967824737327501650595138561880426167764292447201163815186158796586128029881260890013130758)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 219206672109869073 194716863117461150 141938097123827630 199640441658478522) (.w4 184726240716987494 80014040337421730 113935357229861318 54820531021613938)) (.seq (.w4 76353482658612754 327997394776951374 55804121457435890 55241154329124126) (.w4 197673548499981942 253964296072011174 329965181236350934 125189683238216710))) (.seq (.seq (.w4 47359274088895862 39203871208833286 277925330241523554 273250760760692285) (.w4 141235964410527954 324476419359179190 127437901186896227 3315811535097226)) (.seq (.w4 201194077259894702 71151647826950 8374840490525390 7388814811922762) (.w4 129693699479768810 119418445454053730 193308835302809110 266072565006934986)))) (.seq (.seq (.seq (.w4 284370104946337010 58197281510197838 107032528540077038 85928240364455478) (.w4 103093687251441138 285351199899719634 114633435440682462 142645190534175794)) (.seq (.w4 55381939085708778 125190301785196066 324480349141405614 109989957163325527) (.w4 135178467283771746 192743948240227890 203440349597341042 201194077259896474))) (.seq (.seq (.w4 194720054013010950 47358956305222978 7397091200794694 141235968882049126) (.w4 324476419359179190 3455380760071223 109990236497054962 91553861494316762)) (.seq (.w4 319123348046417218 324476419359184286 239609294525664114 127446134493347938) (.seq (.w4 322359318042972078 194720054280132182 77759998580398747 267198834097201082) (.w4 273242656248237626 239605683453496374 203020018279452010 325463784830731258)))))) (.seq (.seq (.seq (.seq (.w4 324476419359178846 223392891828904814 285487294485569346 28641189256560654) (.w4 138564537735258738 319123348138036802 273392473364702154 8346009621963810)) (.seq (.w4 9218612789969598 70383786459198 39204656932520970 127860117699362906) (.w4 120408233590591214 219202230938831938 262272669876033490 113930276130856878))) (.seq (.seq (.w4 85923631865596722 197671826173134494 54818959075775966 55805560445142566) (.w4 327997394644960786 120829308004932658 322360310259851518 37651102910188034)) (.seq (.w4 141233890185780826 332783693394679382 142643386832593954 290699648668378274) (.w4 76351824994961974 77057393453107790 228206591142696747 10625746951405854)))) (.seq (.seq (.seq (.w4 36100276012253198 231413253453185114 284644841026947386 269871420436190686) (.w4 55665140621970526 73537590427059742 121108308912310310 194434765177031170)) (.seq (.w4 73855297779075214 2181910257532985 303642232957763586 106757014995668318) (.w4 208645016644946890 120829015833119182 194997736687471914 7107339905468930))) (.seq (.seq (.w4 11620581664170954 141238189454855722 194720247553658794 5700870178967134) (.w4 10626691845128478 273251301930893314 3166810394659802 121248965028285994)) (.seq (.w4 325463784879629166 141238189323654558 106788518814224298 101967692847717889) (.seq (.w4 275636044135601630 194714011059820110 88457009766143394 76774084510524415) (.w4 265786047693097095 95352777348291522 120545320307460698 37507659519951870))))))) (.seq (.seq (.seq (.seq (.seq (.w4 131949768374288406 118430697423971326 90146057387707754 132510278964808890) (.w4 129408230102076378 266072564744789610 35827623029706670 324480117207147374)) (.seq (.w4 332777611706306518 231417510066460246 202876360292501818 131768384568366498) (.w4 10207472967944514 492707921076054 36803980668502018 110552207189937506))) (.seq (.seq (.w4 61294476950834690 269871493580652754 106893521978727898 86063811043855310) (.w4 264938409886942766 131380797088533902 40465285717238782 121108296079704166)) (.seq (.w4 114633435492189178 266072564744785386 141095471863500262 319132187267507206) (.w4 273955590767318430 245804206265895899 202632741015324238 266916276787415089)))) (.seq (.seq (.seq (.w4 95071413937046534 107878538266084442 66639318966671146 201046308895526162) (.w4 202593296033450570 120826748039793102 319128205704369798 325463784902429186)) (.seq (.w4 141097451835299230 208685565456360454 297309050151174265 36770910471135858) (.w4 77152679431510 297316098149911814 209883853705252110 131663968375873346))) (.seq (.seq (.w4 13022068333549858 44265618796650754 244253937586864690 131240514713880278) (.w4 245799704978594230 88457009766141290 131381686051342182 3451893135775530)) (.seq (.w4 37651322062048654 141233890185780826 35827623208226730 322363570208580462) (.seq (.w4 106759287271921238 47358823104749162 13730256698147286 193308826631340798) (.w4 120125782716681878 38500789069352074 132648933479227202 273672758526150970)))))) (.seq (.seq (.seq (.seq (.w4 231587172900735046 106611931037633082 131943076827171402 244252610489686858) (.w4 44262543629553194 3448156705853078 132507603234524558 114639027274456682)) (.seq (.w4 141093019389599114 325465597548629934 202876914245504486 194720054011303562) (.w4 329965181405040598 295907317818434566 4855467010622794 19773666783339486))) (.seq (.seq (.w4 123079187849871458 316170472105908982 284363082665239218 327996467180800546) (.w4 297171452272512362 66083996852364322 141095506143151654 139265687112058090)) (.seq (.w4 201188549726642086 87616548227621894 325880426954557158 194856994827997014) (.seq (.w4 327996467116971430 55241154329120106 324474585230939766 139409074558500911) (.w4 5562779492747734 139119366075384094 11790744240070910 255939590211836057))))) (.seq (.seq (.seq (.w4 24984771830417070 5981680434217294 774071345677510 109986426608878334) (.w4 119275491686948470 130393392520560686 192180654567269146 202879306609399154)) (.seq (.w4 327998554268046998 297171452272512362 103096152604746786 113935696409599022) (.w4 54819126519072294 54959670739142162 141234375392302710 255905588222039638))) (.seq (.seq (.w4 5847368202125474 192185589481668910 322359442673181730 118712188703974406) (.w4 495057262151714 279717856237389582 40462395360218370 322359322413960462)) (.seq (.w4 229718816136042070 43136789653562310 118997414146671166 91277880004649618) (.seq (.w4 139400570264292986 123084633934204758 283800849784179774 316736969678593298) (.w4 134625374150396734 316205536202269466 0 0))))))))
def a12 : List (Nat × Nat) := [(781,3772812936367261662077667007258636),(1312,249194617226684243580596796519567085834053520489299979),(524,25211905751231408188555660384742499982339968229722297945554988),(545,11318173880563022198698234747273354),(677,10183007635732633288877512183980195),(1439,405595845869593539024424445790705432212001946128695308),(754,18777313032287171754806624041612460043),(1944,29911118883215648821447049846882385961),(640,1148531167630581875),(83,14080748902772487441596869458483704134946687077972757836091065056134111246),(1818,1605810199803040187211415694241767159536648198),(2246,704341034299327019858213647924928178352691166889243857937890969729085955834756928088376202353179492871303674093746174081798148309003)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 118581171741467417 327996466993368438 297171452272512362 103096152604746786) (.w4 73684774739975214 100841805658261286 202311825337026482 201188549735026346)) (.seq (.w4 201889341458195462 775368342837454 20205697306525834 123079003178074470) (.w4 328842644364922234 322362904392310674 103091359236951338 113929326898909046))) (.seq (.seq (.w4 141095506143151654 325464510774707290 253822253010985838 324476419190492842) (.w4 10626992494250531 4151904082919446 35821253700166202 3594748337521710)) (.seq (.w4 40471930136634314 325464510774709882 228206591175203947 10625746951143710) (.w4 4151886903050246 272925534003331162 38493934418731078 43145375590714690)))) (.seq (.seq (.seq (.w4 75650469585555322 117032724431313086 118571641235901766 37650965600996726) (.w4 56930644128107378 60448437074857126 202311808156632786 319123450997051306)) (.seq (.w4 71850102027130270 3593116075760686 40471930136634314 297171452358885706) (.w4 223392342011487266 37226377816769818 11048238581219350 255934878594963610))) (.seq (.seq (.w4 40462382408999350 197387112826077286 35823572838455906 37650965669944370) (.w4 285068032770247538 55241154355202866 141234375392302710 297171452273950810)) (.seq (.w4 7253923034768418 125331086624230982 322369372612005350 103135296946771542) (.seq (.w4 205125990984778457 35820836975354482 139128845043180398 285068032836968702) (.w4 324476419190492842 125331086624230982 332776542450028006 130396270187154291)))))) (.seq (.seq (.seq (.seq (.w4 132092142479281526 5700870155767146 10626691844997410 80857794132151566) (.w4 10203470086873714 3590040762777930 138143789902137622 55389850431589234)) (.seq (.w4 327997416119799670 139125181491125298 319123347998838442 121249171019339166) (.w4 322363527208963434 118581236293768790 125195928313864446 52712750186139115))) (.seq (.seq (.w4 303647949499338106 192745859409052846 35821515647812730 55383407895978954) (.w4 141093363091441186 324480349141405614 297171452273954278 332778032677725038)) (.seq (.w4 119423082995360802 50604466766288634 36806502014192994 10626808014642374) (.w4 7107597629587458 192745859378381914 40327486140517738 37648371320952578)))) (.seq (.seq (.seq (.w4 297171452418794350 100417883767769482 141095506143675958 138143789949067070) (.w4 325465597401304746 322359326709059046 50640381288846934 110418161127202605)) (.seq (.w4 87615393845944258 272680427848927922 125335802382978318 194714002605546542) (.w4 93244536894068358 98448795933410874 141095506143151654 329965181236354878))) (.seq (.seq (.w4 132086348635382790 125195928313859950 49892544756288882 35827464273462710) (.w4 50640213670306762 219058048834012357 121386188944909250 286192875993369902)) (.seq (.w4 251857249742162794 39198059954505118 90707211887778470 192326099458137574) (.seq (.w4 253968544010933606 203582972585643370 37651102996431994 139123248700793710) (.w4 105063157437899006 55946216131855910 141093363091441202 324480349141405614))))))) (.seq (.seq (.seq (.seq (.seq (.w4 272724223639358950 209770336686769553 134616762952909622 192327946407190346) (.w4 125190306071385446 201194077259894442 52153309021545478 319123446815856386)) (.seq (.w4 297171452366886302 50138614226035746 299420516190848322 319128149867955438) (.w4 314626057871464267 28925477505011442 272683142197085270 207239638961299262))) (.seq (.seq (.w4 35819402417737194 194720054013010890 325464510774710126 202311825337026954) (.w4 141234375579209386 125195898246469206 128567288485551687 123074935919543646)) (.seq (.w4 320257180747761070 314622905137569182 203721339255721322 35819402417739410) (.w4 194720054013010890 325464510774710126 202311825337026206 141234375579209386)))) (.seq (.seq (.seq (.w4 125195898246469206 251857099247887087 273243377791205474 139122832087127386) (.w4 55241154485494014 141234375392302710 3315652508847590 201194077519548146)) (.seq (.w4 194720054280135842 50640243857624942 25406056664467209 220364058595198) (.w4 211458078449271810 307023024912147350 193165795519958546 35823637405177206))) (.seq (.seq (.w4 64393343307023406 95210596698621782 141095506143413806 128573232698560430) (.w4 139120238006701690 322359687569809662 325459683404093014 286163868855897770)) (.seq (.w4 303359774391471406 211121298669698 297171452285355454 325459683283247982) (.seq (.w4 191620774663392682 774556589687238 4292641594343430 35823830742144918) (.w4 3448538766705710 118719933435782083 241295976527242178 118577228961751574)))))) (.seq (.seq (.seq (.seq (.w4 105062865112073210 247067798578593886 123075038974772818 278453100234611542) (.w4 207245020556231802 55241154374468022 141234375392302710 201194077529640814)) (.seq (.w4 238343005223494662 137433780201921690 241295976445322178 35821309476279662) (.w4 3310537240544302 3451206119662446 130401029164043690 297171452275007210))) (.seq (.seq (.w4 55384309818398466 141093363091441186 322369149319188398 286161863295833686) (.w4 26953756691204158 136728911829337866 65660736544511454 203723413659911866)) (.seq (.w4 119281229945443974 138982193494560498 57917163810661410 63373753325260410) (.w4 139541995035626818 36099172488119006 320536082917688758 117727306498114434)))) (.seq (.seq (.seq (.w4 247074030332877514 193308835327970730 37648371440753710 56930279168615278) (.w4 55382926886112170 54678187173021218 55945683604146418 141234375457703474)) (.seq (.w4 130397206704885054 297171452275007210 322363325228455682 325459683404093014) (.w4 46481088598838954 57498619168623918 44263518602854414 139269518201128202))) (.seq (.seq (.w4 40329788128037174 202311825337030402 37651588266135210 139123248700793710) (.w4 134615878213902590 134660494218437578 139544357462939369 121387692220292086)) (.seq (.w4 272688485134962418 55381909015169830 194716510681368114 138982515514481710) (.seq (.w4 120829015889874602 329965181236350890 325465597548635142 139017278984359398) (.w4 129408126987345525 3308454368314398 330983397899832874 0))))))))
def a13 : List (Nat × Nat) := [(83,204297286927878905933379598458522871470223272769077259),(72,699652118110165734765128926536226027290638),(890,140201558401139),(1490,41874819795734428169322227278325063691),(2288,8638285154265879162893633407389680842978416786925277870694411),(987,113262583996531),(2351,6800082281726099970911671002196592656027523621514290135910668696159212001690900463627)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 253827995313185981 102252346080955286 92818192542010282 203582981102833582) (.w4 322365159462339578 77908102159078998 247066594712063854 92677317621515854)) (.seq (.w4 231163358348385986 131660742945082974 96334911976835538 132789829738761770) (.w4 95071461369912258 120826254098368034 138982090255830954 194720054011301182))) (.seq (.seq (.w4 324480349141410762 129415175140183031 131386784062046306 319122351515832238) (.w4 324476419359184286 263393054925032343 141092619970877046 324480349141405614)) (.seq (.w4 128954012706213350 247064766322122326 109990339512962486 107461784828052222) (.w4 54819070693017170 55241132777342502 200766148291009586 37650566063656630)))) (.seq (.seq (.seq (.w4 194716519517062138 322363527190091422 138982090426488406 121389723998553210) (.w4 207237551527101914 235813260710612458 493665891847502 7389690972013282)) (.seq (.w4 193164902412652158 207245789338342774 140107809771949546 202311825337027150) (.w4 141234375572393646 125195898246469206 258613830300238835 27374225316716046))) (.seq (.seq (.w4 128704525449500358 55804121475908594 139826966214410678 107738582665596662) (.w4 121387692220286418 141240001807846762 324480349141410762 138982094612270566)) (.seq (.w4 52008671715298295 26257692734201430 193021557812167434 201194077358069106) (.seq (.w4 3064680549524486 193163742795077897 224377624872428550 251715197893155562) (.w4 774135644753158 27517737663666442 77906654578287302 76352919978052926)))))) (.seq (.seq (.seq (.seq (.w4 54959670769551366 66647273242034254 66080492184603134 141095506143151654) (.w4 134760180338593710 329965181405045794 19783230582531078 277046013175734486)) (.seq (.w4 128706467014315438 130536037020532822 15412441008899622 141093367323498102) (.w4 201194077358072866 40325531810604038 107738372197393570 295769484832972483))) (.seq (.seq (.w4 19818703720489930 19777914254336401 140809049148260915 49609966840390542) (.w4 205271805364339250 55382020646438482 120829308005058082 203301519025967018)) (.seq (.w4 322359318044673018 194720054280132182 231170350611076731 201194077415083702) (.w4 202492003755697158 241014084935943189 121950723729983650 295761216957121982)))) (.seq (.seq (.seq (.w4 129412112903250830 138982090255830954 35821515647812730 37657180369527754) (.w4 308893672300028782 295763549135635805 308854596625043026 138982090255830954)) (.seq (.w4 194720054167279262 15419252570529474 107738372197385338 324480349141410762) (.w4 129268575103129211 55241154346949362 141093225652493358 319132157193031598))) (.seq (.seq (.w4 39061053612070302 19361232901219182 310118940513599858 163889769538460590) (.w4 166568922918883906 168397329153069586 170086110295691722 171634153949434254)) (.seq (.w4 173182206193242442 175433958764122398 177404219178553570 179093026090848438) (.seq (.w4 180500349436104842 182189143463366746 184159433942306862 185707516251148302) (.w4 187255602854563830 188944426946858974 66644988434779582 131103209135475198))))))) (.seq (.seq (.seq (.seq (.seq (.w4 187960621856003346 218221492427625158 115901984032757270 106048964038304850) (.w4 105063655408207842 55381874609686098 55241132826233706 320958016446211146)) (.seq (.w4 120829028775433578 141656613636607918 199640441658085302 202878391839558954) (.w4 192042249404093782 181064652318512130 203300531231331978 120682866822938718))) (.seq (.seq (.w4 3032034328512678 37651102996431994 322365159462339578 138981557806375942) (.w4 3071110109924838 236231407108427453 90005349936598370 77898292266998186)) (.seq (.w4 15419252756254054 125333057757319022 201194077259893750 194720054013010950) (.w4 122342241444372162 233698557345470422 314197553032012246 49611495801159694)))) (.seq (.seq (.seq (.w4 135322769434543486 77901337504326738 40327185436052838 322360310336657042) (.w4 319123404051650134 205269360459224478 135045761462898278 55382020684325602)) (.seq (.w4 131384619631576610 319123347949950586 277047962973968018 322363527208963062) (.w4 125195898246469206 107773973105022722 123779795987664257 116606856741323946))) (.seq (.seq (.w4 42714951137305186 70997991556414 51863325680009234 320257180668593598) (.w4 332782860150052194 125333057757324322 322360310218820902 55382531774022702)) (.seq (.w4 55804121447859746 201188549735028342 90005444478837922 327714037653016430) (.seq (.w4 197104886203489714 100565519218054634 192743080632587982 194857243934919974) (.w4 73679762619964462 55382218248882766 54678187172103714 202311816746829506)))))) (.seq (.seq (.seq (.seq (.w4 128956748773134250 301815136529882062 267616012930977698 205275640597512290) (.w4 332782860150049278 125333057757324322 35821348080519310 203301518929503178)) (.seq (.w4 92824119610775178 55241154357429918 201188549735028342 116358539173373090) (.w4 128989677021108133 11195672137899334 31883494349144082 322363209253322962))) (.seq (.seq (.w4 207237182413542998 223424355559054663 127438918876204274 639789100500158) (.w4 51722609779605518 266777682651055370 55382020694809926 141234375457703458)) (.seq (.w4 125333057757318630 35821932166973582 37657180369527754 263713073075791010) (.seq (.w4 295763781216439693 125334780125060510 201194077259894638 263716938391692294) (.w4 123218417749400925 266776935112838782 132230878406575654 141240001807850822))))) (.seq (.seq (.seq (.w4 119842212731489766 324476419359179770 264488972994020398 253089261983565690) (.w4 117736459078010890 212593186906904066 242001789996960666 123218555128847798)) (.seq (.w4 297170825256050014 125333057757324530 322360310276491406 76352052492698670) (.w4 55383094389836714 54820101536816418 54959670769550866 55804121475915682))) (.seq (.seq (.w4 324474589534295670 329965181345664486 284961917079981742 230602302681583021) (.w4 51861783796717982 3589031468537722 54820101690560126 55381870331234086)) (.seq (.w4 141093367442380406 201194077358072866 40325531810604038 107738372197393570) (.seq (.w4 223393587677826382 230036711173194070 325183748751818754 39060977395499914) (.w4 36100731577213979 29459330 0 0))))))))
def a14 : List (Nat × Nat) := [(1602,19776044624499870425148),(2194,4868288396927566049187518164508702),(2238,41874819795734428169344745276461916171),(765,7600846782868843405371),(826,326705303942190048148321694031222819004493),(1873,594273484993629635133152272443),(1879,563541831298925375561055933886894815887364),(1864,510091748933494354496249765947),(2310,23203579980247271278832279486988523302863675809823),(224,824544837676547295284952522807)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 120404943554282493 73396474998758318 126175051749460426 117727306305444118) (.w4 2893285672684898 129415175140212834 245942813238961178 262413647891338646)) (.seq (.w4 35818839935749478 201194077358067022 332782860150055942 329960272073794594) (.w4 77057389206247170 276029446861294582 119424011711219266 44552174946553418))) (.seq (.seq (.w4 100425520262745998 55947418792822830 55812187360658982 323486643887474210) (.w4 70379670013358 194711386766905006 192466562244352062 141093019485541734)) (.seq (.w4 324476419190498338 329960272086633958 107738161667708674 305477914924850503) (.w4 55804104254622502 140110343755466274 120829028718808966 201188549906730922)))) (.seq (.seq (.seq (.w4 125330554056025250 222128264407355246 248900263496058974 110415876353496842) (.w4 71010371557728854 92819768835901374 101263932404598830 54818959046157378)) (.seq (.w4 71850785051182630 281828506257131058 120829308004932658 77057389391712170) (.w4 203019777818695326 194720054167541398 132511850865526779 305472911236863382))) (.seq (.seq (.w4 121387692220286418 141233709649698118 332783693570578006 138982094612270566) (.w4 331974680467508215 281406293841611001 200766324490050610 71709364644548278)) (.seq (.w4 281836911580845643 120833263516849738 330807414714895654 252421217431364791) (.seq (.w4 141093019386324150 203727416628809646 330700264946865566 330666755531017845) (.w4 117728083695308042 116606856908440746 13582291047752290 20619178106881214)))))) (.seq (.seq (.seq (.seq (.w4 51158092050137090 295761216953845186 120684004978402190 332782860150052194) (.w4 40325531810604066 35820978700621570 37657180369527754 118440666183181166)) (.seq (.w4 15702033216340555 3175396023533630 263118228614745682 130817185499253130) (.w4 281834523717469730 192746164554505266 118575639756608882 322365159462339578))) (.seq (.seq (.w4 331931554655311434 324476419190492454 103943506616425783 73260964668447114) (.w4 56649165070081422 54818933262453318 132514440794285074 52151269057959310)) (.seq (.w4 200764760952342942 118432947964814554 201194077358067050 125189614704207010) (.w4 107738788732933890 77094905817798046 303614393930030777 214976520017347590)))) (.seq (.seq (.seq (.w4 54818374945932318 86912608349130082 120831579929906394 35821515647812730) (.w4 89585353722627118 132506722622705302 201194077229879150 132757197834757126)) (.seq (.w4 20656930933252858 232711513674292733 92536670338615862 200912679610287646) (.w4 194857243933739426 201010644614580722 200909780507363298 132785822491672694))) (.seq (.seq (.w4 223280409723864090 231165050510974390 76213243532480094 3307960409066850) (.w4 120827177587116198 40325111097135022 322360310263781122 319123404051650134)) (.seq (.w4 89581763140064670 269445698026311534 42579908597711206 39204656932782094) (.seq (.w4 327153906086645086 263393347156643194 322360310336394910 319123404051650134) (.w4 318004357787653534 303366788074245470 41870693423580166 40329457305849186))))))) (.seq (.seq (.seq (.seq (.seq (.w4 37657115791005442 128987104529555262 55241154329123718 120830884152940150) (.w4 324476419190496302 303612508572164974 100556941984465926 41879103081612466)) (.seq (.w4 308852011202847846 123499519219275882 297173088733042654 35820978887009522) (.w4 325886242108941258 269445857830308658 105062886604871634 40323002045105822))) (.seq (.seq (.w4 85927802342545154 141095506143151654 253823747714781038 329965181236353594) (.w4 194720054094537734 75789626487511147 110411933496576246 262266910238774758)) (.seq (.w4 308856864380094886 322365116287883774 37650566242438442 325886242157306734) (.w4 80575607326181966 269445857845773878 77059717014820818 56086734580943786)))) (.seq (.seq (.seq (.w4 247912910599292026 202311825337026954 120830884150972330 201188549823634478) (.w4 219906146230805666 318843294626122303 80153369097999886 276206033317860838)) (.seq (.w4 140812150000262430 123503706642908626 193311163175733822 40331222835601662) (.w4 203439327331817218 325886242157303450 76351906403650138 107456278606580826))) (.seq (.seq (.w4 55945610540942870 194712052653688370 55382823976241294 138982575644018210) (.w4 236235620290468914 329965181236350438 47359695164646406 120410222085735434)) (.seq (.w4 39199095220932358 127868046297864946 105068100893085438 56085579266066826) (.seq (.w4 202317885720823330 120829028775303738 138982090255830954 324476419359179770) (.w4 329964983833527342 315045103814936718 105068573314583930 55241175775513178)))))) (.seq (.seq (.seq (.seq (.w4 134478898707242030 141234375489293990 35820978713333222 37657180369527754) (.w4 77063844606714734 123788566262487611 59604948587187622 202317889830716966)) (.seq (.w4 203727416572841322 231165049737549458 36808666710615086 211121298670626) (.w4 45397265348232638 52714330797842646 37649629849652582 141236011949032442))) (.seq (.seq (.w4 125195898126541770 207246021191602030 35644121594662378 295761414677528594) (.w4 201194077529645966 277192272895517702 115759236541254466 252134094684461831)) (.seq (.w4 38219254092471046 332782860152147374 107738767270809066 105063930279822870) (.seq (.w4 100417883767769734 55101580748850742 141093367386408474 324480349141405614) (.w4 77063707116899814 282817963900439175 128706226286303474 252138874821090014))))) (.seq (.seq (.seq (.w4 115764012403860334 332782860150050154 54678187199237610 97323179494410830) (.w4 55946216131855910 54959670769550898 141234375392433782 125195898246469206)) (.seq (.w4 77057994810395046 94789071679851510 35261403473481582 266769479021428742) (.w4 139823856518767502 94794770919917730 138982094612276170 202311825337026390))) (.seq (.seq (.w4 141099264259853998 324480349141405614 35825830911512038 264517185374722110) (.w4 295761401704022022 138988107408941966 202311825337026390 141099264259853998)) (.seq (.w4 324480349141405614 207238844312260070 117306600323911146 109146034882027222) (.seq (.w4 37655170371363578 120829028707271674 73679363080266698 109284568900896550) (.w4 93416176541698654 0 0 0))))))))
def a15 : List (Nat × Nat) := [(765,927837738224066619),(1966,2576175533993502962763351858585611),(146,349850320326187214299095584225140343676939),(541,23386724915529902306577455220680986944545473249344),(547,927852035901907041),(2101,9371463965530517004305),(673,927837738828193889),(270,927837738224197729),(663,68139157396755656470112803649538041940390263715510928361558955302340675575455558976716804)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 94788289805486685 66084323290584834 141095506143151654 77063707109560238) (.w4 329965181221408622 276764197611611142 208791775846534902 55382166915583338)) (.seq (.w4 325459477131888162 94233650632527786 252703671777401871 32302932404670278) (.w4 71930266060202 319128918575219686 192466587838515806 118577228961748326))) (.seq (.seq (.w4 54820539640644730 55382218226075154 141093367386408482 324480349141405614) (.w4 207238844312260070 38073757722676714 264555535087903778 118577688589440513)) (.seq (.w4 312056551606258162 2048512761463902 224410037723922510 208790113494573582) (.w4 138284420044232026 100417883767769210 132229044377290294 324474589534299170)))) (.seq (.seq (.seq (.w4 41840591180862894 254809150706353246 197953477359900322 201753544206653230) (.w4 51159603917555114 70379483627738 218360172483118062 120829028775437166)) (.seq (.w4 89580642156224766 76352052480642906 100417883767768694 55101580748850742) (.w4 55522637904414234 141234375392433782 207238844312260070 38073757722676714))) (.seq (.seq (.w4 201194077229748078 264519869643301894 93565315238135950 12039946766716541) (.w4 35826901577704126 3449234635427150 139825072191770030 98448778738205754)) (.seq (.w4 55381883199358758 202311825336632874 107736898953744218 141234375381812346) (.seq (.w4 324480349141410762 325465597548629290 138982094612270566 117171511812590583) (.w4 75790056116127550 90003515798397654 247917386011184770 253544987040877906)))))) (.seq (.seq (.seq (.seq (.w4 123363948361745462 203721133083792730 253967006301492642 76352052413664618) (.w4 60449674026879370 70300044079335122 3311035437614646 319132092730773242)) (.seq (.w4 252275480618409114 198793413933205670 55383408165590550 102813041136698914) (.w4 253824301710384730 329965181236353390 297170494589838342 198830707350512882))) (.seq (.seq (.w4 209776792015277645 40610923930390366 205272870350294258 327148580318942738) (.w4 105064239574351966 252276064658590090 77906800528263770 55241175819682810)) (.seq (.w4 253827810814533210 203723456670930550 138981557678446958 297171027152410370) (.w4 325459747638945010 329965181405040558 259594447593513990 297177362419752106)))) (.seq (.seq (.seq (.w4 3592767103280162 329965181405036650 37330729691587590 40322873143525394) (.w4 237360098742701410 252279900305427834 55383047137856426 253821209204033082)) (.seq (.w4 124204821471630966 35827846368137130 201194077407880046 119706302971847842) (.w4 125364342264898594 128004909666608229 117308517159339054 207239544610295138))) (.seq (.seq (.w4 115763290818550362 260583321924078970 85922012707757058 56085579266066078) (.w4 202317885746382370 141091756701983170 324480349141405614 319128459115701490)) (.seq (.w4 325459094968145310 126425312037637366 287178424880799802 86627830465103766) (.seq (.w4 58902193072447070 141239069893007462 35823895056426226 201194077407880046) (.w4 119278584167998470 36241679300495006 37084334651670782 37225080750547854))))))) (.seq (.seq (.seq (.seq (.seq (.w4 327289192288461986 3315802880155618 78603693405052682 36241481950239322) (.w4 37085464200675342 35823895056426226 253829898052772718 55382823857888306)) (.seq (.w4 141234375457703458 237398860837754454 327289193190728441 134060989869525410) (.w4 203727669917714066 253970635393144466 194720054013005162 202311825337026954))) (.seq (.seq (.w4 329965181236350890 71469596517382 39195702004220926 128004338508571470) (.w4 58902193216882686 286620895364061286 259171763638831610 332777946818085910)) (.seq (.w4 322360310336394910 281412354051083510 85922055856784430 202311825337026166) (.w4 201188549735031126 119705576857871366 237399028215522338 11056656994602585)))) (.seq (.seq (.seq (.w4 2323274520265546 37085464200675342 322360310278595274 286648314513004118) (.w4 221879090741319885 71474706580654 39196522265247750 206955355074891239)) (.seq (.w4 260442339439092350 39199210914647394 286615831491579810 117310729009438638) (.w4 273525505603995542 241019655454788846 203727669976047806 201194077259896466))) (.seq (.seq (.w4 119278584333280262 85922055856784430 55383678498049114 119705576857863714) (.w4 121255415950287906 83952356768975354 113366858057321426 140817471496848870)) (.seq (.w4 119700921255661310 44271815396920694 212212454067974 113373609657304094) (.seq (.w4 116466355514451030 287605529334974882 58901037671063306 203301519073675770) (.w4 253823700533838842 37655866034691122 319132187069062746 85922055646025118)))))) (.seq (.seq (.seq (.seq (.w4 55804121457429670 55381977879485018 141098495577359906 324480349141405614) (.w4 58933933010396402 36804431649506337 58904963258588362 322360310184745562)) (.seq (.w4 119705576855240806 260581402074358818 202311825337026166 141234375509221718) (.w4 332783693570578006 237072318496676443 207245724838856130 259453516576564386))) (.seq (.seq (.w4 117454919525670002 324480117157336410 113399469615156542 273525952280207417) (.w4 117728994336640510 310255889752596966 29628701013647114 319132092502049022)) (.seq (.w4 55382823856442698 141234375457703458 285313534021936134 280427792939029990) (.w4 68329856747641538 203723392175775498 119705577117390482 253968543892055074)))) (.seq (.seq (.seq (.w4 55383596919491946 324474585296340514 121394030524862086 277608653778918178) (.w4 299281934797316738 37085618859869494 58901381318901766 237357766404277518)) (.seq (.w4 85922012716014830 253961946692388390 300271774568487982 325459747638942874) (.w4 203301519204356014 322365159462339578 119707136200611414 318563300525572198))) (.seq (.seq (.w4 46945498141888114 110382922002137582 119419257335518742 293652349430730066) (.w4 16402787461046134 312789074314331142 44271816643775830 79028057644531806)) (.seq (.w4 192465222114807086 37647387690078126 322359691853112174 45531895647376982) (.seq (.w4 329969197020155526 281546520167094375 42998801209298570 126030444566613614) (.w4 68328130079163138 228207033796594962 260582166400016138 204704750))))))))
def a16 : List (Nat × Nat) := [(1479,80094708781406576768077102314616537230),(2364,13825859699),(25,113260301803535),(890,4888570806531881757362124699361310),(2036,2810106250321761773312326707246869328699703308),(889,30602465377783332230110332208923648003538751266828),(418,628935803879943430093622599694),(1830,510092051829297783027719610483),(1561,411605914115087257721462509510624014713306291691549689917892040332969284791282695673000928582771121555597759154494664115022811056456793092898827)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 111255907324336229 54678204346730142 253961272452908578 129834157864590382) (.w4 193308835214331510 332778101347257706 322360310336394910 119706302971844182)) (.seq (.w4 37655140076037154 219806842171106158 7389686668264133 59005161761871218) (.w4 2044797530867898 324480117157338318 44271815346326774 190632847332413166))) (.seq (.seq (.w4 319132410475118794 25826297670735262 201194077261070342 128391621271299234) (.w4 190776136101339426 126038338649394926 8937734611469190 493369337906182)) (.seq (.w4 313353149581688838 35823895056420782 119707136080683978 40467970286617646) (.w4 212024961588503714 2470824030965502 15552461002571790 141233915836825810)))) (.seq (.seq (.seq (.w4 322365159462339578 126075507548690006 128004299807989741 332778101428387898) (.w4 319123348104222366 329965181405042078 135426725863695366 249459034333184766)) (.seq (.w4 126454718752300810 318563464830328590 25122404057419534 774071258383074) (.w4 193164279386800198 203301493314360694 194720054013007510 54820530979144830))) (.seq (.seq (.w4 54959670739142162 126034563325038366 260583205761262426 55241154304607862) (.w4 119706302952838774 3593116084151330 201194077536459930 68088466885518498)) (.seq (.w4 11049213561340189 37225072112894206 100560614103647262 120405085524530658) (.seq (.w4 39201027685031906 212028639156047122 118295680805179106 136167662486620046) (.w4 105068487485754878 59605721584043638 253962483613107750 304064578583206958)))))) (.seq (.seq (.seq (.seq (.w4 141093019485149286 203301519204356014 324476419359179770 3598738176418046) (.w4 194720054013009050 259172239318164642 136445010225988642 128009209160991034)) (.seq (.w4 35827846416111498 7394660523115566 324480349141410762 52710343725908874) (.w4 313915438149476074 322363359603527394 207237182351278182 105062354212296806))) (.seq (.seq (.w4 55241154303302894 119706302952838774 201188549735031842 31922381236937890) (.w4 126032845624384193 58202903596566154 202311825337026206 332778101347262914)) (.seq (.w4 322365159462339578 297177109016680022 257620082259201354 58902630004791398) (.w4 219762560997854698 194720054011307250 324480349141410762 116470181382029414)))) (.seq (.seq (.seq (.w4 59604102289760446 55240256652509198 202312564026704774 258191265488510514) (.w4 192325639979863534 332778101347259750 322365159462339578 297177109016680022)) (.seq (.w4 257658719784996170 51862887593477157 207245522975393042 105068234082684282) (.w4 55241175775513178 141234375457709102 117594042083509242 319125908025318554))) (.seq (.seq (.w4 201194077230011806 219799197250167970 51862887593477157 3735868071543930) (.w4 324480349141410762 36241095383753743 88453517989711350 36806639253134598)) (.seq (.w4 294356101286797666 64529923031505722 115342070522907222 124904995811691014) (.seq (.w4 35822000966145394 117594042083510138 319125908025318554 201194077230011806) (.w4 302658393519367330 306603165214414950 93241427209690006 194713835100249154))))))) (.seq (.seq (.seq (.seq (.seq (.w4 298161892334078162 119417277176155638 240457770598604478 36805913449006110) (.w4 294212949966521886 89727916467888226 194015864253386046 120828998735566214)) (.seq (.w4 325464510678503342 117594042083510138 319125908025318554 201194077230011806) (.w4 92084209723843746 140671326612556102 52144839340920738 51722583943482746))) (.seq (.seq (.w4 37229294065748470 40322684164973582 193168093508339338 201194077230009674) (.w4 80116364957918370 257770706644837518 297173106097588594 85923825389210954)) (.seq (.w4 55945610541467174 324474585296340530 97890669225904646 120830884079537470) (.w4 244674921973719935 319687852900293594 192319678624767590 119706302851126686)))) (.seq (.seq (.seq (.w4 54819306964984866 97322896002975250 202311825337027750 253823378413260714) (.w4 283695279618198238 138559976753794921 129268575147303807 319685679673052754)) (.seq (.w4 121388882095705326 193308835395476198 319123348103960198 59612163944551838) (.w4 100417883767770278 55664582241879606 121249652111246890 97890669225904646))) (.seq (.seq (.w4 141238726183689266 91729302617527894 129126746759961745 319123348035014194) (.w4 324476419359184286 193162677641578867 324480117157336438 134483262445362335)) (.seq (.w4 85083678072442726 88320429807310710 244675785219181626 194856921879743022) (.seq (.w4 319123348104484502 325459094968145310 95779607099539562 107454758185536206) (.w4 141095506142627350 283660095246109406 119425661103968174 134483829434649135)))))) (.seq (.seq (.seq (.seq (.w4 35827846365646698 37657180369527754 15941882749199214 3314510055408138) (.w4 324480117328909654 190629729012062751 39061535943229462 193308835317747462)) (.seq (.w4 322359691968971770 140782670639732310 35827687448584954 37657180369527754) (.w4 53132693905318766 53273439985176482 91415447886831426 318707509240076222))) (.seq (.seq (.w4 105908321104366970 91700083879119298 194857244002948442 203582985470285222) (.w4 113929919604395254 54678187215883206 95210613879016230 90286798945977902)) (.seq (.w4 253963785123335186 92817922170228074 141095506143151654 117594042111165486) (.seq (.w4 319123348026369266 219770751679796638 329965181236354202 213818228539991046) (.w4 259453113987565754 25966081636237370 193162677601632970 324480117157336438))))) (.seq (.seq (.seq (.w4 243022020874281838 329963278713824125 298823555560318194 134478292942652650) (.w4 3169275960826842 197251005320072770 119418557149946546 120830884257923178)) (.seq (.w4 111254803514459670 55383034246012798 37651584028182050 332777379901540218) (.w4 194720054011301194 257626679305511882 324480349141405614 107180189593799215))) (.seq (.seq (.w4 198655068875463830 242283041590682506 138559976525335738 203019773523727702) (.w4 55946216186514522 55522637904414258 253823378195156342 283660095246109406)) (.seq (.w4 55241154335540642 67344037213181558 119707389405895842 322365159462339578) (.seq (.w4 141237931706884438 91700376017901142 285769976280025539 236934931147855334) (.w4 242283041590679054 203020018260708538 236970446242123082 0))))))))
def a17 : List (Nat × Nat) := [(225,94907539546490206062632971),(1830,62267096170554832865861747),(2307,5152242105384385898865814426574895),(1808,5172611196785755232508819870457994),(1561,596749366031723847333371076655),(360,4995712691236669785001926176419882602536189999),(2015,42373219607875905858249065965651312755),(2271,5111761487559884502121892431896634),(604,41210936145341153819788181310324203548),(1831,30906883569768847378598728123243675654),(1671,28580998342565322712356522715632713734),(651,510092051829306790226101690415),(624,4178674088584685074330646967959599),(1683,7741262639107043304938820171921672684367450302073963534398326161643508485889069408402)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 97886241097456205 129267484240550479 324480117157334790 315051036137524199) (.w4 322360310456983890 319123404051650134 3315668847797410 107180318439444050)) (.seq (.w4 322368955949584302 107216684109076054 257201696332651677 3739282313118806) (.w4 285812556712059850 48910162303455057 137148706102643002 257767674237485130))) (.seq (.seq (.w4 116468992665522086 121389595060275778 15554763310041274 90284917702068674) (.w4 50738662943956862 332777379901539374 194720054011301194 55522637904421834)) (.seq (.w4 55804121475910626 92819768803527846 141095506143151654 201188549840018482) (.w4 219770751681766562 87929433319343994 63412239390021381 119703180417369870)))) (.seq (.seq (.seq (.w4 327709188388392202 202875896311121538 92010717273986466 140811986713648273) (.w4 201194077523739642 118713490080375814 49894993751119806 43988314209846662)) (.seq (.w4 257344899232236814 63405900049354106 314903237661631242 97885721542986178) (.w4 60871869306309126 113928841605614562 59604291369633622 55944833152780878))) (.seq (.seq (.w4 54959683618932246 253962483562776114 219770751567993902 141093019485541738) (.w4 201194077259894702 37649333385634822 332781653263326370 329964983833529674)) (.seq (.w4 134058928145864807 300123885966533886 37657115791003430 119705095893359778) (.seq (.w4 55382020767818606 219765391448802850 201188549735032050 273213052294472866) (.w4 128004836724113498 236934261115395850 283660563287447370 35823895056425818)))))) (.seq (.seq (.seq (.seq (.w4 67352725981963118 120830884257930394 66079457079528014 100417883767770278) (.w4 95210613879016418 124629220005840430 141234375579211878 318463654130423382)) (.seq (.w4 35827846530010917 37657180369527754 240986422324044654 36810388833635630) (.w4 51721042037638462 136173293224133866 201194077259894702 194720054013010950))) (.seq (.seq (.w4 134062527402280058 315045030810461426 79454011209878906 120832743867226986) (.w4 257902596615111674 319125907955322126 93240271861650846 219765391448802874)) (.seq (.w4 201188549735032050 314945032232838306 194716966124460905 119705095893359778) (.w4 202311825337026206 141099487731060182 324480349141405614 49722169885401946)))) (.seq (.seq (.seq (.w4 51026863666693514 121390247789527826 193029164283011706 319123451187107186) (.w4 634458228364702 320249539927802902 78606030033063710 128004304242547718)) (.seq (.w4 207237182404632330 55383047181509466 202317885535749690 67344037286448598) (.w4 120830995800202402 203727669976043434 194720054011303570 324480349141410762))) (.seq (.seq (.w4 308292599201762634 211108413767798 3449161568420890 257937827943350354) (.w4 242283290923306789 319128450524980066 55241154355205534 95210613879016230)) (.seq (.w4 141095506143413806 253823378195156342 297171358023617246 257623711506566474) (.seq (.w4 120833289319291954 324480349141405614 329968200777111655 24567308792734962) (.w4 133071455033557018 118714457380554610 205413650887286662 117877363988171214))))))) (.seq (.seq (.seq (.seq (.seq (.w4 219767650598854034 195001628014349330 120830884257932142 66079646040918062) (.w4 55946418037394598 55522637904414258 56934891891658022 124629220005578278)) (.seq (.w4 329965181236350890 128001130240091142 325459094968143642 219806928129035674) (.w4 326168653391009537 128007452377417918 325459094968143642 105062246688562222))) (.seq (.seq (.w4 141095506143151654 141233757029076754 124632948293047894 120549824787621106) (.w4 78750323752897914 207244977514549022 253826002633302986 136030644547159102)) (.seq (.w4 93248518258761982 55241154346944058 141099487642457718 324480349141405614) (.w4 312123504970867323 136446186863533197 322368955949589746 266390783438952022)))) (.seq (.seq (.seq (.w4 11757217709366689 12599967441552510 197247496407424606 266354405049306450) (.w4 35827167863443230 325459094968143642 3451755930655790 319130116897439826)) (.seq (.w4 111255606922646942 202311825337027498 141234375579209174 310582354782525014) (.w4 248798434114473765 283517270433009441 120547742781218230 207245935357527162))) (.seq (.seq (.w4 238623493253302694 135749895537495410 35820931593735966 3451755930655790) (.w4 119706302796334142 257623711206155298 85930074444866414 55241154346945626)) (.seq (.w4 80573880729275374 124629220006102582 329965181236350890 332783268186366982) (.seq (.w4 136446586510023583 207244977603814474 324480349141405614 257623711319528862) (.w4 325459094968143642 248757417230012130 39064764749817074 331411339852975910)))))) (.seq (.seq (.seq (.seq (.w4 327429909161516457 238623111198215966 315607779755369674 248757417245216118) (.w4 105062551833612002 2886804337527178 253827810520532030 122516134932977270)) (.seq (.w4 141234375381814742 194720054011307250 324480349141410762 257629904657785086) (.w4 71496393851967 3879487196041058 3733853458071894 40471930136634314))) (.seq (.seq (.w4 18376091953374370 310541037004326158 322359331204435886 18411328956864086) (.w4 120830884326350545 202311825337026954 327322865986899882 197250983901203521)) (.seq (.w4 121251541897385458 322826623443078514 84942536913789697 119277763798705110) (.seq (.w4 113930061371474442 55944850360831066 55241167185708582 253827810782815338) (.w4 141093019588826742 35823886465699758 257629904657785086 322359318044673086))))) (.seq (.seq (.seq (.w4 319132157200111190 26955194631820702 119565208808267898 198939833807997598) (.w4 120122815834428942 299280968464278614 100419103788305958 111255907376237550)) (.seq (.w4 55663066107677642 130817185546962486 55241132826232362 253827810782815338) (.w4 192321568259774070 141093019485541726 203020018457841582 121245460274676730))) (.seq (.seq (.w4 118431745461521778 322359318045196722 319132157200111190 122908292340061598) (.w4 141238408372620234 198977526509666398 85081178310906729 128287510184792926)) (.seq (.w4 163894047226532646 166005062431740666 166849440150131410 168819704827155098) (.seq (.w4 170367791431095866 171915822199935558 173463852968907254 175715588359918002) (.w4 177826586262835578 179374642801873210 180781953262096658 150840005371433170))))))))
def a18 : List (Nat × Nat) := [(1683,14081274710601143497003832038756941408131063160942641815039034187433894034),(2030,23021327155086863759245654484525563014294840664076),(2015,623984047006389918005884993581),(1754,91057270037579550771256968074566049838),(1830,7600963888007181639795),(1832,55664343270280046816353278499215253515),(2262,510080262293475060252124889117),(2217,1257824158270057759526339584157),(1892,623984047006331370111217549324),(2354,5111677313076272421327915029209119),(271,7600963888007181393966),(2206,21924821789913001853058484940999489169075113959436),(2325,42374274312984150684757338096606986355),(2293,25613689472034486148556432103209509783651937443400160487104658),(2160,42374274325365969150611299536137363501),(1413,2676342617833100596618557576680958013789552646),(1071,22395958899547863145322088719555263478383673625817741853085318335364340904274549849444084804345884)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 183737371800572093 148416814890815634 44266447957333102 198936359068045394) (.w4 144752941463048262 186129720126672902 276201983258333166 199360379727319750)) (.seq (.w4 142500385784272414 247074292568757486 66079727658931454 54823485939451474) (.w4 55241132950488614 253969497498914786 255798045348404270 142219542095271282))) (.seq (.seq (.w4 141093650797760450 203446195053727666 172901869411308362 194997290000782754) (.w4 192605448473220446 3737405677962234 203296450992606394 3308497074195750)) (.seq (.w4 324480349141410762 304066098994553710 56795116639789923 66648312560682786) (.w4 295341431351610822 3316610550014294 35827846368136486 119706302850999150)))) (.seq (.seq (.seq (.w4 38210342145041442 324480349141410762 293792502957253059 64529888664553306) (.w4 93240267566156374 295063843163540386 304635121923722698 297173149056835926)) (.seq (.w4 114638546506157386 2885486001561795 129690181789352378 315607938783186326) (.w4 319132092772459606 253968543817471390 55382218420456810 141234375457703458))) (.seq (.seq (.w4 120127801401254918 86906526788952378 4155859747801594 19211051859910382) (.w4 3733664576507442 285067470129667118 55383678547462538 55804121475909154)) (.seq (.w4 202311833927223954 332781451595157418 37656557686689710 319123348154811454) (.seq (.w4 201194141951268254 191201731960087714 126597002440803234 236937920407740158) (.w4 29634804164790790 17241353822732542 4292495542518170 2885503210684534)))))) (.seq (.seq (.seq (.seq (.w4 122938115253929230 119703425220939618 285067478595993706 100419674779093582) (.w4 60870666720316386 55664582241093150 332781451595154986 35825552759653422)) (.seq (.w4 88322611746906990 285351277291834706 85923924106873946 141095506143151654) (.w4 141239349116214318 322791331897349718 129135237892842431 16962499038356390))) (.seq (.seq (.w4 47643095369451822 208363898075415018 70392450587214 278589984905432614) (.w4 121251537592844398 66079083619224762 54678187215883430 55804121482070822)) (.seq (.w4 95210588108424898 251015298479883822 88320635915674866 322790137772578278) (.w4 55241154352716846 295063894736836214 268457233744208322 19212056585896018)))) (.seq (.seq (.seq (.w4 194720054011306942 201188549639218122 127408623516329122 196965707705162318) (.w4 3729631506144718 92820061036289070 55383678505389146 55946418037392930)) (.seq (.w4 55522637904414258 251015298559579766 304072348122162418 319123348154811438) (.w4 201194141951268254 45538402521254350 41558755624682558 67065006054769734))) (.seq (.seq (.w4 123641605371533902 37507853025092298 2604470316502430 196965832460016798) (.w4 3739475664773374 113929013397228730 100417866587376622 95210613879016418)) (.seq (.w4 251015298479883822 35825552759137522 119981404096242542 111261692774784606) (.seq (.w4 55382823857888306 253824366141965858 322785739825815746 201194077526360506) (.w4 88349124700873890 18651898593611481 257769211835780398 88316542896898406))))))) (.seq (.seq (.seq (.seq (.seq (.w4 285351277291840446 327291607213345598 73678697335162450 253969497244894758) (.w4 295063804599540782 141093019340710338 319123348224806830 38210342145037726)) (.seq (.w4 324480349141410762 125476170579616195 329965181236355522 119706302850999302) (.w4 327429989968487458 253544660752338510 37928841387118330 140529901944118066))) (.seq (.seq (.w4 120831013125164466 35823903645967602 119706302850999150 38210342145041442) (.w4 85927982897636298 202311825337027498 329965181236350890 49891569799373830)) (.seq (.w4 303360023632479238 122938171194671198 35822000911361250 37657180369527754) (.w4 301639727013897070 282284331123016022 42858523032099861 282253033865282574)))) (.seq (.seq (.seq (.w4 319123348046413906 129734682126001098 122374967717207469 35822000906898878) (.w4 201194077230015342 53138015185511430 122410208034753978 35826957385010777)) (.seq (.w4 37657180369527754 293652898040226670 634849868981074 53129512137195534) (.w4 105911408994746450 84938718582737446 89869358380422642 120406996640009966))) (.seq (.seq (.w4 248057706867264814 115337505114102578 194997736687867242 322360310336657046) (.w4 120830884122791286 85921948272237614 55241154355202986 54678187215883206)) (.seq (.w4 202311833927223954 324476419190493098 56125015866147886 131100211190894341) (.seq (.w4 141233757060927066 37647392063161338 322365159462338642 323598151162467926) (.w4 135323096107517162 89868366289904394 251005424331724126 120830884257932530)))))) (.seq (.seq (.seq (.seq (.w4 55241154310637962 37651588266137206 322365159462338642 140809246823618134) (.w4 304071205783930426 296295078426641470 131106601987539302 140815336914362198)) (.seq (.w4 332781451293819898 55382218267499570 141234375457703458 304071686617891886) (.w4 319122343132464190 329965181405042078 27662781848986630 35826411767139922))) (.seq (.seq (.w4 201194077230015342 53278894553146374 285812393582071650 322360310196673677) (.w4 319123447001323094 138564670964540287 253961891072516874 55241154310638954)) (.seq (.w4 319689514930214518 201194077523738706 4266031208932358 303366873876202890) (.w4 310822735330607446 194720054090474250 310682211667118586 163889683540414262)))) (.seq (.seq (.seq (.w4 162767881155711498 164315873264603626 200063126592491918 167411969165300042) (.w4 169382242464370974 170789561514922214 172337630938599610 174307904237408398)) (.seq (.w4 176418915025227870 178811413674659890 40467188471238674 130825195794010118) (.w4 273525952237998074 142923040579591174 128990256897006626 179378972163251778))) (.seq (.seq (.w4 182612433964700666 119277763889665126 185568063051863186 2892598233211774) (.w4 141515867558055882 202878391787261874 192042249404093782 181064652318512130)) (.seq (.w4 297168299910829706 255800180061834570 3739699125358562 66077988177126346) (.seq (.w4 202311825337027278 188523593164853162 108725484528276734 141237815650622514) (.w4 171353787217417814 171389018829161518 0 0))))))))
def a19 : List (Nat × Nat) := [(2160,77078355980785944030888051),(1942,631411687131714495030613663840),(2005,22931150516638246531302235670789062667),(398,2843688057485581371761721865298388093420298287),(2271,623983439628835999150521311244),(1217,1563334042395305735833894348940744072169878617638664790033)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 273384282864030469 329966903422296514 121950161380610823 121809810441437186) (.w4 43981657274779006 171351661021693418 55382218409575994 251011484733736482)) (.seq (.w4 141093019485541738 319123348224806830 329965181405042078 304064509915243526) (.w4 297878433978424923 64248396544019138 117447467977606686 193871798118454686))) (.seq (.seq (.w4 304348612281210318 124911536999172510 125185998046298230 291398092889064474) (.w4 236096119833693526 86344332503615322 289288310583528026 196402951025269794)) (.seq (.w4 37647366218254854 121530658855521738 300272668016971246 304071686746215810) (.w4 35827846368137130 119706302850999150 38210342145041442 324480349141410762)))) (.seq (.seq (.seq (.w4 236513023567241667 192745863682138550 55107670141412206 66647118786535454) (.w4 4160098996001906 2323274519217402 36947428246749186 36804444606628894)) (.seq (.w4 37648508892423182 125471179685432778 192323694434656722 319123348224806830) (.w4 325459094968145310 201194077230013594 304069667973571590 248159215276852286))) (.seq (.seq (.w4 131101207618324326 111258926893439794 50702418665866834 251007047917832038) (.w4 253968543950644466 55241154335542634 141234375386404470 121393997486163594)) (.seq (.w4 494159657240010 37648371238503458 322359331075859310 45675205821142614) (.seq (.w4 193172272356066366 128953557593429762 276163875028278874 122937917972223522) (.w4 303649474212728254 256187398085354350 127441715105040106 56935789734989362)))))) (.seq (.seq (.seq (.seq (.w4 259312526752549454 44825016790877610 492652109955294 36944726712320002) (.w4 40331201085113374 193027334387205770 194720054011303282 45679152597376154)) (.seq (.w4 253821226615641858 105063157247319090 125755119912420902 329965181236350890) (.w4 260860698248848390 304069668048149674 201194077466461246 319132410598073506))) (.seq (.seq (.w4 325459094968145310 259453139876879515 44825016865070682 245938831801647326) (.w4 36947642995113986 267613457290167326 40329251259098126 192324102231754002)) (.seq (.w4 194434765103632302 325459094959883310 131519296866034542 201194077536459930) (.w4 131625903443879074 47787668017709646 41451041046203758 236509471801673222)))) (.seq (.seq (.seq (.w4 5137564762441226 193027351710859382 119706032388904310 194720053980636194) (.w4 245942770269883750 122095696179303830 49891938931674666 26958240751485050)) (.seq (.w4 83113095531007490 70895092305570 231587172900733530 55100605825616442) (.w4 131948896555567570 193447365201301034 325459094959883310 194720053980627050))) (.seq (.seq (.w4 38213726423420278 329965181405036978 245942770269889542 131525107899110806) (.w4 21224038420915442 265649072597442605 243976538762970814 235950073684891426)) (.seq (.w4 95077439826500546 60449231690992718 55381307672697398 65938766838171158) (.seq (.w4 211129908922050 86907080618871178 4292641680460806 261001698899860954) (.w4 117445818686577218 141234375381811802 35823641645094534 288301893980853626))))))) (.seq (.seq (.seq (.seq (.seq (.w4 131519296987794762 194720053980636402 324480349141410762 114634633571929462) (.w4 131382128427861054 194151417668901710 14285852593986714 41875563932096434)) (.seq (.w4 774582350316742 236509475887185922 141231265724702294 325464510678508786) (.w4 15270105536857134 324480349141410762 13722546358813190 131803194145571582))) (.seq (.seq (.w4 211632385890710 192880854496509954 26990049204442486 17522493757915777) (.w4 131801613689618834 26958240671669166 92119753608203922 88455192968366666)) (.seq (.w4 127582559954863974 18226151354866462 193028970857038258 194720054090470774) (.w4 288306678574028154 131519296987794762 329965181405046002 129410875877172230)))) (.seq (.seq (.seq (.w4 122090937355537594 352532218485914 230458068842381942 131804663012721530) (.w4 92683244849924666 15553174000306150 126175185071311314 12596402719755818)) (.seq (.w4 120829033070398738 325459094959887738 332781653276295274 324480349141410762) (.w4 12632355770272262 58056226358633141 117312197766612510 15558456950591018))) (.seq (.seq (.w4 35822000917515626 17240408931112314 3870407631373338 37651227481145702) (.w4 2895050734641154 322359331075859310 19220569514907222 332777805092163254)) (.seq (.w4 113056930104937870 55101885745536226 312652357126261766 71496451820886) (.seq (.w4 19211051563679862 132789318743166646 37653323482994310 3739475664773122) (.w4 319122343202459290 329965181405042078 129410875877172230 245981807324365886)))))) (.seq (.seq (.seq (.seq (.w4 236090038186220417 85922008376346150 131948377016960542 332778101347257706) (.w4 66645104350271110 2894874652909014 324476419359187822 329968973672423426)) (.seq (.w4 245942456833999934 230359946123744670 252976749902627289 303404579482706350) (.w4 235953604093085509 94929216220895026 92536580125165078 303367750102092370))) (.seq (.seq (.w4 115342573009312146 245942457018027702 141093019426163206 35823637357596590) (.w4 37657433707713914 2895050734641154 201194077407880046 122090937534063778)) (.seq (.w4 257911009311169690 261001681757081270 3730692463984842 282253059439658110) (.w4 119706032200417362 194720054011307042 324476419190498250 36945156212694267)))) (.seq (.seq (.seq (.w4 12033641809248366 229898310220553683 29316453665013870 15277063621116298) (.w4 79168846663978642 212872939525705006 36806532091552122 212233676718922)) (.seq (.w4 257901574116671490 104787257149033678 200904437583121234 89868851441109410) (.w4 40462395384729254 122089859230669646 203582981117775210 288301893984125946))) (.seq (.seq (.w4 194720054281047370 332781653276295274 324480349141410762 113512732390097983) (.w4 104780741611297086 115341610958261158 259312866118670082 36945152192611350)) (.seq (.w4 203301493256163242 193444771003176354 3735485825877038 201194077536456346) (.seq (.w4 288301979734582278 131951465187052874 117304951068662938 84657492744799318) (.w4 109009656813260478 194575511232257766 131951327556476930 278345012885883387))))))))
def a20 : List (Nat × Nat) := [(1395,2810198822247317810386130703111981498864058460),(1942,2231561964242856913406164856811479616804289691651363946507),(404,18280955611080773105392916605425253747422554016110796775473163),(1830,927852037110251635),(1908,196021420659492842731121499320353455980556),(1832,70454601089713899351309505663636455436),(271,927852037110104179),(363,155354568784367852976554015),(638,601666417482626292921802298687140275683340),(1977,4333903)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 259309945687836093 201194077230007570 208898111765161122 324474585187682810) (.w4 194720054159414918 49047269252371834 7116350922884262 322363527196378202)) (.seq (.w4 288309814016549894 37084334626251810 298470164448870714 132505696096166893) (.w4 298440864467062422 29488530377872734 54820075694654466 51158079172839930))) (.seq (.seq (.w4 278314707565486462 119706032121775230 35827846359098402 257629810238366574) (.w4 324480349141405614 132508024146922055 104781884300264470 70637263324694)) (.seq (.w4 203299612209907118 207237117690320538 288301893837332198 257623986384473418) (.w4 194720054011307250 324480349141410762 58484378817299887 55101572159833770)))) (.seq (.seq (.seq (.w4 79453551441677242 299279392244960610 3735756300947374 207239540083985654) (.w4 288301893837332198 257623986384473418 194720054011307250 324480349141410762)) (.seq (.w4 213429790636153431 259881043045583058 259453586424135954 633389581147766) (.w4 237214168381587462 11614736391409302 194433150293968302 38213790767322522))) (.seq (.seq (.w4 40470521392991502 325459094959883310 35827846476533402 201194077407880046) (.w4 131344823604159650 3166694538549642 221837821609976686 44271815512261870)) (.seq (.w4 92684120913282318 132793321506014750 256222126019910230 7812509245836550) (.seq (.w4 211121267082246 192464384433259554 193444770945109354 325459094959883310) (.w4 131519296866034542 11612404130456818 324480349141410762 38217248334875914)))))) (.seq (.seq (.seq (.seq (.w4 226238958424267930 273667712127404346 132508350454504018 278033975700430050) (.w4 103515676223278242 114638185477114442 202876776806550022 129410175864739326)) (.seq (.w4 117312515787653554 2330086337349038 332777804866588590 132788519759582554) (.w4 230039434102512214 119706032122298698 201194077259899938 329964983833535494))) (.seq (.seq (.w4 45679224633924762 132479072932534018 55100077544644318 324754509830360022) (.w4 117308749084428754 36240141863819862 141233756973105218 288301893979800570)) (.seq (.w4 194720054281047370 129418276115382378 201194077237347758 131382029832103074) (.w4 106651693774477706 245805675187605157 219342577551214982 132789864048951882)))) (.seq (.seq (.seq (.w4 120826808138925290 324476419359179770 119706032121779578 131384387764167714) (.w4 40322412493248906 306600661253588242 55102779079074686 194714341884500802)) (.seq (.w4 288306648509912710 322359571715788106 50287825677129302 27515293813768210) (.w4 322368955949586594 132616670794683990 119143292841566130 231586348268195474))) (.seq (.seq (.w4 55101555027287774 132788519756962634 207238707110287522 46937522196257750) (.w4 15278390624583686 35821378230095510 119706032121779578 3735485825885218)) (.seq (.w4 129410175994498714 201194077237347758 38218090328302754 55100970879719819) (.seq (.w4 249739770536987998 778108560802834 2607287840083606 15558456992800342) (.w4 324480117157334334 39197445829891470 319132187069063170 113085473363631703))))))) (.seq (.seq (.seq (.seq (.seq (.w4 228912147129763366 120826632104779226 121251249835156722 102354094824557062) (.w4 214560805778950934 115341843076684694 132795576404871378 103515624689437190)) (.seq (.w4 228770468856662602 202877399718366886 198089108110906786 325459094959883310) (.w4 131519296866034542 51162026302317810 329965181405036874 230039318140232710))) (.seq (.seq (.w4 54823381769231514 219343428001008038 313637167257421258 493687211492350) (.w4 37227490262581254 250727879339607070 67349212572230670 129415140785587290)) (.seq (.w4 3730709535851950 257628770797421614 332783723440573770 322365159462339578) (.w4 119742320572700246 320536164522067117 53029173126562938 55667975310743557)))) (.seq (.seq (.seq (.w4 115623936495783262 17381086269609986 131378997309282226 201194077339067110) (.w4 193449723099948038 45672967964001138 329969197021730562 84768746458515326)) (.seq (.w4 62279652215818630 120126367865441034 495250566095162 319411587513257622) (.w4 67493218599244458 192180624548764014 329965181405040558 319128463410275334))) (.seq (.seq (.w4 194575511328724382 119701264866018162 116745773432508058 131378911686337399) (.w4 209348729879858870 64108956256246142 96624422766052886 322363527208966618)) (.seq (.w4 193449624315569158 87611116054451606 47359299836415530 132369859356591550) (.seq (.w4 319123348212352798 201194077230011806 119701264701924358 332777805056115986) (.w4 64080490198672546 37651322060088038 194720054275408946 329965181405036650)))))) (.seq (.seq (.seq (.seq (.w4 132088457189729286 131951550905781578 281688164095796087 290981708701568554) (.w4 229050801327115478 51862913363148818 259312866265597374 319407679207048322)) (.seq (.w4 194720054011301226 201194077230011770 119701264701924358 332777805056115986) (.w4 201333151786312866 19077026210092350 40606714841730742 28503234958001174))) (.seq (.seq (.w4 37234255034125974 70383820146050 52293741830669758 203301519191903934) (.w4 3735485825876986 31042518416827338 207237345431588522 131951465193868954)) (.seq (.w4 61861013234951031 127582177487031810 302384550398201106 17671340147810966) (.seq (.w4 492707956987718 320533295532015618 3731139271009158 37932779686134642) (.w4 260860883906658386 324476419359182222 52325103680558850 87610974349495969))))) (.seq (.seq (.seq (.w4 117730802410262018 3879788146786330 4158153276727286 320539145229369358) (.w4 131942789078909034 129408698218513462 201194077340245238 132791762647720966)) (.seq (.w4 207237182223222222 99434426666754967 232852212709399962 203301493206222558) (.w4 194575511328724630 119981739014653663 44687307239786006 131384941612308486))) (.seq (.seq (.w4 17241448319358898 4151886903050246 314479805486932630 320533334187773622) (.w4 192462181118056814 203020031145350502 193449722944231062 37932779686134642)) (.seq (.w4 260860883906658386 324476419359182222 132791762647717634 332777805160580558) (.seq (.w4 52329230958399146 36804431649506337 122090928690627498 194720054011306870) (.w4 322359331005992618 319440308213585494 0 0))))))))
def a21 : List (Nat × Nat) := [(1977,510069683823523957038337351711),(1685,6734265105730893903036814358585356),(2307,628935803879871363153735933999),(1781,6774834877302817299717822184022030),(1576,4137921078915364359087072603381772),(850,113263188123763),(376,5152016794855962885679085762625565),(1359,628949707006538397337183182925),(439,5132048860713155354329664248340637),(2269,5152242131378246510579385505366063)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 332777805160584961 228350617791997090 223289158644206990 127579321355273094) (.w4 26669760486248086 207941208903713522 193308835278422954 207237345349014926)) (.seq (.w4 201194077241019710 132795975835919366 194720054275417266 207984893079391914) (.w4 204990944390878801 26535512815343799 218081794258178730 493369384182430))) (.seq (.seq (.w4 17944568783896598 105207876265116142 99714209225837446 193025028017559854) (.w4 203020031164355954 3735447058454166 15555132490580850 131529085102531530)) (.seq (.w4 319413816676787442 119701264854360942 229051501516885334 207246021347705978) (.w4 218073762559861939 493369340142238 17803831295541266 2885696383025646)))) (.seq (.seq (.seq (.w4 201326207908253070 119281367307191426 207236898686051190 119701264854360942) (.w4 322369372650537066 207281038329714262 257940357679750305 131804293547754101)) (.seq (.w4 132648310713292662 54114979586573514 132512284644149426 257903476975015846) (.w4 4716159740611926 633342354981926 233272930279034546 103515706293819574))) (.seq (.seq (.w4 55100541381053194 132789829737847626 26811301157604958 25404085282084138) (.w4 22729897046246086 120829033070531950 203582985470547614 198093957244584954)) (.seq (.w4 119281345723962746 329965181405036986 119701264701006854 294881029166534298) (.seq (.w4 55381917562766966 18931367707086222 222580231332364802 2463445277152962) (.w4 35822000810688526 15551606461244270 324480349141410762 131522835860751190)))))) (.seq (.seq (.seq (.seq (.w4 56233625652798706 55101842798617734 105062311081740262 132752812432229926) (.w4 129417082220905710 78887371884659442 228209730822409518 120829028597957078)) (.seq (.w4 194720054011301806 119701264853177854 322359691864768618 132508024228222550) (.w4 332777804887688462 71320893381354658 129412173057035925 31740197036950258))) (.seq (.seq (.w4 193308835354051282 30047928468837774 325740621454548595 59743882049952010) (.w4 66505432031366846 50460314664117102 7398791123404994 18514012940340830)) (.seq (.w4 30053318615176786 774852902983274 127580708611490538 25966081636243798) (.w4 26389668611956338 141231162745228970 3730018216649582 201194077536456346)))) (.seq (.seq (.seq (.w4 206358519077872802 245801513124826022 293652443839270590 18094909843639902) (.w4 228209730822409878 25966081636237782 141233756973899378 193449620128859130)) (.seq (.w4 207236065531334314 324476419359179194 26389668611951970 274272250293194394) (.w4 4017548929728997 4574473046660934 25966850433548290 193166212144366290))) (.seq (.seq (.w4 15555132451526006 2885924005282646 201194077407880046 122090349123544226) (.w4 132092288394141298 317299162586123594 3870687017503946 127579325616029826)) (.seq (.w4 193308835378692818 119280924945223018 319125980732526262 300730730590573982) (.seq (.w4 108158441384122065 101548594173250470 26673806463798450 18930002065163002) (.w4 201469758547758478 30048259182494990 194857243935834554 35823903645701542))))))) (.seq (.seq (.seq (.seq (.seq (.w4 132088178169291630 332777804866587978 324480349141410762 62143994573330178) (.w4 55100399660767026 194857243921025954 117304995282982707 4714768171204718)) (.seq (.w4 633389571834918 204984682234576902 47358303351570538 13306523798668474) (.w4 114353248829113430 120688892515781834 223881885666714478 201894758233607861))) (.seq (.seq (.w4 117451809918750050 35822000917517658 3735481414784378 37929558541014786) (.w4 322365159462338642 18939094538196566 132092288394136974 120402284074863946)) (.seq (.w4 44831145878684942 211348914242566 4151887100837890 127588040115815210) (.w4 35823572923390170 319122342927859818 329965181405042078 131522908769821702)))) (.seq (.seq (.seq (.w4 118434249443714290 229201063976209730 95071100605370046 97886507327883886) (.w4 55663366766267418 85922867523820658 275078625805273486 69033509773705218)) (.seq (.w4 54818933197966598 129412142783207318 30470682175808530 119416001646494574) (.w4 141234375381816666 193444770995050118 207236065601066390 2886276029550246))) (.seq (.seq (.w4 201194077407880046 122090349123544226 119701264982937242 304774120000618723) (.w4 250027348688050170 73396328990185506 200905386755819046 322363527190093450)) (.seq (.w4 194720054159418374 12461205692814714 90990512228863530 120549412318842462) (.seq (.w4 229054306208254682 225541765799284090 236088865521864382 65937624363502502) (.w4 129415102063380082 117304913486349318 4861926601588758 127588040115814522)))))) (.seq (.seq (.seq (.seq (.w4 141234375448401238 3730636692067974 26392305791470966 194720053980628022) (.w4 324480349141410762 332777804976816666 69207902675865258 257902978611085441)) (.seq (.w4 232854226908816426 55105682619303910 119557439405755998 7953779149838554) (.w4 193449624315563370 131519296796167850 26392305791476978 319125980732523574))) (.seq (.seq (.w4 329965181405042078 62847561738855430 72979910560914370 73401805072435854) (.w4 58056226190591526 55101353143633430 90993767903336014 208506263463464278)) (.seq (.w4 49752014292197810 4292641571405846 39056287266046062 141093019485541738) (.w4 193449624315563950 207236065600935310 194720053980628022 324480349141410762)))) (.seq (.seq (.seq (.w4 332777804976816666 87331225850941098 236126016932089510 232888135769200973) (.w4 213576210344384817 201896682459958474 780831541235030 3870407635828738)) (.seq (.w4 232854123735089490 192602948853504366 37935077454586914 18935134568251474) (.w4 132092288394136974 322359459921595722 87337513878885974 299953977963253414))) (.seq (.seq (.w4 324051732906052282 3870407631378598 129415046206259538 236091189246364678) (.w4 193453610035644850 26392305791467626 194720053980628022 332777804976816666)) (.seq (.w4 7957502916628138 324480349141410762 55383876236122679 250023809611405810) (.seq (.w4 118436538754340582 212696610710949210 46654909054264218 120404020229639862) (.w4 56797491685820942 233560942271858206 325459129230497118 233595186253729710))))))))
def a22 : List (Nat × Nat) := [(1472,1144027568539983987),(187,927852035096600635),(1484,676523718658421161871244460193573852233862),(55,84750716769261135179244825333074580207036016226235368542914576395),(56,62267096080483389134495786),(1654,5172571582704276676361293489479738),(1677,62267096080483390007148659),(1659,510232153495412438302245634716156369563096000893048470808070925104831938588055446500768631979140831072761774642655965688986702323716)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 194857244125501933 37934686789899642 12455845573895022 8345824880037418) (.w4 329508725965784162 10347871336733166 3733131915368778 18939094418269130)) (.seq (.w4 87472379958460770 286334098935028207 233557811232836314 192323642727408794) (.w4 324476419359182186 121251249832010606 329716055862609226 81417811904892601))) (.seq (.seq (.w4 44688170546306870 27939958647364270 303641386685107550 87478410097001562) (.w4 44826202369756862 17241448282521854 70375187349806 12455394424979594)) (.seq (.w4 191199082857177750 192464375919083746 194148458386888038 131522835860755862) (.w4 26392305791476978 319125980732523574 329965181405042078 30479464130520070)))) (.seq (.seq (.seq (.w4 120545264592297770 104922978184404498 55102779099252954 228772461707464374) (.w4 16399866871620730 211323141816810 4151887100837890 192608759735976738)) (.seq (.w4 203582723477542534 207236065600799738 2886276029550246 122090349002695534) (.w4 131378911495130794 322369372650537186 194333189401024086 258473358923867053))) (.seq (.seq (.w4 206393955589234194 301530496165807638 132504351808752818 120543048202258794) (.w4 289708358153735430 129414496450445650 192325270508865978 35822000917517662)) (.seq (.w4 3735481414784378 37929558541014786 18935134568251474 15273670479252878) (.seq (.w4 332777804870520470 324480349141410762 3841473691323946 7670337235386706) (.w4 16255688858730514 28367724281531654 194294478677148910 18929434971799986)))))) (.seq (.seq (.seq (.seq (.w4 192321503757008978 194720054011301806 131519296796167850 329965181405046002) (.w4 232959454582612998 256219939993750882 119979913684651562 49191456639228270)) (.seq (.w4 36522918184032854 633342327063018 16255688874328066 28367724281531654) (.w4 192886596976575726 35823899293193586 3307796997144682 324476419359182486))) (.seq (.seq (.w4 131203879836525422 33992147388401870 36944645116993850 70383786459302) (.w4 319128119638688214 201194077230011806 30895604880319650 132092288394137182)) (.seq (.w4 114352577626082634 328560628138184030 3307796997144858 324476419359182486) (.w4 132789125421933422 332777804976817390 131951464995425962 132469464976392942)))) (.seq (.seq (.seq (.w4 120402272158026930 14990008270294718 16397409910456778 70375187349994) (.w4 326019433336603614 105768270555972274 114351629605736082 131378997462766954)) (.seq (.w4 110588495150911166 132505735009870537 27799671994911814 132364756713275674) (.w4 231023527256722774 95071100617694146 55381909020543598 86210982355600942))) (.seq (.seq (.w4 226941813540718986 244252584778342026 141093019484884522 194434743628795822) (.w4 15273580165404058 201194077348888670 108303439673893894 131522908793540286)) (.seq (.w4 329962694441772274 303823377350987430 303641640120157197 33671932644622790) (.seq (.w4 106471957997748914 34557566737518242 16536657029693930 324476419359179214) (.w4 48027173756666370 17241835086086570 34129903930638358 132646729917465534))))))) (.seq (.seq (.seq (.seq (.seq (.w4 213997817240164066 243972441233228246 132507835021336694 12737230287078634) (.w4 235956464606839854 95071100617694146 55946534141626990 113787932276885030)) (.seq (.w4 85641388116740498 90993767893632542 117446295180086878 193027351641268666) (.w4 194857243954842986 194575511328719866 15270569502769258 201194077348888670))) (.seq (.seq (.w4 108303439673893894 131522908793540286 329962694441772274 303823377350987430) (.w4 117445822763571209 40462399426167147 12744196732420974 2181433225188730)) (.seq (.w4 259449634945433914 319123347918360494 324476419359184286 68194238947819835) (.w4 87647575932209850 13730900997508753 8236736047422650 191618134115293038)))) (.seq (.seq (.seq (.w4 274659235325873502 114492620513018658 8796589101226350 259449626355105938) (.w4 3308686162207162 192040312229659058 319123348046417258 119701264853177758)) (.seq (.w4 322369372650537066 207245853957625430 131417355660496550 58338465862327889) (.w4 55668623809775190 114495889111195082 634015662709102 5559841617549894))) (.seq (.seq (.w4 30897778011348722 231305096722685683 90574488768022046 126171375465991842) (.w4 114492006277647966 141233756894857654 194434743776908934 3733196434118042)) (.seq (.w4 201194077536456346 131947719974659234 229054271763972846 278734617153473802) (.seq (.w4 197250468437625358 258755542511454106 231727949196102566 36384306681946582) (.w4 9218307635222694 11470322412880122 325459129230492526 193444770995050118)))))) (.seq (.seq (.seq (.seq (.w4 3170177761083498 115203536453313482 319126307155414710 254348095552689566) (.w4 67486608572484362 78883630779144550 324896544177983158 203441985988797602)) (.seq (.w4 119701264854360942 131947719982386842 229054271763972846 58056028838077459) (.w4 234794092977526430 287598739200607974 56227291842021266 120830124114906666))) (.seq (.seq (.w4 324480349141405614 131947719852627590 229089456136061678 62173450566049417) (.w4 303642495964611829 49751808129442610 281976704062783494 3730636690101598)) (.seq (.w4 37657180369527754 282012811880506222 55101344531552785 87329327552864238) (.seq (.w4 94929332356553235 51299855041268102 313352754713658394 78324456103675394) (.w4 59470589044656322 126173776144434802 127580249252235138 141233756914523982))))) (.seq (.seq (.seq (.w4 322365159462339578 193453580098803286 119701264854226326 131947719982386842) (.w4 118434322443862766 72941218274152086 54819491634816070 87335104286758478)) (.seq (.w4 203301244206253630 194153268803212710 245554509614618006 62279257129684109) (.w4 72979382299335218 73397467156515494 54818950425544246 200905391079754130))) (.seq (.seq (.w4 132789125322053958 78887406177157366 332783860946115070 193449723092214638) (.w4 119701264854095246 103515199492001142 59469081519393954 194857244036367902)) (.seq (.w4 131945121339608730 234155683673604846 62279257129684109 73260857276045874) (.seq (.w4 73397467156515494 54818950425544246 200905391079754130 132789125322053958) (.w4 192321821791551734 194720054287869090 3767 0))))))))
def a23 : List (Nat × Nat) := [(1648,5760590602511104393342870784000012),(867,927852035096838259),(113,18636063887074186862764895435565916165955811254283),(90,703179261606312996968197210123),(622,631425892895574725003530444945),(933,927852035700973683),(813,23295503669654950372187472503494374495917505069152),(1980,2332638053249513351461283746226190),(2043,1346941029838515672935514079370),(1627,927852035096600672),(441,1094416071829792770903961321629),(317,110016824881924623630630956),(2003,4178681492648468817515998288797725),(1668,190835761279437688453284639355833650301015374995529866),(609,90060369328100716001634742470486237330),(934,927852035096952947),(1744,66466572402918459257569643654076932241),(1663,927852035096805491),(941,63416210602490191117338127579221921293722099757531667500665156852438399565544537886916637)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 194153268803210933 121248999210816918 113789418368470310 55100541543452202) (.w4 131525129439222118 120829458116972198 122093780718257734 317011211894557859)) (.seq (.w4 101551364363977742 56509574330256734 104927290258168318 131526164388710042) (.w4 122093780713538606 132088457185398438 35823637357596010 201194077407880046))) (.seq (.seq (.w4 132120970365445282 251993898240645025 85923442901328050 193871810915272230) (.w4 117589811742055090 93910150455429658 84660043924310962 194716231637737506)) (.seq (.w4 108864087416706470 251011900224407550 101123474110619782 69033750328052582) (.w4 97884596092210450 317443096868627150 202317890074125134 108862644214240906)))) (.seq (.seq (.seq (.w4 141093019399031610 324480349141405614 117590202459170034 57639660583356954) (.w4 97886511790360394 775119221724963 133777865389048334 136167817226161694)) (.seq (.w4 50174359899111951 43989692967229762 48458109212492022 24278653452615690) (.w4 133916021803517130 193027351567212946 127156696555889043 251012090369216082))) (.seq (.seq (.w4 98590280895629126 120549125690039874 254244783349107858 208364344815453882) (.w4 107455531306911974 97323450039864262 55945773787973462 87471005501687318)) (.seq (.w4 62279325858204082 328694089879455282 253827810779407478 90990108658570870) (.seq (.w4 120829033069743374 201188549906730922 203727670146704546 203582985462814114) (.w4 132085785872507758 20867110529863030 137008599918641294 9080332099715082)))))) (.seq (.seq (.seq (.seq (.w4 28507847790759758 127160312904089802 192884883291967394 329965181405042038) (.w4 3592446247773190 34271101000253699 4997123613590098 127301058997191334)) (.seq (.w4 192880992058543930 319132410603181430 34798073178035614 30900659964675042) (.w4 129271272165017070 90574054091230774 131097187558428498 8656083657887266))) (.seq (.seq (.w4 319132410596106226 90986895854474654 55382824051220286 141234375457703458) (.w4 132092035175880278 119277785481904807 137993324487811711 136448940006510222)) (.seq (.w4 324480349141410762 47182396519556338 236659499111482690 45529520233448086) (.seq (.w4 127441710685684254 193021617758735926 5041520966178166 28112577465617977) (.w4 28081073880371001 9078296000537214 271844094782015386 319132187070106970))))) (.seq (.seq (.seq (.w4 85930259209196958 58202903799205138 55382020896393754 141098495577359906) (.w4 324480349141405614 284120021771816618 310820639345150181 129234289370142070)) (.seq (.w4 136449283607437134 119703176243384190 140253512234860803 332783860775063326) (.w4 286615873271341934 23859151196721014 329965181405036634 194720054287868934))) (.seq (.seq (.w4 23890465677053258 128567631976275953 319124344355750566 253823674575295902) (.w4 85930259059645490 117728612015868146 90988562433383346 55241154304615666)) (.seq (.w4 141234375548933750 132092035175880278 286655748988933778 303501521114956973) (.seq (.w4 128989840412050518 23858927848066598 194720054011307250 324480349141410762) (.w4 201894288988278090 634759698913746 49470758359597070 37793910645654614))))))) (.seq (.seq (.seq (.seq (.seq (.w4 22273239811556578 219630370405287346 137715508688126110 50209728957582978) (.w4 311945684516930169 133772617121333406 140248787770871630 42856013728679314)) (.seq (.w4 40462197596692906 45529726436312290 139263612467089218 119558027640246130) (.w4 67633848797170990 322359945127204810 118434249502040942 73679762619964462))) (.seq (.seq (.w4 260583072629066998 59612481853392502 87054806128989842 55382824012292734) (.w4 328415234970289698 201188549883273022 214312041522078882 127297060396669025)) (.seq (.w4 54123127080289306 131097247556895262 139545383805980578 35826437776676810) (.seq (.w4 119707071650145134 85930259209194790 58202903799205138 55382020896393754) (.w4 141098495577359906 324480349141405614 284084837399727786 217230789383987155))))) (.seq (.seq (.seq (.w4 56226716189263898 118434283789820742 217266587958977654 209066666428531657) (.w4 128286118347481802 332783860886212134 10632630749464066 135601856401571842)) (.seq (.w4 322360452143585222 332783693570578006 71048622220142 14144824302305910) (.w4 129834303825707874 310680125158528966 332783723508077934 324476419359179770))) (.seq (.seq (.w4 37791612661861670 51335650589746338 84801786429769957 120829033120077286) (.w4 55241154329120062 121106311736396018 133038131432589750 22274296342446622)) (.seq (.w4 23157886007574530 137715710455906706 84795902376349314 332783723508077934) (.seq (.w4 117904950725381398 140248843746217605 118440752010956574 10062754050247959) (.w4 313352234748806186 139263724142789758 117871793418079814 240312837110702718)))))) (.seq (.seq (.seq (.seq (.w4 87471439444117414 249460791114538962 194857256897940726 194720054011303334) (.w4 3592420279526346 281408295432428590 64389219909837942 80574327458433418)) (.seq (.w4 58202903618848310 300269605473027622 141232846383943594 332783693570578006) (.w4 37647366432005359 139122763317841530 332783723604807446 322365159462339578))) (.seq (.seq (.w4 119707136200611414 23855280460234854 73116748206736039 221453024639290662) (.w4 127684699527512634 4542682880737526 2894608273704258 121812185383900982)) (.seq (.w4 201194077234595310 70893923443718 14144205887448214 136448772512744718) (.seq (.w4 201194077529640510 37788125455000582 84097475188597922 20059007072274358) (.w4 4999756651105554 194720054167541406 54819418582615734 332781593256592914))))) (.seq (.seq (.seq (.w4 235525889769277390 202311816746829506 329965181236355414 202882991642709674) (.w4 4294015994462351 140809014883328470 5000336332492370 23857978773540166)) (.seq (.w4 73116799639426574 35827846317679230 121248960544580554 281408295432428590) (.w4 73677743799870582 202311825337026954 281266647406809002 324480349141405614))) (.seq (.seq (.w4 194720054257585834 211378151202030 28499558291800302 2894625432994914) (.w4 123501082500468358 329965181405040414 287702992058655750 28080846339768658)) (.seq (.w4 28122469056446710 8937885193928997 492905484714134 4292632981340166) (.seq (.w4 7116750098071670 137149625150275922 136448772506324570 271559003189871390) (.w4 322365082034577210 261989618 0 0))))))))
def a24 : List (Nat × Nat) := [(938,113263187878003),(712,2843674446191573885938333396367364787019178122),(1442,42373970163508593081935485068234825875),(1480,4616601380501893378990859768445820370129404042),(646,77076621964317319272587379),(2044,41874211397732090151528906075735851036),(2207,1094416072973490906223269486762),(486,40378822340101339034642668573514908901325547913331),(64,5111721879524916810123407222792236),(1851,631421963185684702658420678771),(1772,72543150140746515002318912),(519,735081031115364244690409207962806535717004),(1998,27617269671790657436353651629427079587180172513323492059139914110959390790582469871091251070082531332)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 319128205704372025 253968543714055582 60456773816880490 300269605472503318) (.w4 329965181236350890 260583072642442246 276482679654550042 246642450553438510)) (.seq (.w4 310963769224003702 2885481686171870 131101181636183310 141235938764459454) (.w4 201194077259900146 37791599776965638 131138097159546018 135601285163980701))) (.seq (.seq (.w4 34558687738659778 774071262708958 192461528249991298 201194077529642338) (.w4 37791668803019782 194720054018909346 130640195281290734 20340159818569838)) (.seq (.w4 2894874769034578 322365159462339578 202311825337027342 201188549735031126) (.w4 53413907959850146 234261056323361935 272829703724404050 48634365250176382)))) (.seq (.seq (.seq (.w4 22308019379569742 70375187218446 46796647293977918 122794040600502846) (.w4 53417725997682058 193168089142461666 319123348224812066 120830884321760670)) (.seq (.w4 202311825337027342 201188549735031126 249461229238822050 119136403667455631) (.w4 11899247727283930 97462662966843703 121387718072146786 4573983436118326))) (.seq (.seq (.w4 2885696195461230 140811849399993398 322363217966730678 194720054167541406) (.w4 99571882644147530 249458866755667938 80574301669760238 90572375676101750)) (.seq (.w4 85927982670750338 120830884072982054 55804121447867634 141234375548933750) (.seq (.w4 132092035175880278 63546568796576867 110270293955256254 121114244583197362) (.w4 68471552115678306 317717545278834406 60876915901926666 111255099873495282)))))) (.seq (.seq (.seq (.seq (.w4 55944833160907146 55804091369195030 281414630324110866 300269605657975858) (.w4 201188549735026026 119703425343759522 124168272337505962 47359218236891602)) (.seq (.w4 13306708741390466 130115761537220690 130397245182119554 324480349141410762) (.w4 119703176230675698 282112372527169638 330241751355559754 492905484714966))) (.seq (.seq (.w4 201184366309736450 3835422211384482 42678762564419666 319269355360421058) (.w4 123639032461591638 3874058467872178 329965181405036846 119703176230675462)) (.seq (.w4 4856510687641903 40463219759191846 139122763318101038 329965181405036846) (.seq (.w4 119703176230675462 139119374573535535 12174155921523031 90568544463814998) (.w4 119703176236567878 128812751105756842 12068606857511238 123078672364542177))))) (.seq (.seq (.seq (.w4 201194077237739630 319132410598073506 127402979738588574 130397245182124694) (.w4 774204394766678 244109450688928010 114774185861390978 317155136400067962)) (.seq (.w4 118714465923572542 55249422155320166 281414630538159158 69319387266882610) (.w4 90986895823408486 141234375381814590 332783693570578006 132085785872507758))) (.seq (.seq (.w4 774203399703846 332214593126736534 319123348046421150 324476419359184286) (.w4 225532892413207191 129267857676239570 193308835388788290 311567517081084874)) (.seq (.w4 129306486609088089 129268196977222881 323203665639146283 128004888157821194) (.seq (.w4 322362955973594918 332783693570578006 323203756114748387 201194077358064426) (.w4 194720054280135842 15552409462407979 3835873053054322 25406868555366778))))))) (.seq (.seq (.seq (.seq (.seq (.w4 192745859379954410 324480349141410762 41315224519418734 30048194690357746) (.w4 140949958275301458 123782858118467482 36663608259844362 192464376098914326)) (.seq (.w4 325461332548982118 324480349141410762 192497352749032302 3871335388348545) (.w4 140949335482106582 26814269080145818 133956806776660938 915968354222269))) (.seq (.seq (.w4 4577831803617294 24277335079065378 13306893455787746 271979171362967398) (.w4 322365099214704038 194720054159418610 95210596698621782 253964115651135022)) (.seq (.w4 324480349141405614 55804121475914418 4821954537524586 13306575338274838) (.seq (.w4 192462254221627174 201194077278244574 319132410598073506 3451806211872158) (.w4 329965181405036650 212830373375714310 53553820691532990 118714465923564282))))) (.seq (.seq (.seq (.w4 326160815133756862 122940370330263462 141093040894578098 324480349141405614) (.w4 119278635719140594 34519634634935654 3871313873667394 133212265430975154)) (.seq (.w4 322365099214708274 319132157200111190 192775280012891550 210057584087991261) (.w4 133917593664556838 319132410603181414 323174340670592414 332779664700016174))) (.seq (.seq (.w4 192493805106045806 133915532005278505 114777303822832990 294640428082990458) (.w4 105063599740357478 55812393540978230 319132324509058594 119278635719136670)) (.seq (.w4 327042503107743078 3870824283046021 15552409451173570 302659772018003438) (.seq (.w4 141234375573837430 324480349141410762 132088075205944562 327042503107743038) (.w4 118712649216894005 141234375384179790 332783693570578006 117735530386919082)))))) (.seq (.seq (.seq (.seq (.w4 117310857802750158 42995365168224662 70392368529898 319123347918749834) (.w4 135882519722399134 55382218455196914 119701050113066530 329965181236350890)) (.seq (.w4 22554495818212358 23574064043589642 282534702123516306 3874204492039906) (.w4 193308830843741158 135882519722393698 332781451402878002 194720054092562514))) (.seq (.seq (.w4 55241154310644682 141092985062364790 324480349141405614 62002273552928426) (.w4 323351391150214674 55382218246136778 141093148343076386 323389466102927278)) (.seq (.w4 2188313777733689 4151904082919446 42998951499736038 212869155653619578) (.seq (.w4 55381393645439914 108723968325126326 2888105712487270 253827810782815286) (.w4 130397498486101622 135885861215079850 141234375381820494 194720054011307250))))) (.seq (.seq (.seq (.w4 324480349141410762 119278721618480458 253794856310213990 17918525357105974) (.w4 30055208525955094 124626836363610842 322365086329676186 332783693570578006)) (.seq (.w4 120270116164668790 253823146478182811 121527399149767483 120268479623138774) (.w4 141240001807852622 332783693570578006 119279052389294958 97750889650889807))) (.seq (.seq (.w4 203439709574465406 26677619391696230 105491992663327479 59885482826992414) (.w4 26673540248831642 124626836363608170 327013512263699938 332778101347257706)) (.seq (.w4 319123348104222366 329965181405042078 119279052319433734 30189134123931283) (.seq (.w4 118440752016069990 326302952951319870 326161523818302826 105067031302180218) (.w4 141095506143151654 95652710 0 0))))))))
def a25 : List (Nat × Nat) := [(27,5517171962803694496999476209762315),(847,9408767329628579012723),(918,76169189527141826110660636),(180,777482563964874796811558445067),(24,113259362279439),(2297,1667545982122301782198287549595301717080340152360978685969),(2253,5172611207365036808807936404045958),(718,5172611204039605235051378548752518),(1445,5172613684756272654092821058543761),(189,30906883569768847563066168860339191814),(1444,77077913258928173659086878),(729,190835670258952968623932259280718076161946548460314628)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 203304598481607725 324480349141405614 282217532645117610 139122763316789330) (.seq (.w4 101129843377377046 120829338117019254 35827846368137130 201194077407880046) (.w4 132085785993356450 14144784562752830 229763817666711362 6122224820093574))) (.seq (.w4 17662574116012046 192183549388718570 37647392131716462 117596103909511026) (.seq (.w4 194720054092562514 117631258127442890 70512926725957 37647821464469522) (.w4 2895050899918706 322365159462342058 14390553441670742 192605650467094530)))) (.seq (.seq (.w4 322365159462338642 139371696381305862 326585046244203822 228214601368670078) (.seq (.w4 774122791699786 4292641571274758 16965265001742454 117587127279091846) (.w4 249460954061406754 253824366141965306 120827164859505714 139261134152994734))) (.seq (.w4 332777938021586578 138143747055231946 297171452272512318 194720054089425954) (.seq (.w4 319689462417826978 123120050327457650 62031939987645501 309309510958654037) (.w4 16959823086953381 208080906985080010 14575768365244226 492587696063202))))) (.seq (.seq (.seq (.w4 2603718698663958 7530282620751662 130395175014046878 193308835278036430) (.seq (.w4 120830884122788858 55241154352711462 45528691430987382 322369372654600634) (.w4 139120156254080854 249466937251275006 119701483830971198 203304465478391198))) (.seq (.w4 324480349141405614 27096138110045866 205691762748628126 18797454923597374) (.seq (.w4 35823903646354734 58196770534925166 54819418576848422 55804121447859730) (.w4 141234375548933750 138140049030713002 119701380640607550 329965181405046002)))) (.seq (.seq (.w4 55845211443241990 27236962546556801 225500814479134018 61994887372808530) (.seq (.w4 315463846921569002 138137991791711602 46937474978718471 139542845561308542) (.w4 297171452417348970 47610342892315682 121386992303931414 192884423914488634))) (.seq (.seq (.w4 315466724555558194 294919330374160078 3172449854493994 116743449659903214) (.w4 45529052111903666 139123257238028394 322369149466513174 119703176230675698)) (.seq (.w4 253964115710512422 64389220077604202 202311825337026166 141234375458627926) (.w4 132092035175880278 130254437525528831 210760644459957670 138416288350508903)))))) (.seq (.seq (.seq (.seq (.w4 47648773253827926 774844347253906 17803839885475858 19071319290348014) (.seq (.w4 190488287304815958 322365039084765266 191940652098983510 43139899244880785) (.w4 136305492286572418 114212434175528646 54123530801973426 122516134818422974))) (.seq (.w4 119278721805391182 54959670918978606 55381977696765598 315753624137041442) (.seq (.w4 300267741537177258 3170147685963410 329965181405036626 194720054156534790) (.w4 634622414325367 130816292252353662 61995626090274798 128989676939453506)))) (.seq (.seq (.w4 58199106944831378 191479204977906990 193165756856074322 319132410596103542) (.seq (.w4 253968543821796766 55382166666544670 315753624137041442 201188549735026346) (.w4 203304465544193186 40471233199312234 62003640508026130 194720054011299390))) (.seq (.seq (.w4 54959670794984498 202311825337026342 132086442952565078 322369372654862442) (.w4 40507114628650582 34554933916926677 4577548227255054 282249151206067846)) (.seq (.w4 40465796753588602 121389569301876638 128995874631912114 3730018060141614) (.w4 332777946726076306 319123348096488866 108723350039500190 55241154309069874))))) (.seq (.seq (.seq (.w4 315748251221300854 253823150590332842 201188549792964950 116464302743037090) (.seq (.w4 118853700153151263 500099577086934 4576676438147078 325599192349212794) (.w4 120824785180363902 118440498685486026 220751033754291570 17244046839185410))) (.seq (.w4 128846087865312322 194861208190914398 202313779607049638 141098968071867410) (.seq (.w4 300271177473920362 116464302572377746 3735485825877042 19079831906624458) (.w4 329963196872335614 268458651092556847 325459666176118350 119280963765601274)))) (.seq (.seq (.w4 55241154309069874 141093363197089398 120829338112954286 201194077230009582) (.seq (.w4 45537646324163590 330001972101975838 118432527114373145 6511358385522734) (.w4 225253942875587654 243688277763100034 56232286785703354 120126496685885486))) (.seq (.seq (.w4 256784680946044166 1900168738046662 774844317369382 17803839885475858) (.w4 15561338925810158 193308835277505366 35823882291717154 66079173568040254)) (.seq (.w4 116461948850079426 3735485825877042 253821449688523722 136172589114525186) (.w4 111256349955919022 246364600517330470 89754290 0)))))))
def a26 : List (Nat × Nat) := [(1444,9408924958365255573619),(1489,273610951441033844258762844894141133996038),(440,124528694459191538849390737),(2197,1257824158270125330016310304941),(2111,9408767329627639013440),(827,77078355980785942688325645),(967,77078355980785942688325744),(1803,5172640908858150440982642379948049),(2344,5172640908858150440982645668438044),(523,6110737700333661731762967579956203953421647900),(684,216712735571126269430096646141816210781797268423823507195869158988343171381099945079384793943574027747332)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 41 then (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x2808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f710a12140402c7750dbe1af435546a50d3b16222b185468a8814d428d450789e112b0235c3ee07220dde19f0318053c0a76148c285047e08f011341b3035f06600b14151829e03de07ac00d8016 else 0x2888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca031405) else (if page < 3 then 0x2908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca231445 else (if page < 4 then 0x298e5318a6294c429865308a6094c0297e52f8a5e94bb297452e4a5c14b7296c52cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca431485 else 0x2a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8))) else (if page < 7 then (if page < 6 then 0x2a925520aa395462a8a5510aa195422a825500a9f153d2a7854eca9d15392a7054dca9b15352a6854c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a849508 else 0x2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a) else (if page < 8 then 0x2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a else (if page < 9 then 0x2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca else 0x2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a else 0x2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a) else (if page < 13 then 0x2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca else (if page < 14 then 0x2e945d24ba417472e8c5d14ba217432e845d04ba0173e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a else 0x2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b))) else (if page < 17 then (if page < 16 then 0x2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b else 0x30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc) else (if page < 18 then 0x30966128c249848308e6118c22984430866108c209840307e60f8c1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c else (if page < 19 then 0x31166228c449888310e6218c42988431066208c40988030fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c else 0x31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x32166428c849908320e6418c82990432066408c80990031fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc else 0x3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910321e6438c86990c) else (if page < 23 then 0x3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d else (if page < 24 then 0x3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d else 0x3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd))) else (if page < 27 then (if page < 26 then 0x3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d else 0x35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d) else (if page < 28 then 0x359a6b30d659aca35926b20d639ac6358a6b10d611ac135806afcd5f1abd35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a9535286a4cd491a9135206a3cd471a8d else (if page < 29 then 0x361c6c34d861b0b36146c24d841b07360c6c14d821b0336046c04d801aff35fc6bf4d7e1afb35f46be4d7c1af735ec6bd4d7a1af335e46bc4d781aef35dc6bb4d761aeb35d46ba4d741ae735cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb35b46b64d6c1ad735aa6b50d699ad235a26b40d679ace else 0x369e6d34da61b4b36946d24da41b47368c6d14da21b4336846d04da01b3f367c6cf4d9e1b3b36746ce4d9c1b37366c6cd4d9a1b3336646cc4d981b2f365c6cb4d961b2b36546ca4d941b27364c6c94d921b2336446c84d901b1f363c6c74d8e1b1b36346c64d8c1b17362c6c54d8a1b1336246c44d881b0f)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x371e6e38dc69b8c37166e28dc49b88370e6e18dc29b8437066e08dc09b8036fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b6036be6d78dae9b5c36b66d68dac9b5836ae6d58daa9b5436a66d48da89b50 else 0x379e6f38de69bcc37966f28de49bc8378e6f18de29bc437866f08de09bc0377e6ef8dde9bbc37766ee8ddc9bb8376e6ed8dda9bb437666ec8dd89bb0375e6eb8dd69bac37566ea8dd49ba8374e6e98dd29ba437466e88dd09ba0373e6e78dce9b9c37366e68dcc9b98372e6e58dca9b9437266e48dc89b90) else (if page < 33 then 0x38227040e079c0e381a7030e059c0a38127020e039c06380a7010e019c0238027000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf637ea6fd0df91bf037de6fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df09be037be6f78dee9bdc37b66f68dec9bd837ae6f58dea9bd437a66f48de89bd0 else (if page < 34 then 0x38a47144e281c4f389c7134e261c4b38947124e241c47388c7114e221c4338847104e201c3f387c70f4e1e1c3b387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f383c7070e0d9c1a38327060e0b9c16382a7050e099c12 else 0x39247244e481c8f391c7234e461c8b39147224e441c87390c7214e421c8339047204e401c7f38fc71f4e3e1c7b38f471e4e3c1c7738ec71d4e3a1c7338e471c4e381c6f38dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c5738ac7154e2a1c53))) else (if page < 38 then (if page < 36 then 0x39a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc439867308e609cc0397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4396672c8e589cb0395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98392e7258e4a9c94 else (if page < 37 then 0x3a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd839ae7358e6a9cd4 else 0x3aa67548ea89d503a9e7538ea69d4c3a967528ea49d483a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d14)) else (if page < 39 then 0x3b267648ec89d903b1e7638ec69d8c3b167628ec49d883b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d54 else (if page < 40 then 0x3baa7750ee91dd13ba0773cee71dcd3b98772cee49dc83b8e7718ee29dc43b867708ee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89db03b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d94 else 0x3c2a7850f099e123c227840f079e0e3c1a7830f059e0a3c127820f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd6)))))) else (if page < 61 then (if page < 51 then (if page < 46 then (if page < 43 then (if page < 42 then 0x3cba7970f2d9e5a3cb27960f2b9e563caa7950f299e523ca27940f279e4e3c9a7930f259e4a3c8c7914f211e413c8078fcf1f1e3b3c7478e4f1c1e373c6c78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f119e223c427880f0f9e1e3c3a7870f0d9e1a3c327860f0b9e16 else 0x3d3a7a70f4d9e9a3d327a60f4b9e963d2a7a50f499e923d227a40f479e8e3d1a7a30f459e8a3d127a20f439e863d0a7a10f419e823d027a00f3f9e7e3cfa79f0f3d9e7a3cf279e0f3b9e763cea79d0f399e723ce279c0f379e6e3cda79b0f359e6a3cd279a0f339e663cca7990f319e623cc27980f2f9e5e) else (if page < 44 then 0x3dba7b70f6d9eda3db27b60f6b9ed63daa7b50f699ed23da27b40f679ece3d9a7b30f659eca3d927b20f639ec63d8a7b10f619ec23d827b00f5f9ebe3d7a7af0f5d9eba3d727ae0f5b9eb63d6a7ad0f599eb23d627ac0f579eae3d5a7ab0f559eaa3d527aa0f539ea63d4a7a90f519ea23d427a80f4f9e9e else (if page < 45 then 0x3e3c7c74f8e1f1a3e327c60f8b9f163e2a7c50f899f123e227c40f879f0e3e1a7c30f859f0a3e127c20f839f063e0a7c10f819f023e027c00f7f9efe3dfa7bf0f7d9efa3df27be0f7b9ef63dea7bd0f799ef23de27bc0f779eee3dda7bb0f759eea3dd27ba0f739ee63dca7b90f719ee23dc27b80f6f9ede else 0x3ebc7d74fae1f5b3eb47d64fac1f573eac7d54faa1f533ea47d44fa81f4f3e9c7d34fa61f4b3e947d24fa41f473e8c7d14fa21f433e847d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f273e4c7c94f921f233e447c84f901f1f))) else (if page < 48 then (if page < 47 then 0x3f3c7e74fce1f9b3f347e64fcc1f973f2c7e54fca1f933f247e44fc81f8f3f1c7e34fc61f8b3f147e24fc41f873f0c7e14fc21f833f047e04fc01f7f3efc7df4fbe1f7b3ef47de4fbc1f773eec7dd4fba1f733ee47dc4fb81f6f3edc7db4fb61f6b3ed47da4fb41f673ecc7d94fb21f633ec47d84fb01f5f else 0x3fbc7f74fee1fdb3fb47f64fec1fd73fac7f54fea1fd33fa47f44fe81fcf3f9c7f34fe61fcb3f947f24fe41fc73f8c7f14fe21fc33f847f04fe01fbf3f7c7ef4fde1fbb3f747ee4fdc1fb73f6c7ed4fda1fb33f647ec4fd81faf3f5c7eb4fd61fab3f547ea4fd41fa73f4c7e94fd21fa33f447e84fd01f9f) else (if page < 49 then 0x403e807900ea01c4036806900ca018402c805500a201340248045008200f401c8035006200b401480250042007400c80150022003400480050001fff3ffc7ff4ffe1ffb3ff47fe4ffc1ff73fec7fd4ffa1ff33fe47fc4ff81fef3fdc7fb4ff61feb3fd47fa4ff41fe73fcc7f94ff21fe33fc47f84ff01fdf else (if page < 50 then 0x40c0817d02f205d40b8816d02d205940b0815d02b205540a8814d029205140a0813d027204d4098812d02520494090811d02320454088810d020a040407e80f901ea03c407680e901ca038406e80d901aa034406680c9018a030405e80b9016a02c405680a9014a028404e8099012a02440468089010a020 else 0x4140827d04f209d4138826d04d20994130825d04b20954128824d04920914120823d047208d4118822d04520894110821d04320854108820d0412081410081fd03f207d40f881ed03d207940f081dd03b207540e881cd039207140e081bd037206d40d881ad035206940d0819d033206540c8818d0312061)))) else (if page < 56 then (if page < 53 then (if page < 52 then 0x41c2838106fa0de41ba837106da0da41b2836106ba0d641aa8351069a0d241a28341067a0ce419a8331065a0ca41928321063a0c54188830d06120c1418082fd05f20bd417882ed05d20b9417082dd05b20b5416882cd05920b1416082bd05720ad415882ad05520a94150829d05320a54148828d05120a1 else 0x4242848108fa11e423a847108da11a4232846108ba116422a8451089a11242228441087a10e421a8431085a10a42128421083a106420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee41da83b1075a0ea41d283a1073a0e641ca8391071a0e2) else (if page < 54 then 0x42c285810afa15e42ba85710ada15a42b285610aba15642aa85510a9a15242a285410a7a14e429a85310a5a14a429285210a3a146428a85110a1a1424282850109fa13e427a84f109da13a427284e109ba136426a84d1099a132426284c1097a12e425a84b1095a12a425284a1093a126424a8491091a122 else (if page < 55 then 0x434286810cfa19e433a86710cda19a433286610cba196432a86510c9a192432286410c7a18e431a86310c5a18a431286210c3a186430a86110c1a182430286010bfa17e42fa85f10bda17a42f285e10bba17642ea85d10b9a17242e285c10b7a16e42da85b10b5a16a42d285a10b3a16642ca85910b1a162 else 0x43c487850f021df43bc87750ee21db43b487650ec21d743ac87550ea21d343a487450e821cf439c87350e621cb439487250e421c7438c87110e1a1c2438287010dfa1be437a86f10dda1ba437286e10dba1b6436a86d10d9a1b2436286c10d7a1ae435a86b10d5a1aa435286a10d3a1a6434a86910d1a1a2))) else (if page < 58 then (if page < 57 then 0x44448885110221f443c887510e221b4434886510c2217442c885510a221344248845108220f441c8835106220b441488251042207440c881510222034404880510021ff43fc87f50fe21fb43f487e50fc21f743ec87d50fa21f343e487c50f821ef43dc87b50f621eb43d487a50f421e743cc87950f221e3 else 0x44c48985130225f44bc897512e225b44b4896512c225744ac895512a225344a48945128224f449c8935126224b449489251242247448c8915122224344848905120223f447c88f511e223b447488e511c2237446c88d511a2233446488c5118222f445c88b5116222b445488a51142227444c88951122223) else (if page < 59 then 0x454c8a9515222a345448a85150229f453c8a7514e229b45348a6514c2297452c8a55149a29245228a3d147228d45188a2d145228945108a1d143228545088a0d1412281450089fd13f227d44f889ed13d227944f089dd13b227544e889cd139227144e089bd137226d44d489a5134226744cc89951322263 else (if page < 60 then 0x45d88bad17522e945d08b9d17322e545c88b8d17122e145c08b7d16f22dd45b88b6d16d22d945b08b5d16b22d545a88b4d16922d0459c8b3516622cb458e8b19162a2c445868b09160a2c0457e8af915ea2bc45768ae915ca2b7456c8ad515a22b345648ac515822af455c8ab515622ab45548aa515422a7 else 0x46628cc1197a32e465a8cb1195a32a46528ca1193a326464a8c91191a32246428c8118fa31e463a8c7118da31a46328c6118ba316462a8c51189a31246228c41187a30e461a8c311842307460c8c15182230346048c0518022ff45fc8bf517e22fb45f48be517c22f745ec8bd517a22f345e48bc517822ef))))) else (if page < 71 then (if page < 66 then (if page < 63 then (if page < 62 then 0x46f08ddd1bb237546e88dcd1b9237146e08dbd1b7236d46d88dad1b5236946d08d9d1b3236546c68d7d1af235c46b68d691aca35846ae8d591aaa35446a68d491a8a350469e8d351a6234a46928d211a3a346468a8d111a1a34246828d0119fa33e467a8cf119da33a46728ce119ba336466a8cd1199a332 else 0x47768ee91dca3b8476c8ed51da23b347648ec51d823ae475a8eb11d5a3aa47528ea11d3a3a6474a8e911d1a3a247428e811cfa39e473a8e711cda39a47328e611cba396472a8e511c9239147208e3d1c7238d47188e2d1c5238947108e1d1c3238547088e0d1c1238147008dfd1bf237d46f88ded1bd2379) else (if page < 64 then 0x48008ffd1ff23fd47f88fed1fd23f947ec8fd11f9a3f247e28fc11f7a3ee47da8fb11f5a3ea47d28fa11f3a3e647ca8f911f1a3e247c28f811efa3de47ba8f6d1ed23d947b08f5d1eb23d547a88f491e8a3d0479e8f391e6a3cc47968f291e4a3c8478e8f191e2a3c447868f091e0a3c0477e8ef91dea3bc else (if page < 65 then 0x48869109220a440487e90f921ea43c487690e921ca438486e90d921aa434486690c9218a430485e90b9216a42c485690a92142427484c9091211a4224842908120fa41e483a907120da41a4832906120ba416482a9051209a41248229041207a40e481a9031205a40a48129021203a4064808900d2012401 else 0x490e9219242a48449069205240247f48fc91f523e247b48f491e523c247748ec91d523a247348e491c5237a46e48da91b1235a46a48d291a1233a46648c8918d231246148c0917d22f245d48b8916d22d245948b0915922aa45448a69149228a450489e9139226a44c48969129224a448488e9119222a444))) else (if page < 68 then (if page < 67 then 0x49a69349268a4d0499e9339266a4cc49969329264a4c8498e9319262a4c34984930526024bf497c92f525e24ba497292e125b24b5496892cd25924b1495e92b9255a4aa49509299252a4a34944928524fa49e493a927124da49a4932926124ba496492a9251249a49249229241247248d49169229244a488 else 0x4a2a9451289a5124a20943d287250d4a18942d28525094a10941d28325054a08940d28125014a0093fd27f24fd49f893ed27d24f949f093dd27b24f549e893cd27924f149e093bd27724ed49d893ad27524e849ce9399272a4e449c69389270a4e049be937926ea4dc49b6936926ca4d849ae935926aa4d4) else (if page < 69 then 0x4aaa95512a9a5524aa295412a7a54e4a9a95312a5a54a4a9295212a3a5464a8a95112a1a5424a82950129fa53e4a7a94f129da53a4a7294e129ba5364a6a94d1299a5324a6294c1297a52e4a5a94b1295a52a4a5294a1293a5264a4a9491291a5224a42948128fa51e4a3a947128da51a4a32946128ba516 else (if page < 70 then 0x4b2a96512c9a5924b2296412c7a58e4b1a96312c5a58a4b1296212c3a5864b0a96112c1a5824b0296012bfa57e4afa95f12bda57a4af295e12bba5764aea95d12b9a5724ae295c12b7a56e4ada95b12b5a56a4ad295a12b3a5664aca95912b1a5624ac295812afa55e4aba95712ada55a4ab295612aba556 else 0x4baa97512e9a5d24ba297412e7a5ce4b9a97312e5a5ca4b9297212e3a5c64b8a97112e1a5c24b8297012dfa5be4b7a96f12dda5ba4b7296e12dba5b64b6a96d12d9a5b24b6296c12d7a5ae4b5a96b12d5a5aa4b5296a12d3a5a64b4a96912d1a5a24b4296812cfa59e4b3a96712cda59a4b3296612cba596)))) else (if page < 76 then (if page < 73 then (if page < 72 then 0x4c2a9851309a6124c229841307a60e4c1a9831305a60a4c129821303a6064c0a9811301a6024c0298012ffa5fe4bfa97f12fda5fa4bf297e12fba5f64bea97d12f9a5f24be297c12f7a5ee4bda97b12f5a5ea4bd297a12f3a5e64bca97912f1a5e24bc297812efa5de4bba97712eda5da4bb297612eba5d6 else 0x4caa9951329a6524ca29941327a64e4c9a9931325a64a4c929921323a6464c8a9911321a6424c82990131fa63e4c7a98f131da63a4c7298e131ba6364c6a98d1319a6324c6298c1317a62e4c5a98b1315a62a4c5298a1313a6264c4a9891311a6224c42988130fa61e4c3a987130da61a4c32986130ba616) else (if page < 74 then 0x4d2a9a51349a6924d229a41347a68e4d1a9a31345a68a4d129a21343a6864d0a9a11341a6824d029a0133fa67e4cfa99f133da67a4cf299e133ba6764cea99d1339a6724ce299c1337a66e4cda99b1335a66a4cd299a1333a6664cca9991331a6624cc2998132fa65e4cba997132da65a4cb2996132ba656 else (if page < 75 then 0x4daa9b51369a6d24da29b41367a6ce4d9a9b31365a6ca4d929b21363a6c64d8a9b11361a6c24d829b0135fa6be4d7a9af135da6ba4d729ae135ba6b64d6a9ad1359a6b24d629ac1357a6ae4d5a9ab1355a6aa4d529aa1353a6a64d4a9a91351a6a24d429a8134fa69e4d3a9a7134da69a4d329a6134ba696 else 0x4e2a9c51389a7124e229c41387a70e4e1a9c31385a70a4e129c21383a7064e0a9c11381a7024e029c0137fa6fe4dfa9bf137da6fa4df29be137ba6f64dea9bd1379a6f24de29bc1377a6ee4dda9bb1375a6ea4dd29ba1373a6e64dca9b91371a6e24dc29b8136fa6de4dba9b7136da6da4db29b6136ba6d6))) else (if page < 79 then (if page < 77 then 0x4eaa9d513a9a7524ea29d413a7a74e4e9a9d313a5a74a4e929d213a3a7464e8a9d113a1a7424e829d0139fa73e4e7a9cf139da73a4e729ce139ba7364e6a9cd1399a7324e629cc1397a72e4e5a9cb1395a72a4e529ca1393a7264e4a9c91391a7224e429c8138fa71e4e3a9c7138da71a4e329c6138ba716 else (if page < 78 then 0x4f329e613cba7964f2a9e513c9a7924f229e413c7a78d4f189e2d3c527894f109e1d3c327854f089e0d3c127814f009dfd3bf277d4ef89ded3bd27794ef09ddd3bb27754ee89dc93b8a76f4edc9db53b6276b4ed49da53b427674eca9d913b1a7624ec29d813afa75e4eba9d713ada75a4eb29d613aba756 else 0x4fbc9f753ee27db4fb49f653ec27d74faa9f513e9a7d24fa29f413e7a7ce4f9a9f313e5a7ca4f929f213e3a7c64f8a9f113e1a7c14f809efd3df27bd4f789eed3dd27b94f709edd3db27b54f689ecd3d927b14f609ebd3d727ad4f589ead3d527a94f509e9d3d327a44f469e893d0279f4f3c9e753ce279b)) else (if page < 80 then 0x6020c23553f2e015512c1b9453300f5d14be49883306d564caa154e02a815db8a67148f2b8862e4c40d73b318855bcbc79530300c5406b98569f29535b02beb97f0304e5ccac1897b5a80150009ffd3fe27fb4ff49fe53fb27f44fe69fc93f8a7ec4fd69fa93f4a7e84fce9f953f227e34fc49f853f027df else (if page < 81 then 0x5594bbb581e29a65444c191812ab9655aea30d46d2ed95dbea2815102db853c2aeed748af5e62d8bbf98112fdd53fabffd6ee3148607cc41d8cdafcd6224c4fd7a1b0485de0be417bca94a5416a2098d2ae30613caa19893aeab5162ad6d7042b0e5514a9d56442a6e60cebd21790b01e6260acf17e5b0b0 else 0x562aa9d18c8af745860ae9185430fe5442b8e9706a9265c1cacdd89b2881523aaffd5dc288454e0c421832ae315c16acc5609af39)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10345 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-10345)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 28, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5212) : wantedMask i=outRhs i := by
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
  · by_cases he41_61 : i<3904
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
            · by_cases he59_60 : i<3840
              · have h := outPg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · have h := outPg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
    · by_cases he61_71 : i<4544
      · by_cases he61_66 : i<4224
        · by_cases he61_63 : i<4032
          · by_cases he61_62 : i<3968
            · have h := outPg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
            · have h := outPg62 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
          · by_cases he63_64 : i<4096
            · have h := outPg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
            · by_cases he64_65 : i<4160
              · have h := outPg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
              · have h := outPg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
        · by_cases he66_68 : i<4352
          · by_cases he66_67 : i<4288
            · have h := outPg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
            · have h := outPg67 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
          · by_cases he68_69 : i<4416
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
      · by_cases he71_76 : i<4864
        · by_cases he71_73 : i<4672
          · by_cases he71_72 : i<4608
            · have h := outPg71 ⟨i-4544,by omega⟩
              rw [show 4544+(i-4544)=i by omega] at h
              exact h
            · have h := outPg72 ⟨i-4608,by omega⟩
              rw [show 4608+(i-4608)=i by omega] at h
              exact h
          · by_cases he73_74 : i<4736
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
          · by_cases he79_80 : i<5120
            · have h := outPg79 ⟨i-5056,by omega⟩
              rw [show 5056+(i-5056)=i by omega] at h
              exact h
            · by_cases he80_81 : i<5184
              · have h := outPg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := outPg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1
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
