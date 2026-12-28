import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 35).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x4a8127048810d043010b0428109042010104000ff03a40e803980da03600d703580d403480d103400ce03340c803000ba029c0a502880a10268095024c0920244090022c08a0224063018405e017004b0128048011c045010c03e00f002c00ac0280094024006c01a00640180058014 else 0x71c1c6070c1c207001bf06f81bd06dc1b606b41a506901a0065819506501930648191063818d063018b0618185060817d05cc16e05b016b0590161057815d055c14f053814d053014b0514144050c142050414004fc13e04f413b04e813904e013704d813504d013304c012e04b412c) else (if page < 3 then 0xa9029f0a742980a5c29409c427009bc26e09b426c09a826909a026709982640988260097c25e097425b0968259093823a08e023008bc22e0898225087021b08642170854211083820507f81fd07ec1fa07cc1f207c41f007b41ec07ac1ea07a41e507901e307801df072c1ca07241c8 else (if page < 4 then 0xda43600d7c35e0d4434e0d003360cd03330cc83310c9c3250c903060c143040c0c3020c043000bf82fd0be82f90bdc2f00bac2e10b802df0b642d80b5c2d60b542d40b4c2d20b442d00b3c2ce0b342cc0b2c2ca0b242c80b1c2c60b142c00afc2ba0ad82b40acc2b10ac02ad0aac2a7 else 0x11604531144450113c44e1128448111044210ec43710bc42c10ac420107841c106c416103440c102c40a10244080ff03fa0fe03f70fd83f50fd03f30fc43d80f4c3ce0f2c3ca0f243c80f1c3c60ee43b70ed83b40ec83b00ea839e0e743990e5038a0e243880e1c3860de036d0db036b))) else (if page < 8 then (if page < 6 then 0x147051b14645181458515144c512143850d143050b142850914205061414504140c4fe13f44ee13b04eb13a84e913a04e713984e4138c4e2132c4c913004bf12f44bb12e44b512cc4b212b04a712984a5128849c1258494124848e1234489122048311f047b11e447811d8472116c459 else (if page < 7 then 0x175c5d217445d017345c8170c5c216ec5b616d45b416cc5b116b45ac16a85a9169c5a316885a1168059c166c5991658594164058516105831608581160057f15f857c15e057715d8564158055e1574552153854d151854014fc53e14f453c14ec53a14e453814dc523148851f147851d else 0x1a386891a0c67419c866d19b0668199c66519906631988661197c65e197465c196c65a1964658195c6561954654194c652194464d192864818cc63218c062f18b862a18a4628189c623188860d182860118005ff17f85fd17f05fb17e85f917e05f717d05f217bc5ed17ac5e4177c5d9)) else (if page < 9 then 0x1dd07731dc076f1db876a1d9c7651d8475f1d547471d107431d0073f1cf873d1ce07341cc87311cbc72d1ca87291ca07271c8071f1c7871d1c7071b1c587141c4c7121c4470c1c2c7091c207071bf86fb1b306c81b006bf1af86bd1ad86b41ac86b11a9c6a61a9069f1a586951a50692 else (if page < 10 then 0x201c80620047fd1ff07fb1fe47f81fdc7f61fd47f41fcc7f21fc47f01fb47ec1fac7ea1f987e41f887dd1f6c7d51f507d21f3c7ce1f307cb1f247c81f187c51f107c31ef87bd1ef07bb1ee87b91ecc7b11ebc7961e547941e4c7911e4078f1e3878c1e2c7891e207871e187851e10782 else 0x24689192460917245891424488fa23e48f823c48ef23b88ed23b08eb23a08e4238c8e223688d423388cd232c8bb22e48b622ac8aa22a48a822648942244890223088b22288862214884220c88222048572158846211483520d082b20a882920a0827209882520908232084820207c811)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x2840a0f2838a0d2830a0a28189ed27b09e327889df27749db27689d727549d427489d027349b926d89b026949a0267c99c266c99a26609972658995265098f2630986260097c25e897325c096f25b896d25b096b259896525909632550953254094f253493d24bc92e24ac92a247491c else 0x2a08a812a00a7f29f8a7d29f0a7a29e4a7829d0a7329c8a7129c0a6f29b8a6d29b0a6b29a4a68299ca662990a632988a612980a5f2978a5c296ca5a2964a582944a50293ca4e2930a462914a432908a4128fca3d28f0a3b28e8a3928d8a3528d0a3328c4a3028bca2e28b0a2b28a4a12) else (if page < 14 then 0x3734dcc372cdc83718dc53700dbb36d8db136acda13594d64358cd60357cd5e3574d573548d4d351cd4234e0d1333d8cf533d0cf133c0cef33b8ce93390cd9333ccab328cb222c84b202c74b1c2c6cb1a2c4cb0e2c24b032bf4af12b0cabb2a3ca8e2a30a8b2a28a872a18a852a10a83 else (if page < 15 then 0x412904941210454111043410903f40f903d40f103b40e10374065018405d01440490113fd8ff53fd0ff13fc0fef3fb8fe93f40fcf3f2cfca3f24fc83f0cfbe3e8cf9f3e78f9d3e70f963e40f703dbcf6e3dacf6a3da4f683d84f5b3d58f513be4ef83bdcef43bccef23bc4eec3b9ceda else 0x47451cf47391c5470d1c246dd1b546cd1a846951a346811974659189462117c45e917545ad16a457115a453514b44c512f4491123445d116442910843f90fd43c90f043990e4433d0cd43190c543110c142f50ba42e50b842cd0b142b50ab42a50a742950a14161057415904f413904d))) else (if page < 19 then (if page < 17 then 0x4c8931e4c753144c493074c152ff4bdd2f64bd52ef4b952e34b852d54b4d2d04b2d2c14b012bf4ae52b24ac12ad4a9d2a24a852964a552934a352854a0d27449c92644989258494524f4919241490123848dd21f487520f483920d48211fe47f51fc47e91f647b91ec47ad1df47751db else (if page < 18 then 0x50b142b50a5425508d422508141f50754145049411503940d503140b50294095021407501940150013fe4ff53fc4fd53f44fcd3ed4fb13eb4fa93e94fa13e74ed53b14ebd3ab4ea13a44e7539c4e5d3934e4537e4df537b4ddd3724dc136f4da93634d8135c4d493444cdd3304ca1327 else 0x52d14b352c94b152c14af52b94ad529d4a652894a0527d49e527549c526d49a5261497522148752194855211483520947d51f147b51e947151c146e51b546c519d4665195464518d461518145f517945c516d45a51594555151452514144f513944d513144150e943550d143050bd42e)) else (if page < 20 then 0x571d5c4570d5b15679598563d588560157e55e557755d557455cd56e55b5568558155c556d554553d54d552d546551154254f953a54e153254a152054755165455514543d50d542950854114f553d14f253b94ea53914e0537d4de53654d8532d4c8531d4c4530d4c252f14ba52e14b6 else (if page < 21 then 0x5bd16f25bc56ed5bb16ea5b996e35b816db5b696d85b5d6d35b496d15b416ca5b196b35ac96b05ab16a35a3568b5a296875a1967459a965b594164f5931647591163858c563058bd62d58a96265895621587d615584160b581560158015fe57f55fc57dd5eb57a95db57395cd57255c8 else 0x5ffd7fb5fcd7ec5fa57e05f717d95f557d25f457ca5f1d7c45efd7b85edd7ab5e957a15e7579b5e697925e4178a5e157845e0d77d5ded7765dd57745dc576e5dad76a5da17645d8d7605d6d7595d497505d3d7495d0d73e5cd97315c8971e5c757165c297065c016fc5bed6f75bd96f5))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x64b592464859206465918645d90f6439909642190163b98eb63818de63698d663518d163398cd62ed8aa62a18a1628189e62618976259887621187e61f587961d1859613d84d612d84a6125847611984260fd83a60dd83460c982e609d823608581a6065816605581260418086011803 else 0x68c9a3168bda2b6899a256889a21687da1b685da15684da116841a0367fd9fe67f59f867c99ec67a19e467899e1677d9dc676d9d867559d067399b866b59ac66a59a8669599f666198465e997865cd97265b99686599964658595e6561955653594b65299496511941650193764cd932) else (if page < 25 then 0x6cfdb3b6ce9b336cbdb2d6c95b1f6c59b0d6c2db056be9aed6bb1ae96ba1ae46b8dae26b79add6b69ad96b55ad46b4dad16af5aba6ad5ab46ac9aa96a85a9f6a69a966a51a906a3da8e6a31a8a6a21a876a11a826a01a7f69f9a7669d5a7169b9a6d69a1a526929a496921a456909a36 else (if page < 26 then 0x7231c8b71fdc7571c5c697189c617171c587145c4d7119c3e70edc2f70b9c277099c22707dc1a7059c11701dc067009bea6fa5be86f9dbe56f91be36f35bca6f09bbe6eedbb56e81b9f6e61b976e55b946e45b906e3db896e19b856dfdb7c6dd5b716d9db646d59b546d31b4a6d19b44 else 0x7619d7b75ddd7675d5d7475c9d6c75add697589d5d7555d547545d4f7535d4b7525d4774d9d227475d1c746dd197445d0d742dd097421d0673f1cfa73d9cf47391ce37389ce0736dcd8735dcd5734dcce7335cc9731dcc572f1cbb72e1cb272c5cad72b1caa72a1ca67295c9c7269c94))) else (if page < 30 then (if page < 28 then 0x79a1e5a795de54794de497919e457911e3c78e1e3778d9e3478c5e2b78a9e247879e187851e13783de0c7815e047809e0177f1dfb77e9df677d1df377c9de4778dde27781ddf776ddd8775ddd67745dcd7721dc57701dba76d9da37689da1767dd9e7669d997661d977659d90763dd89 else (if page < 29 then 0x7e05f7d7de5f757dcdf6f7db5f6b7d7df5e7d65f587d5df567d55f4f7d19f427ccdf2e7ca5f267c91f127c45f107c31f097c21eff7bf9ef97bddef67bd5ef47bc1ee17b65ed77b35ec97b15ec37b09ec07afdeb47ac9eb17a95ea37a85e997a61e947a4de9279f9e7779c9e7079a9e69 else 0x820207e81ee07a81e207681d2071819e065819205c8166058815e056814e04d812203c80ee03080be0278092023807e01b8056012803e0018001ffa7fe5ff37fc9fe97f9dfdf7f79fdc7f69fd97f61fd77f4dfcd7f31fc47f0dfc27ef9fbb7ebdfae7eb5faa7ea1f987e45f8b7e1df82)) else (if page < 31 then 0x850e12f84ba129847e11e847611c846e11a8462117844210c84060fb83e60f883ca0f183ba0eb83aa0e8838e0e283720da83660d783560d4834e0d0833e0ce83360cb83220c7830e0c283060bb82ea0b882da0b282c60af82ba0ac82ae0a982a20a4828e0a1828209c824608b8226086 else (if page < 32 then 0x8ab22a18a722958a4e2928a3628c8a1227889ae268897a259895e2558952250893224b892a249890223d88aa227889a2238882213881e203880a1ff87f21eb876a1d6874e1ce871e1c486e61b886de1b386b21ab8676198864e18e861218085e216e85ae169855614d852a1478516144 else 0x8e9a3a58e8a39e8e663978e5a3908e3238a8e263888e1e3858e0e3818e0237f8dfa3748dca36e8d8e3628d8635b8d623558d4e34e8d3634b8d0633b8cea3398cde3348cbe32a8c9e3258c8a31f8c6a3188c5a30d8bda2dd8b6e2da8b662d68b4a2d08b2e2c78b1a2bd8af22b98ad62b2)))) else (if page < 38 then (if page < 35 then (if page < 34 then 0x93464ce932a4c693164c393064c092fe4b892ce4ac92a64a5927648b91f647691a6468919a461917645b9166456914a44c9126448911e443910a44190ea43690d2432908241b901e4068ff63f98fde3ed8faa3e48f8e3d88f5e3d58f523d38f4a3d18f3a3cd8f323cb8f1a3b58ec23af else 0x989661f9872616984260e983660c98266079816603980a60198025f297c25ee97aa5de976a5d997425bf96de5b0969259c9646590963e58d961a57e95ee57895ca57095be561955e5569556550953a54c952a546951654494fe53c94a6526949652494865209452508940e50193d64f4) else (if page < 36 then 0x9c8a7209c7e71e9c1e7009bde6ed9bae6e69b7a6dd9b6a6d49b4e6d29b466d09b3e6ce9b326c99b1a6be9af66ba9ae26ab9a926a29a666909a3a68d9a2a6899a0e67799d267399b666c99a66669996664996e657995a653994264b9916643990263e98ee63198c262f98ba62a98a2627 else (if page < 37 then 0xa236886a1ce86ea1a2867a18a84fa0be82ca0a2827a086820a07e81da06a817a04680aa01e8049ffa7fc9fe27f59fce7e99fa27e79f9a7e39f827d09f3e7cd9f2e7c29ede7b59ec27af9eb27a19e8279d9e6a7979e567939e4678c9e1a7839e0a7819e027559d4e7509d0e7419cb2729 else 0xa72e9caa7229c7a70e9c2a6fe9b1a6be9aea6b29a4a68e9a2a68299ca64a991a63698ca622985a60697fa5fa97da5e694fa53694ca51a945a4f693ca48e915a422904a40e902a3ea8f8a3de8f3a3be8e6a3728dba3668d8a35a8d4a3428cfa32a8c4a3068bea2f68b9a2d28ada2a68a1))) else (if page < 41 then (if page < 39 then 0xabd6af2abc6aefaba6adaab4eacfab02abcaaeaab4aac2aa1aa7ea9eaa76a9aaa56a92aa3aa8daa32a8baa2aa7aa9e2a6fa9b6a6ca9a2a67a99aa5fa97aa5ca96ea5aa962a53a946a49a922a47a90aa3ea8f2a3aa8c6a2ba89aa01a7f69eba79e9e6a7929e0a77e9daa7629d3a7469cf else (if page < 40 then 0xb162c56b14ec52b146c50b13ec4db112c42b0eec2cb0aac28b09ac25b092c1fb076c1bb06ac19b05ac15afd6bf1afaabe3af82bd6af52bcdaefabbcaeeebb7aeaab94ae42b88ae1ab85adfeb67ad92b4bad1eb42ad02b3facfab3aacd6b32ac8ab1fac76b15ac42b0eac16b04ac06afc else 0xb596d64b58ad5eb576d5cb56ed54b536d4ab51ed40b4ded2eb49ed26b496d23b486d20b47ad1cb46ed15b44ad0fb43ad0db42ed0ab416d04b40ecfdb3c2ceeb3b2ce2b382cd5b346ccfb336ccbb32acc7b31acc5b302cbfb2eecb5b26ec99b256c94b23ec88b212c72b1c2c6eb18ac61)) else (if page < 42 then 0xbcbaf2bbcaaf27bc92f1ebc76f1abc56f10bc3af0cbc2ef0abc26f07bc1aeffbbfaefdbb26ec3bad2e98ba46e8fba3ae8cba22e85b94ae4cb916e33b892e21b832e07b80ae01b786dd6b752dd3b736dcbb726dacb69eda4b676d99b65ad88b61ad83b602d7fb5fad7bb5ead6ab5a6d67 else (if page < 43 then 0xbe4ef92be3ef8ebe36f8cbe2af88be1af85be12f83be0af81be02f7ebdf6f7cbdeaf79bddaf74bdcef72bdc6f70bdbaf6dbda2f66bd92f63bd8af61bd82f5fbd76f5cbd6ef5abd5af55bd52f52bd42f4fbd3af4dbd2af49bd22f47bd1af45bd0ef42bd06f40bcfef3ebcf2f36bcd2f32 else 0x302ac01efdebf16fc4bf0efc2bf06fc0bef6fbcbeeefb9bed2fb1bebefaabe9afa5be92fa1be7ef9cbe6ef97be56f94))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2779 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 27, refAt (2752+i.val)<12331 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2779) : refAt i<12331 := by
  by_cases he0_22 : i<1408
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
    · by_cases he11_16 : i<1024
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
          · by_cases he14_15 : i<960
            · have h := inPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := inPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
      · by_cases he16_19 : i<1216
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
        · by_cases he19_20 : i<1280
          · have h := inPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · by_cases he20_21 : i<1344
            · have h := inPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := inPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
  · by_cases he22_33 : i<2112
    · by_cases he22_27 : i<1728
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := inPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := inPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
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
      · by_cases he27_30 : i<1920
        · by_cases he27_28 : i<1792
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
    · by_cases he33_38 : i<2432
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
      · by_cases he38_41 : i<2624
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7277, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2779) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7277, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 165441958047722345 54818928967354478 43559959947708426 199637302235300614) (.w4 336293918546398098 391085791597112126 126171263641659453 216971117002862)) (.seq (.w4 15701127203193322 10634977049256318 391042742823878726 158833072848055142) (.w4 375568250654626390 54818928967363026 301250301126313994 55381896101825738))) (.seq (.seq (.w4 27234033631045690 390618073967437646 71903485209406 117590108088898942) (.w4 128009466700565570 354035307495500614 388233379020351322 375568250654369986)) (.seq (.w4 55381896129489362 38495296168994874 75200899502254942 158270651061570742) (.w4 237078207038822194 352915348194722 242139980473630734 115760134218257826)))) (.seq (.seq (.seq (.w4 228630367115750170 74524015795447642 367124795819755050 38503619477308630) (.w4 58909443229679686 227372485970209234 133071347612977234 52989307380115782)) (.seq (.w4 97462508162583846 128004394350480210 375568250658826074 75939370809237710) (.w4 56086098971921298 390479677153150518 362330353892132934 390769557463050434))) (.seq (.seq (.w4 52285511333817158 173321831304866474 185990580382797010 354458168508090506) (.w4 367125586317348074 336295409034266734 173364897111419710 118152224691001797)) (.seq (.w4 50741772326080082 194858442153590794 376687437703618166 27234033436797722) (.seq (.w4 194898123357890382 126174626750472573 101685530639148298 128989835931879574) (.w4 118432213556336274 36239978504197538 199641416595082710 38503628404884454)))))) (.seq (.seq (.seq (.seq (.w4 354037072680125190 336297071148339618 376695735525517746 354454341698915218) (.w4 74532416578199922 367124795819755050 352621734176729918 271553278279091490)) (.seq (.w4 3731079097816962 112108569947606158 73114613764656886 118433991728893150) (.w4 205269747789668818 365152684332354050 217093565231732370 101974465835242662))) (.seq (.seq (.w4 134900801932165894 116330338479710766 345592750598984098 336297277312930526) (.w4 104218427612801458 54960224785730366 56086098963138070 301259410912642614)) (.seq (.w4 55523213705022666 389502202783008294 120409814144297823 354458168708375306) (.w4 389502202807134674 38644244492684490 201336476982906206 128849300495601146)))) (.seq (.seq (.seq (.w4 388235857437855426 390479677153150870 362330353892132934 390623421200804034) (.w4 332044595239659354 301672341896888322 349803094029571346 376694704682763778)) (.seq (.w4 158686356549217050 389492174026638086 193584417427072727 38493320148888234) (.w4 30047606256862055 369794878273684066 127022861075028098 192177459130335234))) (.seq (.seq (.w4 6833200626342738 251858941688881246 2463230599961198 88175156860224518) (.w4 113505718640123994 158545627610680554 376694150749295006 354025983074569418)) (.seq (.w4 128567743982011462 375564509879281366 291442971250731866 15699662499152361) (.seq (.w4 252697280916686938 11329438713319178 376836013289053542 291400802952874438) (.w4 38502378329935430 213719550521967366 390479677153160030 375568804881045858))))))) (.seq (.seq (.seq (.seq (.seq (.w4 367118585607039442 74522585361492798 390522403258828330 97323231013309445) (.w4 381338981570907430 12034161316269290 920679217073834 367821310638495046)) (.seq (.w4 67626465879461266 58901351334879794 390620740869228358 115619379446746794) (.w4 120401288602651894 74919450080518526 76634296367917130 135886183298827914))) (.seq (.seq (.w4 53693016224634514 382465792164826406 333627422772497610 120402027261526086) (.w4 354029084095358194 158827441890338650 375568250648334746 367125234216411342)) (.seq (.w4 68331231090518846 55524269972719602 54960224785729062 55944863233148438) (.w4 362330345301935862 36669865275140954 33003969664057366 260154035468796863)))) (.seq (.seq (.seq (.w4 109849103689387594 128989011405116370 55524119889381998 260125814532408870) (.w4 367826451801113310 308572653681577306 120544628845644258 169945506123681090)) (.seq (.w4 101975771796415830 20910272968108498 118965301635777542 33714378941341910) (.w4 116330351355953458 375568250842451162 55381896134076882 54818928967353922))) (.seq (.seq (.w4 362330371072527274 27666802819663062 390488082174256974 351078695079811003) (.w4 69038779978681902 68329921207019354 332775472747316982 362330353892133778)) (.seq (.w4 376685663642790082 390477005453591486 389501803054171206 276312549609515870) (.seq (.w4 181762468468426134 116323122729917306 24989938765570139 77476977447079110) (.w4 112809989812849846 213293829030484438 354448393306448690 336304076200677922)))))) (.seq (.seq (.seq (.seq (.w4 79730735737678258 116745274957432346 354025995954750678 332785707966727690) (.w4 362330353892133778 376686754836457666 321801731635513158 384292742240468994)) (.seq (.w4 201195430248785658 256497540724359506 61303023954367014 55100412524169110) (.w4 27656091175947478 390488082174256974 58196950832974978 55524119889382870))) (.seq (.seq (.w4 389502202783008294 302487875850151770 198653084718139638 232289288356957146) (.w4 58202779174637138 127863811455125318 376688876517663986 104218706797603010)) (.seq (.w4 55524269972719510 55100412524168742 118825453394667578 296896956612805338) (.seq (.w4 67626465879461162 65515098355996214 354453620153322194 375569874311385638) (.w4 189336167624944082 288302267790722482 33707734614612810 43559427345286666))))) (.seq (.seq (.seq (.w4 214141148877330375 388227911748748222 27666802819663062 200030657609803598) (.w4 12036699725040338 376695349033372830 389502645056087863 54960224785729646)) (.seq (.w4 55100412524168726 55381896096065334 113373445687846970 204993212084061834) (.w4 308042706304182706 36239978688490321 390231530867852502 381621607759154497))) (.seq (.seq (.w4 116330351329739710 68330368082185434 56367054207649778 62700224003246114) (.w4 116752804035364386 27666802819663062 390171149021292366 381613331081533382)) (.seq (.w4 354458168612166778 388235857215950058 213756981485054782 17806932538759661) (.seq (.w4 367817492403257718 295904200942878722 227371134351121458 10767296208509450) (.w4 367118581098424154 56376859916051798 253997655050225698 0))))))))
def a0 : List (Nat × Nat) := [(2485,542278189844278818696275435579),(217,314474552489423263587360940063),(2774,8080574718777519243310),(2775,596753295003649517943046021166),(239,6510970433205160060014272241434656),(2101,1718903132147129377182456096002101071280209034752048228020564378509328),(1615,38689205242831341699194897),(2070,354710742994649891364715415121564797869180488792940573),(2109,97258969202550708721014712396685197724161605128329867839441659389389928890384),(1521,41873258042758843351845233358186741777),(2509,563543991294373959300576402118133021941790),(2772,171523084083203709234232897541778090229777),(1518,596753295003649517941233762350),(1804,10684981841851127055509001239723484889911036369575280506956780030503788575)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 212117933860921 116320863617097338 354025996280464906 389502919740959578) (.w4 384285307581406259 221984112336639358 323492309026409630 77479915204707038)) (.seq (.w4 229341008064220342 382038588761903686 93946076761491062 336303432177362162) (.w4 104218951598811570 55381896126728086 362330371072527122 274508477510388950))) (.seq (.seq (.w4 253961642059826390 38493363269080446 116331420811340638 308289094488008526) (.w4 303785036259985538 174021906606789062 242147810198754566 116330351330530454)) (.seq (.w4 388233379059798426 375568250654369986 389492173805653266 189408970529113610) (.w4 12039311186398561 375568804727688350 111968558650567122 301641401964104594)))) (.seq (.seq (.seq (.w4 118993913899199094 253966705684190470 27656576665722486 354458168776918086) (.w4 389495846255529194 56086932145505834 390664000026510902 111115943196823113)) (.seq (.w4 77487049217214014 29774365043920042 96763837330032102 93946205639353258) (.w4 116330351330534642 165166646368739534 375569874311385694 55524119671679442))) (.seq (.seq (.w4 54818928967353894 362330371072526346 272091666459863898 135600610836022186) (.w4 118433987355410434 10491159974190666 93667612485558738 354029268796115646)) (.seq (.w4 388235857457915738 118828687668744610 76635232489505502 289013703128059062) (.seq (.w4 274800973454051942 375568804600808270 115627733347798250 354025996269718354) (.w4 119985183598352315 77796014001474 305337821453160942 304626368726503838)))))) (.seq (.seq (.seq (.seq (.w4 1029665805636002 46655991605435534 260153292322702762 281967667441762830) (.w4 324900336855089642 258888948589724102 305333518041293242 375568804826390910)) (.seq (.w4 158686356762856682 43569748220913858 354025227139220242 10496829352387026) (.w4 252703478554460263 3592420362751198 213716350733058346 354458168508098622))) (.seq (.seq (.w4 389501261995642090 101263803645766066 56367054207650846 56086932144981530) (.w4 361319379851871798 128987529455541890 128849089857788106 354458168746256446)) (.seq (.w4 388235857216481714 390628815654431550 128705221257898047 351075418086641154) (.seq (.w4 115486299782323842 338123952574107218 321237120572524358 93946205639347762) (.w4 116324523079967986 61303062842649370 55523024459860734 55100412524168742))))) (.seq (.seq (.seq (.w4 181633645216999482 376695808594880574 6127962926655519 33565893120820242) (.w4 27514206920967082 122234299063796454 69737540822830862 303785482933439646)) (.seq (.w4 93667015485101622 134900913527524858 388227911768418126 104227996791017882) (.w4 55381896126728086 115617553985637138 376686999616951338 219290523178343))) (.seq (.seq (.w4 32440998266601474 118571413506949862 284504326737562970 303785259597498302) (.w4 204987010359432758 116330995357125970 181625257380090270 43569748220913498)) (.seq (.w4 53139205870136126 126875629697270503 377393680663381926 68332068820684418) (.seq (.w4 200034673522707670 25688429291833278 69739116044452574 124486189139559138) (.w4 25829354685042062 111114585779932678 377390433515282874 336303431877466338))))))) (.seq (.seq (.seq (.seq (.seq (.w4 73255583173126974 181625257089238554 27666412036761434 192740787038520806) (.w4 101262330173393682 55381896129480598 268182835805792078 33003952484188166)) (.seq (.w4 303046689439814046 367858152966657590 18085460891206289 112807008951272738) (.w4 65097198017383898 124485995793812138 354453469832613366 27666802824391122))) (.seq (.seq (.w4 378516478208747342 123217468588361518 76632256163155318 93667015748553814) (.w4 113645876192159958 20899592295353886 116330995295388390 99010874267609282)) (.seq (.w4 55524029448784786 55944863258576422 376686999616951338 26152792631739154) (.w4 132226261257883021 93667612655821242 367114728573577702 104227571610101078)))) (.seq (.seq (.seq (.w4 73255582917658518 56086932144981530 27660459224794678 101970784996103526) (.w4 55381896134076882 245915094887114586 70375413322222 301682323275187118)) (.seq (.w4 43563099624906954 2463544028365586 109153417794492302 389501815950083626) (.w4 200062373942765390 375569212781170174 181623418843891606 187086824775690074))) (.seq (.seq (.w4 131664041503034330 118432243765676646 173751946435303310 336295340308366054) (.w4 390479492286065470 354458426280316178 361349619884043102 55381896086104498)) (.seq (.w4 38779716235405370 67765102855132782 375561576280824698 55523024713616618) (.seq (.w4 43562056176961062 390477783154763598 26152805698702926 25969762485868545) (.w4 26113021158559306 224133656575807022 158831268774478746 115617536805242774)))))) (.seq (.seq (.seq (.seq (.w4 124625045333152810 53132093497616446 361347132749447762 390620818295819858) (.w4 321244374915164594 388230243705891674 354028702111049562 127579429015421671)) (.seq (.w4 122800057993727534 113645876192152946 128987529540469478 223280663080666950) (.w4 127869811544493526 200486434239876674 354458168750712862 388235857216481714))) (.seq (.seq (.w4 68329809448217406 115626904128783914 120517537530063706 375568804663072970) (.w4 10494621872203807 354032915447753330 158833751196765418 192786232430760346)) (.seq (.w4 384005911521070389 354458168746251622 101263803657693978 56086932145505834) (.seq (.w4 390628815654422070 225119535405705278 124203764848986034 134900557050358426) (.w4 389502846842775386 354025974551350486 178528362391186075 354458168519754322))))) (.seq (.seq (.seq (.w4 376695349066016086 32728945743927227 17804707515538982 274789948310618486) (.w4 48767161318970750 116320417098826966 389495841746660122 383766750388227286)) (.seq (.w4 354451481356996373 48812572105320882 48907335954662597 43137412649652718) (.w4 15692756101693442 70911025710294 168118448489966286 48766912238129830))) (.seq (.seq (.w4 213721586632425542 375561099689924162 158833751196765418 389502202593350042) (.w4 104217868967282202 117737966454113834 390487223155239774 188211363160205134)) (.seq (.w4 64670991357384958 116461454991895106 128986790742922622 128426761405012170) (.seq (.w4 357689869620285006 390627960725766910 163337316686702414 367125586392976618) (.w4 390655104865479486 0 0 0))))))))
def a1 : List (Nat × Nat) := [(1375,2596462903819718770088098832801837),(2169,23928639448182330599923608624935608331),(867,309814234846271500729367059147003333677212808098816030),(859,53337869793773569045189813955597803532),(2613,563544822447316343968517688568931124985886),(2567,7849889266281422644744940438683664),(1369,328068593385077106480983493883843381256223),(2726,6021499324190879815952411163460670486401646622),(346,958238436268090832956412624992),(2775,6111139272742241608441812397375996442993762350)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 95492075970440029 115626904128259610 54401083705895770 97323231013309274) (.w4 135463854898614022 354458168768275402 388235857215950058 362330353892141886)) (.seq (.w4 116753667636137174 200060446494206015 132085975024339666 116330351330529030) (.w4 389502847041473754 181764573090982471 131804491213116938 45670850663875978))) (.seq (.seq (.w4 171071629269204994 163337316686695694 53694914844495082 38493032708376186) (.w4 354036772017613630 67626483059299851 97462710076118582 21049284794852278)) (.seq (.w4 389495987957999438 49861803624695418 36106641388012974 121921325787974902) (.w4 25687566076020662 125612200828800538 189644755757505330 53694880231523262)))) (.seq (.seq (.seq (.w4 246333265494083194 2189108604503266 251608291902424066 251572093776240877) (.w4 354452911601287494 367125586392976618 55100412524169326 27666802824383618)) (.seq (.w4 362475459640240710 68330999455230814 362330353892133542 131801300176639499) (.w4 354458168767747594 55523024725544170 390628815654422054 268460432663226430))) (.seq (.seq (.w4 21047930939477766 353188919877242198 116330351330536006 389502847041473754) (.w4 362330353892132758 380811521169501018 97463968513988093 132085974796273170)) (.seq (.w4 214170835687771910 232295679237885389 354458168530505482 198058889975900626) (.seq (.w4 198513197394496346 116743832158939602 132234658146194955 354453422590725794) (.w4 198547497266653978 97463968513988093 390198330935807330 214133748722378550)))))) (.seq (.seq (.seq (.seq (.w4 354458168767746890 376687420301978034 55523024725551898 390479690094937638) (.w4 380811520914434910 251572008082411089 127863811727892162 380769206907643362)) (.seq (.w4 116330351330535486 68339937280076242 390487218886739498 38497610056575838) (.w4 354026790842863366 376687420301977434 387215649193011994 387102252147223266))) (.seq (.seq (.w4 135323241864178286 376687437723281242 78322497547086618 301259397839916246) (.w4 55381896101825738 381199373874309178 130824573057149551 2181909970616826)) (.seq (.w4 301670808491465426 318568966533090486 10767296391752094 301250911107223970) (.seq (.w4 55381896101825738 135462953177655354 376695520832071382 38500080399090606) (.w4 388227911781385430 382174309963465470 274555572159719486 75229206251509757))))) (.seq (.seq (.seq (.w4 89591229252834814 102254162740840074 349804687438187214 388235857438255726) (.w4 115618236919908462 74524015795440886 367124795819755050 390627960973503294)) (.seq (.w4 349806950041103194 354458426466176590 32415869819628314 135604184269528602) (.w4 106752505454332934 36381480658603798 120404651582750790 369228268951242674))) (.seq (.seq (.w4 58901351334880650 21050096543926086 135323125970573090 375568804881043194) (.w4 158693366138737190 55524269966961470 55100412524168742 274059353930803258)) (.seq (.w4 378655395685931022 113516632355972942 29777706195420566 384322446479525350) (.seq (.w4 384286643335272761 231023540037159530 322360125588840066 388235857216481114) (.w4 354025996026587966 131773860519546146 233248901324155534 175578965330691250))))))) (.seq (.seq (.seq (.seq (.seq (.w4 45533463157080546 43563095369258338 192635079333446418 70729270211057609) (.w4 197811545879415966 115618688166333034 181633615374255318 214311448865220442)) (.seq (.w4 131631942085578173 367820894222623322 2188597422002582 117587513927606654) (.w4 45670730209891682 7811332199744694 383299191868162050 158833751197296474))) (.seq (.seq (.w4 354025995982547774 271279894778023202 214319067837957674 115053663657856617) (.w4 120964861344947718 2466374297257906 125611874298036818 116324518557978354)) (.seq (.w4 115627308166882646 181623350402417426 271526053613741914 189644755596417846) (.w4 53131930317558170 3307762792433071 245130630602753290 245097980436879041)))) (.seq (.seq (.seq (.w4 234825324764269726 246370179630440698 46374538043262178 17804299486299410) (.w4 70409549840758 214281078820248574 354448986028971050 388235857216481714)) (.seq (.w4 55381896096059810 54818928973383394 27666802824390714 245911963855953438) (.w4 244677052261662782 70375413319066 25833268390986670 116330351276396058))) (.seq (.seq (.w4 43563091074558746 244718111893826366 184551848881759157 175147810805973034) (.w4 15982314419333778 305334858163360238 304626613795234174 321659195410153542)) (.seq (.w4 135188302789938346 308570248370654502 96760281059887962 322363239440125706) (.seq (.w4 169944067131778906 389492328463673810 126004250842432274 375568804677100938) (.w4 76717979183570 31323078407556238 42292605271215262 321659255636172006)))))) (.seq (.seq (.seq (.seq (.w4 164033380534914242 219767298335647114 375561245696270934 169944049951773222) (.w4 93100870419288474 54818928988063638 54259844442033366 102256589637354070)) (.seq (.w4 295348436350605258 55944863263563294 55381896103136286 390488082379515962) (.w4 125021772799617086 375569685142250890 271280521955584466 109143629521292202))) (.seq (.seq (.w4 362330353892132974 390488082461171330 118442297372682074 187113976240211902) (.w4 387245304507993094 125611874211138394 354029174320074506 181625257400929514)) (.seq (.w4 124308516170704730 200061807947752846 116323655264177506 65097197196645418) (.seq (.w4 11614581674544490 224836760088153246 42574488268509994 167836960319275910) (.w4 36389847232355866 116325790098718790 67206993413213402 57643462788449494))))) (.seq (.seq (.seq (.w4 325881161147155974 308572129491489990 69745748529189930 78331216285733706) (.w4 56087095577750158 274792263250282038 390487223493926430 362330353892132758)) (.seq (.w4 163478088534797118 189229702864077703 174596014852081914 31738302986262046) (.w4 308576381583959086 163476915778030426 336297277312930526 73255583173126974))) (.seq (.seq (.w4 181625257089238554 173752126783039954 56087095577749338 271272353021888054) (.w4 390488082461173582 75929960247266334 69781667297035818 301252410263670445)) (.seq (.w4 274798959359625150 367125234184953374 78322686525647678 105062225178594334) (.seq (.w4 115626904129308218 271317755229055834 324617951205730409 93811854712965606) (.w4 61303024195798646 362330353892133042 16932070322932414 158158577951644470))))))))
def a2 : List (Nat × Nat) := [(2775,8892317041809104650286),(1787,314474553079750606291491749933),(1907,343044506753018004496886994998458214580289),(2575,8080574718777519513646),(2730,4868320583066245261631930193420319),(1368,19084669904343497596370656083338659744363999709430124904980525),(1677,3167010744425973906996428543684340562067144716),(1741,1240269454257537441186736248803104257219214843244062190387635142361094),(1738,326707463917393359880315973770564587757599),(2285,1064700372509488427112273879185),(2098,381673166948703552228406200349411127810373335560699935),(1522,42207431209107724717435582634194108446),(2403,20791318126964372431305757762392971880472200168918179595690014),(1927,66196068109754933187133486),(1952,21925033691918966485481098220221672492718684635232),(1123,7832065817128236095238338394463585783567073674678988542359820010596058599602801172486)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 255516711917261197 2464561796684798 158829958913786890 199225066767031295) (.w4 325885645148457190 187960626139303498 252135146887908314 45811527990185230)) (.seq (.w4 211151343518666 301675928300886862 77757537713331054 124625045501840694) (.w4 43561205486527438 128574108879889322 354033430627290690 115760134114977626))) (.seq (.seq (.w4 367118585607033566 375569874311385686 85077493241948626 109144312438261654) (.w4 56087095354263082 390479690094937654 135573665619061598 109990232055813278)) (.seq (.w4 124210525344175426 318287461738024726 134901012289751658 376687420301977434) (.w4 55523961028422426 26954757673125414 317612764994021198 70723540775934265)))) (.seq (.seq (.seq (.w4 315615545153490674 354028761927325054 388235857216481114 121917206986173246) (.w4 226802454772129754 114498977170792706 115202827667048142 58347575587178566)) (.seq (.w4 135462952961116778 271281200501040986 55532855906740286 297354624340133414) (.w4 234547367366820777 244676247966548786 113654509260314926 116324518764943882))) (.seq (.seq (.w4 95493407415675710 58339127095658010 219766593938590398 271281200501034762) (.w4 55523780627868506 390621007403877926 297352201971247166 70724580337847745)) (.seq (.w4 327428767014129034 164034561624313126 135462785419384934 376688872222691058) (.seq (.w4 93100870107596314 271281200501034014 55532855906740286 194684205297108518) (.w4 164738248998848178 58337984807113274 301637463480011470 257482664775586470)))))) (.seq (.seq (.seq (.seq (.w4 164593238018040810 208508531203838518 115620693916067674 376685667872083146) (.w4 21041910581757142 2190636280948558 323492974879904422 26954757483467170)) (.seq (.w4 323520943504950486 115053629189066341 326722824501666794 102247625766801026) (.w4 135041397614119630 169951063842826074 376695349016466014 93101265264248526))) (.seq (.seq (.w4 54818928973384734 115617553985636554 354025974781651806 74528778740900210) (.w4 367124795819755050 60353114569648958 24456933294807353 115625461141147077)) (.seq (.w4 275495229052461819 26951707915262482 70911240405810 168118448489965974) (.w4 112387292131168934 208646872275687678 164034565916658414 96759885862738022)))) (.seq (.seq (.seq (.w4 384568655126529714 109995420318640822 163336672216425282 388235857215950058) (.w4 389495841746653602 55523780369254094 54818928988063270 362481322048563258)) (.seq (.w4 28791620384001226 317126438556740442 10496661981699134 382353409917921906) (.w4 8628579636027029 240731480282829450 113231717061300878 10206399331375358))) (.seq (.seq (.w4 384572950194883742 120121102315104950 387526792723369310 354450828340831042) (.w4 376687420301978034 389495837451954970 55522697996338714 390620427583292966)) (.seq (.w4 271272331398424638 227195183574756186 135461454072450286 93811854712965618) (.seq (.w4 354029260220075506 389502846798997938 115626904128783914 387567354368562218) (.w4 135893759532804781 125900002100316658 116330995576016634 26963115703609810))))))) (.seq (.seq (.seq (.seq (.seq (.w4 384401006542268238 28957560742288386 240311106208339233 135040740682827866) (.w4 111958989403793742 58341231680227926 197808818534000975 227224134698608746)) (.seq (.w4 126036959975113398 93099719366879666 181632786167432746 376686750283671386) (.w4 18508012705847611 38780988633847058 354027319033793898 112672245858772826))) (.seq (.seq (.w4 17945449487572075 70375413319066 117869113422710110 25826619858430202) (.w4 116182634306540702 98449324305094958 164458925829464242 102252492034347590)) (.seq (.w4 28932907690432826 208362493965960710 163329293412018950 158552628407373034) (.w4 68330891809588942 54818928988064798 115617528215046722 354037068369701726)))) (.seq (.seq (.seq (.w4 74528778740900210 367124795819755050 354457056185756478 135436475786930238) (.w4 120131263933262490 376694704787885554 387243345285188822 388235857438248442)) (.seq (.w4 69320083160859447 116461454993327918 322649898331610106 135041466332415626) (.w4 26954744558457250 354453723472794666 21051965099027262 11616474865706830))) (.seq (.seq (.w4 112520912822665310 89307619655355894 48914564572581342 243407043079636234) (.w4 70392367875350 282108838738853894 15697351918821194 36389847232355866)) (.seq (.w4 205271882739286086 54264148068739838 208362493965042486 181633555101723318) (.seq (.w4 116330995576021826 158834103627091162 54818929046917530 109144312422533230) (.w4 26962291072109782 115202827926055770 55381896101830174 301295664860571706)))))) (.seq (.seq (.seq (.seq (.w4 17804827980928513 246371107386884098 158686356557730474 202847597800129278) (.w4 69315942673486574 246646195820627758 189792790401584366 243407043079636334)) (.seq (.w4 17803857065213974 383868665758158418 2181910256492182 54257254846767486) (.w4 128426881894646998 271272331571695182 95502302599653438 55522616433117078))) (.seq (.seq (.w4 354036209402709526 376687437525624666 158686356549217050 31036650594085694) (.w4 115481090236288626 194718877265499894 54967010852014670 354455282282596494)) (.seq (.w4 388233379064129970 167128591467489474 352060625457802 136027908764402714) (.seq (.w4 389495837412364706 390487656976550738 118720882824883039 48626011462115346) (.w4 388366273902347746 238061110238973278 376695349033379662 50736150399626010))))) (.seq (.seq (.seq (.w4 242139976144584906 116324381122957990 216985486925697434 121812284124630629) (.w4 10072327724927510 111260545960316062 203297915524812070 90989958212821434)) (.seq (.w4 54961027945663290 314198755663611426 135039623874021814 134900900532783242) (.w4 216950500046088982 375568250830269278 203869455666454734 167271605416168006))) (.seq (.seq (.w4 23433919240406434 633995189223430 136027908764402722 158544330570672986) (.w4 101975127401507646 113656518239037906 116610602084666490 91837153258833626)) (.seq (.w4 295622283390028970 93944625140139546 158686502535109838 388233379261785430) (.seq (.w4 167127092505553090 21322848324883082 352129370750990 136027908764402714) (.w4 117730373048013218 185609058303282002 0 0))))))))
def a3 : List (Nat × Nat) := [(1791,151400079865422053483921555095778926765322780635453889880149827601),(173,27520371211995440500414616542363799233205135023345503365038108),(2238,1348099364684405066857728727892845414845585783390189900218265315278872),(2716,196025574476722019488237667539940861534225),(1957,28580937490377800276763470251734327307),(2774,986398281100771374),(2775,4888602992670007684587804848144415),(1541,4888602992670007684543274627219487),(1318,12103594761593073786219563438619946117961210874782411955453983)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 249323081328301209 354028702111050586 159667365602301083 44826532906212202) (.w4 30616195527022706 64951525574903150 379787377374596446 376687420543412058)) (.seq (.w4 112249350533360410 18225631483990510 493962081534558 7108791522624542) (.w4 71783970308106 136027908764402706 249316943952941474 354028702111050586))) (.seq (.seq (.w4 30048108770919675 233557734116626050 27234196500190550 307867372615174282) (.w4 115194117575476474 169943628947593238 367118581312072146 13310496872006866)) (.seq (.w4 26811623256031750 167977581877723146 116324381359935258 354454341960012186) (.w4 187536398181174546 115337895737493082 291822929524887082 127868823637661430)))) (.seq (.seq (.seq (.w4 52989148313884762 77628581205312358 128001920554437942 117733529821318722) (.w4 112249994981484978 167136571644380370 7108791506375306 167977581877723146)) (.seq (.w4 116324381359935258 228631514087100826 187536423950985050 129833852743124570) (.w4 288865217686998466 52989148313884762 50736150399616210 242139976144584906))) (.seq (.seq (.w4 113509622747566758 136030047544479418 135320270056919458 375568804750633754) (.w4 107746407086271294 370638817803962474 76781205638679246 120121449982265782)) (.seq (.w4 388234190783581882 376686711628572866 216953369019226466 390480312877524826) (.seq (.w4 291865170829840802 21470414908755589 102252504892382058 118432239366638026) (.w4 189786021444257590 27234196526403010 132649212739650630 376694150555183898)))))) (.seq (.seq (.seq (.seq (.w4 18225631483989110 26811623256031838 36943601437312418 242139967554389286) (.w4 158545627629556390 354453985314281826 249325366250908082 354028702111050586)) (.seq (.w4 105204075110508839 196967412921731630 378798461152330790 187536433422211294) (.w4 115335198609446586 367124284774885198 375568250654364382 34277187099503058))) (.seq (.seq (.w4 5700007899365390 167977581877460994 158544330570665754 64953041744505662) (.w4 132930348125980250 240983488884189978 313217145275486670 354450815791599138)) (.seq (.w4 249317785980447154 493983533049678 36943601468900382 242139967554389034) (.w4 116324381122957990 389500712125534618 30048195005557559 233557747067981450)))) (.seq (.seq (.seq (.w4 336297071108494678 18225910656870834 167977581877854222 15837805868551962) (.w4 354028702111964078 354451511309044170 376695735613072138 79871756689516815)) (.seq (.w4 115055531859580382 30048108956159598 104785779678842042 247352138243842950) (.w4 42718876611579662 37084343256810758 36943601437311738 36802859691213466))) (.seq (.seq (.w4 88181749670812386 124202987693608726 369792644993287431 122231889478222886) (.w4 57211943117204278 76775269962942262 115760640895421898 367124284980275994)) (.seq (.w4 43422443737125598 353095859638926 136027908764402714 58764878710378914) (.seq (.w4 390483769991178706 291830785255343106 375568804753381314 370641807377632490) (.w4 38497494048811838 380211956368190007 388233267588047702 36943601477950382))))))) (.seq (.seq (.seq (.seq (.seq (.w4 158544330579188450 354453985314282094 158834172122442162 322473677212298046) (.w4 128564870336550162 216953369069293134 388235823078516558 36943601477950382)) (.seq (.w4 390480312684190434 389495837412364706 17100294394910743 354028774765173206) (.w4 295733554242856794 56508341497826330 162490336283133474 27656576513148290))) (.seq (.seq (.w4 119419433326281798 354454629715214642 388235857215957426 13310496872006866) (.w4 50736996276437510 36943601438229426 158826406851320546 295806902620458218)) (.seq (.w4 370667997768260569 120268123196040133 111115741124695062 298584797151300902) (.w4 370635837155517762 354450476490498262 336303431995042586 354032760532838834)))) (.seq (.seq (.seq (.w4 33285964366282766 167977581877723146 158544330570665754 376685680933940030) (.w4 22595493669350234 123919438170489318 295799859056551758 55242790735780525)) (.seq (.w4 102250744105347886 49612934714558946 38493363196200330 115760147202769202) (.w4 13307301224589778 50736996276437510 242139976144584934 115620685072896678))) (.seq (.seq (.w4 354451494059708066 158826406994848538 370178192501582654 70725452298521870) (.w4 384293571320153690 161499092018596982 43287581891691730 353392091136014)) (.seq (.w4 136027908764402714 389495837412364706 376686750283664062 295339330955946667) (.seq (.w4 219771400218937950 388228491590045450 384255235577417458 58760725534016998) (.w4 73828660435691986 322081154578058914 354459250892803866 111827245406522475)))))) (.seq (.seq (.seq (.seq (.w4 354458168713096030 158834172122434794 382993812144466750 54967539148988198) (.w4 385699004697488062 336297066813526562 158826406781069746 376685680933940030)) (.seq (.w4 306430247818963802 306491943596656138 114493561245210113 306459542631424022) (.w4 354456914394809710 50737189891418906 376685680766287882 216958759340540670))) (.seq (.seq (.w4 37084343230995374 390480312684190434 389495837412364706 337562595217090382) (.w4 319830089184248098 361493952267886242 115767401173421406 352859842226642)) (.seq (.w4 115197162640180250 18233113635652350 167977581877854222 158544330570665754) (.seq (.w4 233529710580542270 271835985635115646 93811986733961630 134619541629773319) (.w4 266488055816195522 48915629519340006 342637181755402274 115194456719819570))))) (.seq (.seq (.seq (.w4 115768045622602590 249317785980447186 493137419904846 353392081568798) (.w4 136027908764402714 158544330570672986 390658704100109118 128712372372049409)) (.seq (.w4 178528856307337370 92818050851870518 54398975681568550 93945806196124246) (.w4 114495394111655494 117591121778120994 122798322706360602 48634661592702510))) (.seq (.seq (.w4 96767238944130534 57916343591177794 375568250842451074 376686711713893494) (.w4 354032760532832750 37084343254319622 36943601461691810 158544330579188450)) (.seq (.w4 216958686266199630 390480312827711046 354459285467369890 354036462864999363) (.seq (.w4 390488047872190298 325146723157481494 54960920583805182 64952097099025986) (.w4 15843423874654726 9830406360266 0 0))))))))
def a4 : List (Nat × Nat) := [(2701,940873120095284633975923367981),(1541,8080574718772553039903),(2073,15066834332252065960947472180896831988619211811940709219696656),(2633,356568744807181873710943690769),(2101,15066834332255720027273012282945998922445855405218724109959200),(2177,2535568624824236662141858466750471),(121,284377164971052258387750892106124128954790826670923818),(2433,42374193242771089831502991893179015307),(2775,8080574720429068238879),(1848,8080574718777921749023),(2288,17226552106398041043492016635201904856084955332426642661363848728029628701480184015074269423714164743)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 321241256472028097 216950366979165774 115761568811912346 136033986279188946) (.w4 390483770016862626 216993909323533546 120404458299392097 377679317428407418)) (.seq (.w4 209208946041227986 132930588695660682 169945506143348570 92541120195668762) (.w4 37084343217885834 158826406851320546 216958724769385706 376686999650502278))) (.seq (.seq (.w4 125047567143447391 259461085378973158 92539883252950874 260195052639824730) (.w4 87615471034508457 119560140748163794 163478054175053506 216958724963635934)) (.seq (.w4 260165163962402438 87471323585225667 163470357377652538 320786377560232670) (.w4 163469567072347306 347667817656685278 82403687140625430 124767582438102842)))) (.seq (.seq (.seq (.w4 354457820857568742 389502202767413794 216958755036271326 347667238132190034) (.w4 82403687133547542 129130500412090878 11762036497780142 191762664158596254)) (.seq (.w4 27946220504949386 354458168520540958 169951720933102114 492708260555218) (.w4 136027908764402718 158544330570672986 389502919740954646 120544633328804803))) (.seq (.seq (.w4 162347927881190726 354452885649820958 43428976591055642 493661723237294) (.w4 36943601477944350 390480312684190434 216951676688732578 389492174047742802)) (.seq (.w4 119427610943980527 378236004299935046 104500387640976286 311103712154688810) (.seq (.w4 52992966864608338 354034981023452454 375568250652665690 389502202807132366) (.w4 101967903255636826 390660022913149394 2466443057627233 119981056335882278)))))) (.seq (.seq (.seq (.seq (.w4 390626294453440158 367124542460075234 492708066301602 136027908764402718) (.w4 389495837412364706 390487656976554006 111507215800408418 323350875829898522)) (.seq (.w4 72273963879442598 75507382693989478 55806002736728922 361635054779827738) (.w4 218637820674639770 87469450740697810 135323125997701254 169945501650849474))) (.seq (.seq (.w4 77977429158082 136027908764402706 58762739777343906 55250778533894498) (.w4 277043826843782578 131241756261161670 260164708544358438 116327142700685334)) (.seq (.w4 388236248313833294 364134967358073298 123922332826797658 370810921489731058) (.w4 314200031248849729 241154788060627418 354458168439286058 493983555062342)))) (.seq (.seq (.seq (.w4 136027908764402718 389495837412364706 76783795432527894 87480265468348234) (.w4 135462953147738411 314233420382014962 230604389816403073 293653715400852482)) (.seq (.w4 354452885649556874 161507471671503314 81172966606034 37084343256810514) (.w4 36943601468900770 390480312684190434 216951676688732578 314167274919363654))) (.seq (.seq (.w4 370778928223159810 367125234184947762 76778920953588542 162060628952656171) (.w4 49611487331426458 196965634759398422 349667488946661542 56367230316909482)) (.seq (.w4 68470473910715954 332916274672240526 54114666149913770 97463397253194650) (.seq (.w4 370776729273304898 361626151365707910 169945501650848898 92538324171959066) (.w4 354032760532832750 41026526225432578 167977581877723146 158544330570665754))))))) (.seq (.seq (.seq (.seq (.seq (.w4 376685680933940030 260159777935534938 120376774257878874 354458168539159558) (.w4 389960282544082154 36247739430276489 66502129123395294 54961418796473030)) (.seq (.w4 189935898836013626 28077981831202734 375568804881042638 65375387386587330) (.w4 116326155170941650 136034681738176978 189972311377521498 113648135444830305))) (.seq (.seq (.w4 256787124885195958 36247687882023562 136027908868605138 354453894956519842) (.w4 55250550801410482 390061308466760826 73822608938306902 249319284667000654)) (.seq (.w4 242139976144586146 213993144340779686 97462706048149338 216958411171113426) (.w4 361636875644250674 158834172122438882 250164529111608126 361636875889872546)))) (.seq (.seq (.seq (.w4 375568804881046754 389495846257626906 180356837345631459 125046996074301258) (.w4 259461085378975434 375568804881050322 8103901146583586 36943601437316790)) (.seq (.w4 158826406851320546 116326155180511642 56971438022528118 134900351079095541) (.w4 97461348839398362 132085974781856222 163330844170987342 492707996969754))) (.seq (.seq (.w4 136027908764402718 389495837412364706 390487656976554006 296858509162126562) (.w4 68189553004193590 388929734897239798 119421516383718754 376544810455860294)) (.seq (.w4 249328308639573850 50736996276437110 7113485904446386 167977581877723146) (.seq (.w4 389495837451947802 390479586786613270 354033112705467986 323071585898044642) (.w4 334747730576477538 119981421363923558 375568250842453698 353392288797166)))))) (.seq (.seq (.seq (.seq (.w4 136027908764402714 389495837412364706 354452907173152390 73818816595433494) (.w4 334747961431010138 159817852919027402 250869913891048670 354035255887855686)) (.seq (.w4 249327922054899906 50736996276437110 167977581877723146 158544330570665754) (.w4 101976226754931518 376690508605232170 175008550934062275 20899592305839398))) (.seq (.seq (.w4 131663564947924290 260857778803385538 354458168508089938 375568250842458906) (.w4 37084343217888174 242139976144586146 116324381122957990 376685681094627738)) (.seq (.w4 364124805377633114 260895544328390570 261846093729173025 53561156601449754) (.seq (.w4 70027206538366742 39904036639541866 2615319671410426 97463423200857546) (.w4 132085974730868786 163477409929563910 367125586200431834 15136888683170374))))) (.seq (.seq (.seq (.w4 37084343245931014 48204193969275110 212542933237762 204573434859160598) (.w4 242139976144584906 158545627629556390 112241696955902782 40076737365748570)) (.seq (.w4 65375537674657013 259594130652466626 288302267623608830 354449024784073798) (.w4 249317785705065242 50736996276438298 204573434859159782 242139976144584906))) (.seq (.seq (.w4 158545627629556390 112241696955902782 40040659451194202 192571991825393486) (.w4 325037027213411554 219908057260297718 126033678650123186 125611070984753994)) (.seq (.w4 249319284892178122 42714383928197498 50736996276438298 71783970308106) (.seq (.w4 136027908764402706 389495837412364706 40041552993650310 216957655416640554) (.w4 321561892975356370 38783484084424457 204834758 0))))))))
def a5 : List (Nat × Nat) := [(1541,986398281100017695),(2232,179610697965066698232069516946803166960171779547840542),(2770,72543629751596528404758535),(1848,66196068109754928221077550),(404,72845861206501836844384302),(1853,302204308686765697049036183325846929498142),(284,542278189955112416521717497902),(1844,542278189955112416519905558574),(243,19084669904343497596370656083338659744363999695919326022869037),(2284,4442342935739169177070126999486510),(1562,704070186317032396350070326280212897574144189732125099025290567364682062701633565)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 134619189417941097 249319284892575566 242139976144586146 116324381122957990) (.w4 376685681094627738 288024228716255339 288056110041595978 123782415930171721)) (.seq (.w4 260863645584924666 65656291327543774 13307301270333262 493983555846662) (.w4 36943601477944350 242139967554389286 116324381122957990 390477954953449882))) (.seq (.seq (.w4 181622950693772514 376690508605234386 34279884311667635 131803520505677634) (.w4 181631540697959906 354458168450424018 18225910848621126 37084343256810686)) (.seq (.w4 46374129842324898 167977581877460994 158544330570665754 376685680933940030) (.w4 40076737365748570 49892081870508989 376544810135391574 249317785980446554)))) (.seq (.seq (.seq (.w4 37084343256809590 242139976144586146 27659754850816678 389495846020655946) (.w4 288304877893822286 113649058901337470 20899592416334702 92545715798478166)) (.seq (.w4 37084343217888174 242139976144586146 58762739777344166 389495846020655946) (.w4 337746283251435330 388934154417407889 118720753815325394 250161931644374370))) (.seq (.seq (.w4 389918638538040702 260154984576395802 376695349033379662 42714383926500270) (.w4 50736996276438298 71783970308106 136027908764402706 158544330570672986)) (.seq (.w4 61686144794569534 125189734833392178 93953859426782106 117729260672199150) (.seq (.w4 375568250830661454 92546102377390286 493231913769902 136027908764402718) (.w4 389495837412364706 390487656976554006 75050004158422242 174445978843424934)))))) (.seq (.seq (.seq (.seq (.w4 213291067417367690 209913848768957722 323345722001400986 43422443718774050) (.w4 36662118193765294 242139980439684378 116324381122957990 228635989187563930)) (.seq (.w4 135320196784262274 332925989877782466 163469279534322210 389502202500289246) (.w4 55242726296980130 111677063225739154 55804619661968922 132928690421041050))) (.seq (.seq (.w4 125892657962354498 376694704819738646 11059220927777463 122236485256024634) (.w4 127303782277260334 118435894395740874 162624030003894630 293651890059151446)) (.seq (.w4 105063870189211414 56085609300953094 68470881932609074 234267709420144526) (.w4 65375537687889858 135322936973394946 163330844170587842 367125586200431834)))) (.seq (.seq (.seq (.w4 41026109579920666 167977581877723146 158544330570665754 376685680933940030) (.w4 213994789378534234 234304195189868114 220190584452744061 246926614177323178)) (.seq (.w4 135463880665672230 49752319239194106 27234196851983430 112662096942012930) (.w4 158693366137694042 21322285724535926 50736682777903118 36943601460379850))) (.seq (.seq (.w4 242139967554389286 158545627629556390 249324399883261974 354028702111050586) (.w4 30191711184914003 90990933097252214 122232185924159802 11755576808119594)) (.seq (.w4 187401073287698010 36243788256316874 88031374306776002 125893357803997322) (.seq (.w4 169945501848374978 4155181484813082 7108061387751438 167977581877723146) (.w4 216951676728315674 249324399883257478 354028702111050586 117728646653614434))))))) (.seq (.seq (.seq (.seq (.seq (.w4 31422332201929554 222295663976186474 379791715387901410 493231913762934) (.w4 7108791522624542 242139976144585610 15836483018363558 290247476449313542)) (.seq (.w4 336433492154851382 119987958106619974 88032130396135982 112249994740304722) (.w4 18226623581062354 167977581877854222 216951676728315674 260153730759460486))) (.seq (.seq (.w4 116331420811336622 56939131127801678 380203976560511431 56931000741079882) (.w4 112249608413718350 36943601477950382 390480312684190434 389495837412364706)) (.seq (.w4 280526737294563350 382878014372776526 384995317519944302 163336672441215698) (.w4 92538324179821910 493137419901870 7107490147533854 167977581877723146)))) (.seq (.seq (.seq (.w4 158544330570665754 376685680933940030 385728008766434138 198205317983840821) (.w4 289007926403866158 48918026198262054 388235178862513502 353392097044674)) (.seq (.w4 26962724554736666 249324399921539790 242139980439683590 158834172122436262) (.w4 354037038427475178 164177150312360659 54679922384378542 68613642350560826))) (.seq (.seq (.w4 69043525894211470 112382674855594482 65375537799827222 125890325790140822) (.w4 388235823078510342 18233113317025986 167977581877854222 158544330570665754)) (.seq (.w4 376685680933940030 26954757442972506 385701891070297682 135471590220005975) (.seq (.w4 70023611661356182 375561821059876674 43277333972068546 33285234221842446) (.w4 36802859669192906 15834103459414646 181623221582889726 260154984558701246)))))) (.seq (.seq (.seq (.seq (.w4 242139976144586146 158545627629556390 389494549177506734 376690508605237070) (.w4 374574481220737131 388225003771336810 37084343230995374 242139976144586146)) (.seq (.w4 158834172122436262 26963115489692906 21086243113731666 48917708309470765) (.w4 385691729047522646 260154984564206286 249328308618864462 50736996276437510))) (.seq (.seq (.w4 167977581877723146 116324381359935258 202001420845519258 352762450953443418) (.w4 375568791776078626 353392288803282 136027908764402714 158544330570672986)) (.seq (.w4 124634893725936446 260157153699635630 313922644009920346 242139976144586146) (.w4 220580409770840742 36108745961187714 12737994962443970 71513387368458)))) (.seq (.seq (.seq (.w4 158545906901255186 277086188037413218 127861874435499717 277045669633787474) (.w4 367124542470031298 136026332518091894 388228294033478050 390487657037891202)) (.seq (.w4 260157153699635630 90989557602428762 87619744539936282 11755482335219058) (.w4 114493797329603742 177963660218542634 118997139320411466 128001920385755990))) (.seq (.seq (.w4 367125199824822702 492708142976118 136027908764402718 389495837412364706) (.w4 124624835154087502 376694704660225250 326869492211231578 122797395089360810)) (.seq (.w4 54396214279214102 92539883055425358 128845417597180846 376687690867345026) (.seq (.w4 260165094945137578 352060807259994 136027908764402714 216958724769386914) (.w4 326909917568634090 117591877462993321 344828186 0))))))))
def a6 : List (Nat × Nat) := [(2046,7708058451194307298310210720210973),(2698,128717099420437670357209881402989540686563427953491975),(2735,940872212736792089358303191085),(1848,986398281302376494),(2230,2596462903820493564871539656335367),(1968,1940382633758473183207228752364487963758952455),(404,986398281100165166),(2322,596753295003649521789524459566),(2630,202714057292522291820070242201137646394993134316611569922515624476932966006489703128396335571825948966920)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 159386951811410197 53138261220068770 128433173769162322 336303431966336074) (.w4 92541119958297010 354032760532832750 50736996276438222 167977581877723146)) (.seq (.w4 158544330570665754 58629011687287614 124626020567156546 56939131116920034) (.w4 43323457608813698 128987529443742713 48918026206127402 336303431887552962))) (.seq (.seq (.w4 354032760532838834 37084343230988666 36943601477944058 158826406851320546) (.w4 128857057058950378 376690508391188098 388226099241626458 240275399100931298)) (.seq (.w4 365006084207874794 55241141416434862 68189389788743218 173743687395649926) (.w4 58619987993103922 112663888094890706 34273515035370978 45951908787062054)))) (.seq (.seq (.seq (.w4 69033483954881726 43280701390130594 50737602227932750 493137441914890) (.w4 136027908764402718 390483770124079522 124633850291621098 288065271368457442)) (.seq (.w4 288020762673490325 354026472780014022 37084343230995374 242139976144586146) (.w4 158834172122436262 216958724769385706 388226099241619022 128960528372276450))) (.seq (.seq (.w4 128427835371364354 252424176713272902 321236948585349190 128848973837436498) (.w4 4153304444247266 37085455611002890 249320611863796450 116330351330536282)) (.seq (.w4 367118576803457818 376695349066016086 338406801930890075 251854874458791638) (.seq (.w4 186691755118888282 18788457135415914 39625160318853546 125893821563870938) (.w4 118433991749209358 197250477076326754 55522616437966742 354036209402709526)))))) (.seq (.seq (.seq (.seq (.w4 158545627610680554 389501262189629854 112672275921709490 134908378156043538) (.w4 388228418297076066 38637836458108762 115343178651467850 204567314560648766)) (.seq (.w4 81841823808562422 125893568139296970 31173965703876234 249036113181213550) (.w4 167974339368526442 136024550236295818 354025626903579766 158825788327924258))) (.seq (.seq (.w4 375569874311385498 93945866322258778 77623702127978962 354459212213194434) (.w4 377810258069721999 354030527341599578 390488047911767274 168534201306485647)) (.seq (.w4 49199333848457598 225676176919298914 55522616437970406 116330351052391958) (.w4 336297075657215194 77620317918931378 354026477318898098 379502783356316478)))) (.seq (.seq (.seq (.w4 375568804678019874 388235857215950058 15273610589442466 366665897129879374) (.w4 69886876968224558 39618215122112034 30477279319626646 52428861312799486)) (.seq (.w4 225678010854081070 62707757324899882 61294356665669094 54959675206867806) (.w4 54818933483046442 176142521168889382 354029208680073374 388227894347108902))) (.seq (.seq (.w4 336297071148339618 390479651452562238 228639545400691986 159251818000918362) (.w4 248905116784460250 158831509145060454 161497597286617498 52991274321641914)) (.seq (.w4 262239994707903846 301680330411933702 262300977983852962 124484294949414497) (.seq (.w4 125048997288938974 67740468281681754 345723772943533870 199500838013440766) (.w4 179232685395088638 115476051941065262 166990156265759394 246927524981185822))))))) (.seq (.seq (.seq (.seq (.seq (.w4 180924735034032922 277604697971557782 118291476063126766 388227894347108898) (.w4 375568250648334746 376686754583350402 15552822085753186 111958344927618894)) (.seq (.w4 74529723590052754 367124795819755050 176134141713910962 66078678617402174) (.w4 304069457800400062 164317861883611522 151507795460298670 151226775738712634))) (.seq (.seq (.w4 150100901600628698 149115764950896626 148271365789650954 147708454490279978) (.w4 146864656624717890 166567303698387018 145878918679695454 144753035951804530)) (.seq (.w4 143908636790558854 143064246219378850 142219851353231554 141656931463925978) (.w4 140953261201363186 300971806935683330 140108866335215890 139545937856106786)))) (.seq (.seq (.seq (.w4 138988223467295034 269305949363310918 155871361949962586 138138623113498722) (.w4 171071629343787670 178528899278639466 77622744410559258 147145079321203054)) (.seq (.w4 163330693656154662 336297277317391966 93945866580994482 43562953817790818) (.w4 388233379241726862 61303062842649042 55523887748286834 54960903412319782))) (.seq (.seq (.w4 56087095376414230 6273702898927158 115478628999669659 172094084905501162) (.w4 245944960686425437 320399202417315418 172055047710117242 43569713918972486)) (.seq (.w4 57634597851824570 302235463544801482 362330353892132934 161503764859660482) (.seq (.w4 2192926657285354 356702928897641434 158831509396980698 354037068707333190) (.w4 78752624790841178 200201098167781722 59321167134927018 280565433689376410)))))) (.seq (.seq (.seq (.seq (.w4 123366186097122930 126456685677717402 114492311258860506 205128048439922322) (.w4 137434948505635658 168538281361215286 245661449897051098 163477663237480830)) (.seq (.w4 295481889520947746 375568250654370586 93945866372321054 153475560673974626) (.w4 67213646327910894 104218951337314674 54818928988063514 62700258364033226))) (.seq (.seq (.w4 302238070589031970 362330353892132934 354025626658220226 113508201169093702) (.w4 390488047911772586 112810131586453315 10345346060721890 277752238697287062)) (.seq (.w4 30751753431485990 117590314034332186 77622744390896730 354458168536272582) (.w4 336297277266924066 93945866323831218 55381896129489362 303220591602501850)))) (.seq (.seq (.seq (.w4 19919459534573986 167977581877854222 207283022444956906 129270902853142881) (.w4 162059610951976330 126458326373958506 77479245328613914 205128048348564662)) (.seq (.w4 50314260017908554 5701111710942554 332071235498344462 166849397170313954) (.w4 158544330752855874 165167290527453598 93945866567099734 15556420978813394))) (.seq (.seq (.w4 302236936745592654 362330353892132934 176134141456754882 389495846176361582) (.w4 101686895282596698 336303045513778662 117738404838976318 55524119630513690)) (.seq (.w4 218639533274400294 325848795450904262 198653028827072758 58196950841625062) (.seq (.w4 205128241616457362 137436481808960330 354450781114273062 388233379070284326) (.w4 104311250 0 0 0))))))))
def a7 : List (Nat × Nat) := [(2774,120409946423342),(1251,72845861206500185765544000),(1863,318525565662106498378676576336308339032070),(342,7849926414759171775268520364851264),(1472,563549807052300537401934120065402596179998),(795,115353636767095827499107306798561092764061502071328067653255090040340623130682)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 114361095952600173 68331231099038554 55381896134068294 362330371072527274) (.w4 247633939639733359 135038571522493710 309139151158190010 104219527060328094)) (.seq (.w4 55381874609292826 158544313351219258 165166646368739534 114360670771684694) (.w4 228639545400691986 390476636199790426 22597241461516110 2609315085097430))) (.seq (.seq (.w4 354451159052648730 43570169180531482 389492173713909582 61575681340118179) (.w4 131100859668174606 18789032397177402 85642199892043598 18834456066590678)) (.seq (.w4 61575810156137365 70580423974915342 367125586317346394 390487622875288150) (.w4 376685655049571602 493189102899850 136027908764402718 389495837412364706)))) (.seq (.seq (.seq (.w4 18834456066590878 91833373725365309 230461526372060566 118439472179910290) (.w4 124347242492395594 132226931273695766 375568250648340314 112671563212202190)) (.seq (.w4 376685655002647150 352090728759814 207382064278995994 354037068359077042) (.w4 242139980439683638 158825672382157478 18835525537172714 129270902853142877))) (.seq (.seq (.w4 162059610951976330 126458326373958506 77479601781670426 103940083530009782) (.w4 65655724143610222 131240544803687386 18800311047364390 336297071362254682)) (.seq (.w4 93945866323831218 354037068359075030 376685655048263330 36662118019830410) (.seq (.w4 50736996276437558 167977581877723146 116324381100543770 389496374210793882) (.w4 68049897991078423 126456608596887818 125190001063956058 207633381383022426)))))) (.seq (.seq (.seq (.seq (.w4 122656477115655414 81842660303015322 91560394221096402 61574517370979866) (.w4 57915222428161598 122514957992756951 90812744635320022 97462843447380262)) (.seq (.w4 61576467354160646 115476052048291286 219348191128781370 48632402460087318) (.w4 376687420345755482 390476636377656090 353392212125518 136027908764402714))) (.seq (.seq (.w4 158544330570665070 18800341181465670 124342428003770387 111256414129557266) (.w4 54959855549753130 207240012612175758 336304076422455314 43561845736942002)) (.seq (.w4 36662118193763214 352060634240694 136027908764402714 116331420595327394) (.w4 197214649470880886 207240012558175254 354453607268156898 376695349066016086)))) (.seq (.seq (.seq (.w4 204597697238732050 91843071768077785 131240544804341282 97331829716225510) (.w4 388235822765905590 354454341684759826 376687304283458118 388095231414665751)) (.seq (.w4 37084343232561686 111960823228996322 158545627853688042 228639966326500158) (.w4 78463715031623514 13443949984026230 255799978017489262 114492328621572642))) (.seq (.seq (.w4 8660803913452690 51585892377103630 31174562872886722 336303045410358754) (.w4 176134296056572338 81864331959286 301671276590603014 19633161275644762)) (.seq (.w4 246501717345633226 104218706582507934 55381896101831054 249319950624303162) (.seq (.w4 303222382661012590 78086038414627234 84234880844108573 106752488092013522) (.w4 306213595470040498 356420204243920273 55381896117423654 362330371072526346))))))) (.seq (.seq (.seq (.seq (.seq (.w4 364302512926923879 60595294946268346 132226665119418326 306176774777411270) (.w4 258890129581474586 78046696196345126 336295761365770666 169951063842824398)) (.seq (.w4 93945866322258354 301671276629141970 19643683763723098 158545623437475846) (.w4 104218706491935266 54960422368511554 55523213622838806 114360413048342054))) (.seq (.seq (.w4 116322951004367706 78086008151147590 126458291925359657 115478560528728410) (.w4 123358515412281526 390479694204708686 158829774230195330 243405488295969122)) (.seq (.w4 55381896096057038 362330345301935862 176134141458586542 376685663642790718) (.w4 12501269083260742 126459666623171961 113364903895177710 354451184918528354)))) (.seq (.seq (.seq (.w4 2182760509680082 158829774230192566 13159193861630810 61298604324749818) (.w4 249327518066345514 176134141458582638 79552246543887166 338368479043585758)) (.seq (.w4 114078611393421686 70581699404966002 124767303178849690 218639525901179374) (.w4 367124284814862170 375568250654626526 43561690873801170 246370179642753086))) (.seq (.seq (.w4 13169759515120034 243405488304882170 55523024419883554 54960422354224678) (.w4 55944863233148438 116331420679874618 64679637281310395 69882320007925334)) (.seq (.w4 171068266195783334 199642146894842970 354026769024616606 388233379064260442) (.seq (.w4 165160629099898462 117738370442662494 71904545802862 104217783068072710) (.w4 62700241183639446 249327518066083362 176134141458582638 12421933477210942)))))) (.seq (.seq (.seq (.seq (.w4 207237422820560166 295489173749827258 104227313900137242 362330353892132758) (.w4 116331420551945134 31178707636095147 135046873694276878 309139151158190010)) (.seq (.w4 104218491973209758 15412354901935642 301670812783674902 249323979191298106) (.w4 115760134292442222 295483199525294498 336297268911090458 390479651452562238))) (.seq (.seq (.w4 228639545400691986 167979397645051738 36672640759431362 334185024375325430) (.w4 133070265304551102 342318955579771502 197247384584783450 219059668315351842)) (.seq (.w4 53833560552187962 50319443896765734 344877217378796838 158545627864434030) (.seq (.w4 375568250842452382 15273532957854898 30611578416212826 389494592124556174) (.w4 116331029713456238 178079939032459098 6826049662685878 254251478976500718))))) (.seq (.seq (.seq (.w4 30622234434149214 116330351029068202 158545627853688026 176136559779582366) (.w4 390486965536358834 44414259199650571 104219268167730658 55383695733229098)) (.seq (.w4 228357632462619846 168538281360564606 43136596604687014 50876604188394514) (.w4 158833858718664086 15271346888577434 274404410457785094 350368053984823173))) (.seq (.seq (.w4 54959984305833922 334193022540647934 46374520913991762 351845885347234) (.w4 37085455644688398 136024550030908130 118432239320901690 116321026792693366)) (.seq (.w4 158686356549209306 165166646368739534 117730399019935062 354454341948082798) (.seq (.w4 27244620397741270 176134141679963246 135717955068832574 46235368162528346) (.w4 104217624209724370 311269870 0 0))))))))
def a8 : List (Nat × Nat) := [(86,8843734760268907157834427849187380),(795,72845861206500185765052474),(2450,85405434332465874808765455864003026948),(1265,2609360072441836636453591005401776050456092714),(1949,103678890810232717536111864914062787230498533855974505788446466093),(2754,596753295003649521790195867712),(2374,558195107776779372292686946700156056323390249887675905276029007176308509915335576338200608780)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 55524553682387433 2181832665531798 301670808488707418 246368401849390686) (.w4 354448539457493934 158834103384083690 93953734910611870 15281903849122258)) (.seq (.w4 354028568629685082 253268656405320590 362301209280326178 135049476436985178) (.w4 228631642924198322 388551838016152110 388517383781425769 176142224506954154))) (.seq (.seq (.w4 116330338220179890 389495846244781274 130924466626432178 314339265655019538) (.w4 55522925642844882 112523652884135998 27664122775801290 380483802146741154)) (.seq (.w4 44414327932528698 29636878869142298 115760134292833782 158545627864443346) (.w4 20199319581823390 390476636398486738 101689833139578702 55530738234362770)))) (.seq (.seq (.seq (.w4 40745192964562222 81426139513338 261705510963583814 29493757327517030) (.w4 388227894347114330 375569874311385506 111957288420977106 363145892257933134)) (.seq (.w4 302521293624248566 109143835827837386 55242060550834246 362330353891739178) (.w4 65516021790609958 69033424174881227 92540840855013970 58196950836910538))) (.seq (.seq (.w4 125893830207802066 388235823078510250 390479651465537730 127408675104557678) (.w4 131101916075590014 222014910553990906 19634436738590902 239887055344831646)) (.seq (.w4 2189834402071054 388227894391021950 27655532896129442 68329921090620526) (.seq (.w4 55241377638975018 376685663642781214 15559479072327494 389501803054050138) (.w4 49856838621794798 19634415282229758 240741607807320066 158545876766757542)))))) (.seq (.seq (.seq (.seq (.w4 13480543091495326 362339480663690925 198651808810467710 116749196361932046) (.w4 111967476017332666 376695735613074266 337841751809884703 232290963412028918)) (.seq (.w4 362330353892132726 222024844826937071 109847514595790502 280563350727496262) (.w4 112520203998792522 11893874911675778 239887072629817670 34700194245706254))) (.seq (.seq (.w4 68328461046841406 55381896119126930 115760134292842554 367125586317349282) (.w4 114360670722134614 20207325146451218 261707421978919698 354026477318898106)) (.seq (.w4 116745163464577518 162060739345886014 19632890568836514 240738863323218970) (.w4 136027878629905062 158834103384605054 38492547132756378 390476636279477774)))) (.seq (.seq (.seq (.w4 244114102357001426 54406925680053358 15558942327772686 389501803164009682) (.w4 261740106748472154 13477253067644957 13448189208237581 19634479757333946)) (.seq (.w4 301670808437326330 246368401748990814 116330338224643342 158545627853688026) (.w4 117738825758740894 70730643734498414 383165407812717862 115760134292840874))) (.seq (.seq (.w4 367118576803457818 376686754580212542 111957576406991422 53417432963984218) (.w4 188521750576175122 88605439578941178 58196951057106886 132085085823372794)) (.seq (.w4 163478054175051514 93947112119405802 29625716136421842 68331072163087598) (.seq (.w4 55241377638975018 390487841942865438 227548138651454574 275219101342965021) (.w4 116330351028405486 389502202796379354 390476636140012094 389361318066497358))))))) (.seq (.seq (.seq (.seq (.seq (.w4 134900913460809494 388235857457915738 344321370573610254 50039712736550034) (.w4 46665431721775614 13581762706736554 281967560068105122 301671349620244542)) (.seq (.w4 303230612002513662 158686356549206854 161496884323224754 19528170484860114) (.w4 354454178676412061 358994135264864690 2190036386123537 131108161221235950))) (.seq (.seq (.w4 88596024953872014 126034456051517262 62709505502156746 55522625023051670) (.w4 163477650169595422 161496884303040930 19497684818264506 158547723683834682)) (.seq (.w4 388236248313826414 354458168521460954 226342593932893454 18227053228662318) (.w4 19632894658282010 242138855192331290 166990134658669242 388227911465242394)))) (.seq (.seq (.seq (.w4 114361095758352802 27666832863068734 111967476188785466 117589124500587919) (.w4 81323285745406 315185756274239546 29493757674332894 158686365341001562)) (.seq (.w4 390476777857158322 261709122790560238 376687420556382618 227514031979171050) (.w4 50035791429576526 70022653906952927 68329964065719926 126034456070392574))) (.seq (.seq (.w4 55522625056610250 362330353891747802 50033824317772326 181628671899798638) (.w4 376691874404836062 131669354377814751 19914932384900418 167977581877854222)) (.seq (.w4 136024550029988498 227503676897567454 158825805729563066 389501262189629850) (.seq (.w4 20199319590742450 261713276313209966 173181067963046211 253688151222717734) (.w4 104222082324562762 17804892203982482 301670808437327398 254531270663281654)))))) (.seq (.seq (.seq (.seq (.w4 227509758690401030 158825788327927054 388233379059798426 389501262001547458) (.w4 376686754583357874 390486965536358974 118442053543697679 58201993247395466)) (.seq (.w4 125893473733118794 354459113661606506 104227571560557338 362330353892132758) (.w4 18507003388560302 34695941966996842 17803294463040370 158686661578529118))) (.seq (.seq (.w4 43425020613166546 376687420429898402 275221364743275262 111957288422802222) (.w4 354037038427745114 118437594382179598 38779605628161294 247217052944631146)) (.seq (.w4 1619746024138090 70753174619602 228494817816805382 367118580990936026) (.seq (.w4 117730347480327510 26951695131675246 167834598089104374 376687420474596394) (.w4 362330353892133778 261702233878892314 354028568623123690 12643076049808218))))) (.seq (.seq (.seq (.w4 168541579780233549 20202802607624642 7530136404008627 377532102827906750) (.w4 125898120842513698 1764087099106666 275359869013918458 17804436923678730)) (.seq (.w4 71642209255798 12603433597344474 362328730579047074 26959627955282302) (.w4 261704875041686318 354028568711987774 376687420301977434 158686356549217050))) (.seq (.seq (.w4 112003773108267202 55391576940414869 250592940271668730 376694704787885830) (.w4 112672276177955610 54964840982744174 58205609469348102 130819328750325354)) (.seq (.w4 31177135496823578 131807351719789422 250725371244515002 262264311853159078) (.seq (.w4 250584272739572602 116330995576014062 367125586392976602 390476636140022590) (.w4 107736227975374670 243763090 0 0))))))))
def a9 : List (Nat × Nat) := [(1799,2576118586635485341631645510639647),(1734,4442342931204590346180821021892666),(1650,347127563538857961540369894658892765413434),(95,7748194942241065233418990037360646),(138,1544884222566412918738407298966586001046297381028646723615),(1964,2158011162132929585713952883549436407854472481642364903435),(795,1085487920142712977),(1780,4442342931204590346180821021884474),(1859,3400067)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136034157960046649 135328937202486778 376687437703620430 390488047911775002) (.w4 295736023805529218 71882732405242 245667420138576634 376687420301974830)) (.seq (.w4 161501110611028762 40885415055262930 2603946574282758 354035968948372254) (.w4 390488047911772586 113224247840382255 170791605850017414 118432239468482306))) (.seq (.seq (.w4 9219347187834158 9922072630460422 97323755115053854 131804791850211386) (.w4 113514038165835450 116324518765340494 345585749888666842 375568250654364382)) (.seq (.w4 85079374536583634 105626815847795366 74529723577468442 367124795819755050) (.w4 262874360368933694 132649105215393265 241153753149773555 68300699318950802)))) (.seq (.seq (.seq (.w4 262828949765686826 111968167796746298 390487536901757906 243029262116137790) (.w4 113511095821336825 84797659100381439 130822008817256710 293934206545757034)) (.seq (.w4 375561507428041498 354037068583603874 9364139109984090 242139976144584906) (.w4 389495837412364966 113364349940834467 231305504778920151 84936949297780658))) (.seq (.seq (.w4 55241167191869298 57217041153591846 295763613577185238 30751753360313882) (.w4 49614910467146266 114361057108100490 57914651146257618 13304797373737426)) (.seq (.w4 37084343232561670 36943601438229922 293935082867202786 112242993960650570) (.seq (.w4 131803335856298746 256638858255994634 354028702111050586 293968845795829594) (.w4 317856328287722189 247352477425533802 293933858695220994 165160629099898462)))))) (.seq (.seq (.seq (.seq (.w4 87754752814294358 97323995534003898 390487536901754634 250593914996074318) (.w4 23437896535452114 22167277550110010 167977581877985298 116324381222571802)) (.seq (.w4 220579800100573594 18905418574801282 186971606667955382 230147711372954802) (.w4 115902521066720550 109286119357356158 54959701109180106 68048669481436706))) (.seq (.seq (.w4 206676835181594514 41025366585057442 492591946727990 242139980473631762) (.w4 65659134452241062 242986097713153646 131804791832513230 372744412821655226)) (.seq (.w4 116330995576019922 158545627864443346 15554909214681918 250621845393845082) (.w4 135319161888253521 10776698163634558 158834103606379334 15556421044742974)))) (.seq (.seq (.seq (.w4 345205791280005694 215259678607738773 89161350074673210 135885887086602974) (.w4 354458168539156138 158834103627091178 111968588736172446 95640570316630751)) (.seq (.w4 55523866240027322 362335752665895670 97323231038738978 162060739549693766) (.w4 19632890380617122 240738863323218970 136027878629905062 131804791867775434))) (.seq (.seq (.w4 27656576502537342 20203279521229534 375568804660059090 158834103627091178) (.w4 111960161989497242 390476636398486738 118431190463653710 93806679278036118)) (.seq (.w4 134619558926552514 322367616243273478 376687420301968198 389502202593487642) (.seq (.w4 213991967522491570 375561404652788690 135856699694982990 274800264973847014) (.w4 125893800291274522 116330338241941162 389495846255536594 213994879723572402))))))) (.seq (.seq (.seq (.seq (.seq (.w4 375561404652788690 89167516815172554 134619429965729546 111968167816406874) (.w4 125995832677047250 390479651228556930 111967489061096662 47928649458756018)) (.seq (.w4 158686356611998466 226271540883164374 112804835791274197 78470184388462930) (.w4 46236063939496202 124912683617819922 115764034080939650 336297277317391966))) (.seq (.seq (.w4 85087307359915222 54818928973384734 55381896101831054 34129294387128378) (.w4 18366261565523294 29065815664299294 175856368681556254 44122592068840218)) (.seq (.w4 114359047194608918 71685352391210 775479999922682 212405716582926) (.w4 281968401921416014 383158428389670974 390486965794836974 111967489095178178)))) (.seq (.seq (.seq (.w4 338125832940136882 226239036850118966 175852881270736258 215540058552468710) (.w4 45811368914650414 211108380738746 281975063391830542 376683954187345554)) (.seq (.w4 43422443739097882 390476777784159038 354036845032055754 111967489095178178) (.w4 29625835278805426 215548669912096398 389502202593479914 354455011811459646))) (.seq (.seq (.w4 390486965781859438 117592915894053514 70016915663290934 115476241006790474) (.w4 242142956974312946 167271631187287694 92539049733460618 322364760090023918)) (.seq (.w4 15559139851829822 116330995576022862 367118576803457490 111968588479933246) (.seq (.w4 29626875803245523 125893203348360982 372749210361469458 388235178629336746) (.w4 15410821783948398 354029999057871230 52432142558364154 158545623437475846)))))) (.seq (.seq (.seq (.seq (.w4 55381896101831054 390479651444697146 116331420681051054 121952536217037155) (.w4 85639077454356930 123928182776596282 39619220231357302 52424995962167678)) (.seq (.w4 158545623437475846 79729477274634610 56086305079756314 116327142997689910) (.w4 316281150233452970 135466492004205342 131806965207867422 275359426689568442))) (.seq (.seq (.w4 68330325063182690 2181974434580850 362337870033258022 250590706780674822) (.w4 115760134292842318 169951720933101986 375569874311385694 111968588479932882)) (.seq (.w4 211361776841432019 124210490957698845 132930704607619418 163326957256252750) (.seq (.w4 43422357880900826 211321180667979834 136031988759856090 20478651136285586) (.w4 250593902111166214 388236248098089818 366664398173448026 64674719374057642))))) (.seq (.seq (.seq (.w4 324613746682306934 93811854712966934 213995467878115998 125892657652899150) (.w4 73256072508020598 61294197751875762 55522616393139746 55381874609686046)) (.seq (.w4 301681863684981722 20484883066588954 163477409929563910 165160289817136362) (.w4 375569874311385694 111968588479932882 83256550783163346 219067098415827090))) (.seq (.seq (.w4 53836214841972798 380203843186396454 388235178539166398 367124284814856602) (.w4 375568250654364382 15273434239543762 27244590359194458 250591153273382734)) (.seq (.w4 72411110699764666 17814349722355258 315153085562029350 213999114216480398) (.seq (.w4 218358346309144986 70912351083646 354448290224219722 376687420301978034) (.w4 111968588521083298 315228675906277870 0 0))))))))
def a10 : List (Nat × Nat) := [(1867,2676387544411286329862541637032782653188161567),(1468,563547480903307913799156475352652322390046),(1823,37783101264016467114188845),(63,389329885012021599988393975638369025245194),(2656,2158011159208365035650555630091196329472079607508741881872),(2452,4868320583066245040939051751260191),(1650,23295492557397798381627712006174690094806694182970),(1607,278396335207726515836730189895343121151449935292784685),(1780,986398281100828730),(1501,22931414175579159732512019754713702404),(1875,8080574718777989496939),(1551,85740378284854194822564012977585741921),(2239,2442203853713983185246386886299650315373617183)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 48917081219080957 191166313445006670 226693375583388178 384987964215723433) (.w4 69043104792780434 34698218509241794 43146174312685950 218354215332283126)) (.seq (.w4 116324518601101066 158686356549209306 354025618324531394 263954652061969242) (.w4 125609984663559122 376694704751709294 366700723856250943 64674719417177210))) (.seq (.seq (.w4 93803673037383786 218360743806438614 354451197771974262 336297277312930342) (.w4 114360705118448446 99010693620509530 55381896105363350 72411110699763746)) (.seq (.w4 55241377639499322 218399016472086046 271702927564676641 20484883066592510) (.w4 354456983205519814 388235857215950058 390476627552309666 354025983396742354)))) (.seq (.seq (.seq (.w4 315224436978943342 130818177730944233 298293911984996962 97323488941638494) (.w4 115757050529648394 132652059974248914 367121389985008934 49762305037900650)) (.seq (.w4 19925841691608134 166996946354896910 375561404652786322 353392102157082) (.w4 250591153253188634 46377845318419666 167977581877460994 116324381289811738))) (.seq (.seq (.w4 90389471523967386 125610340890649846 127017939107775226 53836214841972818) (.w4 38503305965669670 46384489502412474 70924960990626 36665085686906890)) (.seq (.w4 242142982655902746 167271631307217878 48915895909421706 354448689666130694) (.seq (.w4 115760134114847154 158545627864443346 111968558650560926 390486965665464754) (.w4 337143291444763983 30338182253969702 123884383785389234 58197084233079190)))))) (.seq (.seq (.seq (.seq (.w4 56228348193476082 201476870994988810 132648576849085510 233554388238145474) (.w4 135320424371396242 388227894390892378 114360705118446934 390483808645352558)) (.seq (.w4 158829774230192190 17803693863675726 13722186661691394 158689040756048430) (.w4 54818928967356826 362330371072526346 116331420693502894 30338182587384199))) (.seq (.seq (.w4 125891459649667935 36103312751133534 213995407706627782 175289364258164170) (.w4 13728263832797674 211172821107986 246512768528613378 263960768174430982)) (.seq (.w4 354028568837685682 116324518785001306 158834103627091162 390488047911637402) (.w4 28218263947218031 288582767507348302 3874337532215302 305056149155027250)))) (.seq (.seq (.seq (.w4 238057785856827774 161507763475524018 158831509130511570 20348453391634090) (.w4 354450781430943070 362300406436932442 213156085477082474 120401542122114810)) (.seq (.w4 388227911748757326 113508201368726334 44404294875519283 242562605224723239) (.w4 20336891371135454 120515784821641626 109142787939576642 301681863734527530))) (.seq (.seq (.w4 115768045622595354 111967875556780498 354037068359075026 242608132085843014) (.w4 12881120368069945 275215785752331114 225674566286641302 55101318800681018)) (.seq (.w4 109004502644885018 120553549492718014 492587670247174 242142493029630998) (.seq (.w4 167271631175494190 116330351226720902 389501261995512218 111960161998416306) (.w4 113515588712464826 54403141966535407 242561905168941362 115767401377104966))))))) (.seq (.seq (.seq (.seq (.seq (.w4 158831509266442706 242603171550931774 48625753791337245 97329393180050670) (.w4 131660541024472830 354454341883989330 111961510618139882 158831509445738938)) (.seq (.w4 97362083568233278 361343507804528665 27655816302762830 55524269993951806) (.w4 362328730499745318 354451515789744966 158552276220054762 15552817611082862))) (.seq (.seq (.w4 158831509221746510 226981310343490366 308990841510111289 97323991265381402) (.w4 254389321684162914 19914640224229126 37085455611002890 167130571499313890)) (.seq (.w4 354456618155841842 158833751196765418 15554982486938010 227896581798964058) (.w4 124204301695657758 87619856317617750 245658611271411030 158682138777167114)))) (.seq (.seq (.seq (.w4 116324462748303430 68331231370611930 322933224476182058 354450781430943070) (.w4 352382290823555902 135889254217097837 352340358948396478 55521997935026574)) (.seq (.w4 362338845042352510 20345807990227974 120404952232034374 388235857216481114) (.w4 367118581098156450 43422443736861874 354037068359084862 58620486382429983))) (.seq (.seq (.w4 81286669220124910 204987774705535158 291259867952516418 180924735094719258) (.w4 3731078919816046 166990155977138794 44404294657710970 115760134312503130)) (.seq (.w4 114360413072468434 354037068359076974 247533944295064646 352906684703903181) (.seq (.w4 132226716471985158 375568804663594694 43420932167772626 136030335523554374) (.w4 389495846174916670 113229542621685582 70589936508550 285205596253388814)))))) (.seq (.seq (.seq (.seq (.w4 302797812371364618 109147443762889282 2182489830524458 354451515789748282) (.w4 390481008663268586 354026477105646702 180965112302994502 388618956398730117)) (.seq (.w4 310820841461716394 109425083056457246 120544633404066842 247912734423848642) (.w4 375568804881044502 111968588734998994 389501751509847286 112526830137482106))) (.seq (.seq (.w4 113645871950403158 275354586260244010 301681863684981722 158825788327923482) (.w4 38492177699508718 239923893304361534 221029773948683657 212233679732746)) (.seq (.w4 167271631177980642 120544379861537418 54405839055820482 38499255933666066) (.seq (.w4 116330995576022814 114354047930935762 15563378825694318 329512398466001754) (.w4 383583638843099058 29636921718676386 158552276220577006 20196304279382210))))) (.seq (.seq (.seq (.w4 388228036254705486 389495846224071790 310689062095792986 93668394195554070) (.w4 375568804668575482 114358467452283346 275220161308502874 53164941315999206)) (.seq (.w4 114349795796779941 239289501931211990 115617360690093198 221031702414269583) (.w4 203721656999807266 165166259585879694 114360670722134622 376687304566055326))) (.seq (.seq (.w4 73265779438457250 103761224823146010 189087303230098250 29070140508407294) (.w4 175151341268173346 38773519741288658 4857000317357206 104218500496425198)) (.seq (.w4 302796725524562478 18506986212886042 55381874894111242 281975961262824270) (.seq (.w4 301681863684981722 158545627654983450 165167290527453598 161499684883998038) (.w4 27658444946605266 303360272709518822 4898030202988318 0))))))))
def a11 : List (Nat × Nat) := [(48,3367812744563755272550271539152179217395924996),(215,86401888724939513179335087068444614660),(795,120409946423441),(201,318525399467997636285396019412464876994566),(2167,277694339702150340041962579168787343482891),(345,21104029999232368278432841479865229326),(1723,596753295003649503648253689887),(1761,264948488252744746161307525127),(2503,596753295003649500898803531806),(1768,596753295003649510245323767838),(377,2609360072441836619118803641031598319759384618),(136,389139427093162228248883257770018029779432723464658950),(1827,156341615562079927814465696717690146322280005721575917904109674500),(34,99153401655672315764964795371316249564015838277761403461510184966)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 390486965446574217 376687420556388546 288969397545798890 226376325293739070) (.w4 37084343230999242 53128550186949346 303360272709518098 116330351226726174)) (.seq (.w4 367118577006349530 15554909216254782 262799478911085402 389501803335066586) (.w4 52284519485123418 29491412275108830 354448848655554498 376687420301978034))) (.seq (.seq (.w4 15554982271979930 158831496560836678 84206737253280574 228490570359049422) (.w4 243550357584152646 55389407956633130 132656140478908858 353894269305685062)) (.seq (.w4 158833751196765418 114360412858683802 389491074199782610 345162523510777678) (.w4 390482451783028486 242565083521551702 78604534349670234 87196097760141770)))) (.seq (.seq (.seq (.w4 55524398831568966 362329722531813946 242143974885499262 106752105779364882) (.w4 53135310435189242 353890945074922258 302807239720765254 206114181430181958)) (.seq (.w4 375568804777233750 388235857215950058 114360412858552738 15563378825694318) (.w4 278702815095237466 278770627212804674 73678289490356413 104505636105553482))) (.seq (.seq (.w4 118855169210784358 53835738100602962 380214073721294118 70912100730262) (.w4 48907451971741258 120404600038032134 354455093576539890 388227894347108898)) (.seq (.w4 165160285308260770 376695349016466014 43422443736861874 354037068359084862) (.seq (.w4 44410191903238891 67769247541560694 114351320451061074 50595244147445242) (.w4 132927380491803470 55524119643096438 333620189735362942 36242877632030778)))))) (.seq (.seq (.seq (.seq (.w4 20345808049611738 354451038884659270 158545627864435946 376695349016465822) (.w4 43422443736869722 49234733042706254 365567415196262341 56649087545976890)) (.seq (.w4 104499270964020766 225680579244919694 354458168519754298 375569874311385634) (.w4 101686252346870962 262725075871410642 69176098333990225 389501816228220062))) (.seq (.seq (.w4 266177835536165722 109148014846874186 110411662825686934 120261826978679875) (.w4 109282670627194274 29908427854384446 167978591224535778 362332814911283142)) (.seq (.w4 264097266352326182 97463813882191146 158828511341120838 111968133420093850) (.w4 15556928104367314 115767787958118222 38502520048658898 178150362433652086)))) (.seq (.seq (.seq (.w4 36247469063217533 43422362030511770 115904663060317254 384989059657178742) (.w4 243551658898817838 354458168458937414 388233379019820266 389501262001547458)) (.seq (.w4 161508184625326514 135285412955101934 354026653160774410 390488048125421402) (.w4 382279705135877230 134904478436763942 354458168539155806 388235857215950058))) (.seq (.seq (.w4 49195154660600638 203576779070020515 228637307746985546 158825805729572686) (.w4 390479651465531802 225115356390591598 124344429327223466 388229346055098110)) (.seq (.w4 376694704627321498 114068088818670347 115903809447985246 308429820145637010) (.seq (.w4 113226898053863626 302805045088690010 295488619805878302 115619362221140762) (.w4 376687420535539174 158689362910717786 54818928913620814 245938767361671210))))))) (.seq (.seq (.seq (.seq (.seq (.w4 2182262186119662 78323592785240446 55381896086099522 136026199491684410) (.w4 20199379396140686 49195347875407434 158834172325468910 225117838561880894)) (.seq (.w4 113227091165121194 306324311138438642 43142158363198302 67203909536514806) (.w4 55522616382914562 55381874557780474 2182490008000862 275216309845698618))) (.seq (.seq (.w4 115616463038383590 248895079278126666 354454766906312054 115760134114847154) (.w4 367118585607039442 389492324171189358 242607049906389434 69178628220192605)) (.seq (.w4 236231664636857550 302803902475214294 36102840230678010 43429363155016830) (.w4 34691857470652858 200483148532490622 302237173239318118 362330353892132934)))) (.seq (.seq (.seq (.w4 248335449395374274 158834172104091470 36146236683133902 135889254217097837) (.w4 302797816695954878 388228036095708666 43422443736863130 34691857470652858)) (.seq (.w4 55523213622845822 114360413048342054 116330338347192090 389500841088854874) (.w4 117737725917992898 188209413261695726 86770741161822890 302516118203731262))) (.seq (.seq (.w4 49611964035569950 204987813361426890 118152658528701762 46659843993835718) (.w4 775355456232346 17803857065345026 275361501177387854 268888255100421606)) (.seq (.w4 36105696430066902 163337316686701518 158693366138735834 15552817611082862) (.seq (.w4 2182777560829202 99011419646657498 54960903419266966 55523213622838806) (.w4 114360413048342054 354032554565242650 389495846257626346 187115500909790211)))))) (.seq (.seq (.seq (.seq (.w4 150524484108617474 152352963407843522 153197345389744370 153760260984082594) (.w4 154323180872994954 154463901182398574 178812195352678498 64670986957952338)) (.seq (.w4 132930348186800254 387391746057898614 158545339892305142 154042367320855074) (.w4 168395997832479954 109144806353733494 147283454504798874 146301702375673934))) (.seq (.seq (.w4 144330711817588786 142641810416013306 141234392581345226 140394829553012646) (.w4 139264003317895054 138423538346561390 200484737735921490 136730651437631078)) (.seq (.w4 166426235698876198 55523213622841266 114360413048342054 36389881499025850) (.w4 97465351502499166 44122304455314938 34692415799365402 168543959328563582)))) (.seq (.seq (.seq (.w4 354032554565245766 115760134113143642 326304606610991570 156575225501782346) (.w4 156758225468986134 213992225095229085 354451039049421158 15554909471320498)) (.seq (.w4 248340504467410194 158834172104088302 156747479644580670 304212050644901409) (.w4 211322121236972910 301670872893948930 20484883066588954 354026476969728750))) (.seq (.seq (.w4 376687420301977434 114361095758621466 202313980511234906 132930025947600426) (.w4 336293334633097722 301670873212463538 243405488261503834 55381896096058258)) (.seq (.w4 116326936734017594 120410162239832642 158833072588401434 175683149746744126) (.seq (.w4 181203044682632486 93667612493678006 248335414974551978 367122756008480518) (.w4 104217710236994738 362330353892133042 251892416806329262 0))))))))
def a12 : List (Nat × Nat) := [(1980,29319292189980328315838481),(784,91057290322471986489201375721171443742),(1723,120409946423403),(1789,117608298330080530783961364677140883777699682433225518770306968833249704796166)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 19642120427609077 158545623437475846 20341414218891702 354450781430943070) (.w4 242568579850382170 389502494611148010 192327645651442679 3310850715230830)) (.seq (.w4 228495423683366394 251856094411293706 132088104992448926 158693366118026590) (.w4 15410821783948398 354029999057871230 71762477645930 55523213622844166))) (.seq (.seq (.w4 114360413048342054 389498401631710042 285770636612701418 249460735124905915) (.w4 52988615869930162 119568387087074406 115767401331494230 165166646368739534)) (.seq (.w4 111968167816406358 158689040756049362 55524270000378266 43565861517985318) (.w4 70912421207698 246370179958119174 38496550044113646 175540367853028626)))) (.seq (.seq (.seq (.w4 118715539639967846 199646896974796406 119422014600719170 376695349016471386) (.w4 13159193546263662 109144007523239318 249327518066345514 17815208920155350)) (.seq (.w4 301681610506567682 158825805625367386 50360722823644230 240450576577534869) (.w4 314343075087319438 20345807723239314 15410821653402014 17803406241505662))) (.seq (.seq (.w4 120085437722330326 354030686059038102 390487657029642074 243405488487468142) (.w4 242568583815823918 389495837412364702 10071553522894098 135037991620644230)) (.seq (.w4 245663945391805110 193165980203551950 20345361210612062 307866917342618026) (.seq (.w4 345584435389735342 375568250654626526 15410821651179986 158689040756048430) (.w4 54960422380966298 55523213622838806 114360413048342054 275359873182145454)))))) (.seq (.seq (.seq (.seq (.w4 70912421201170 246370179958119174 389495846002301678 256640343077005146) (.w4 116330338158446662 130922443696843582 1203043962922354 64670987061628018)) (.seq (.w4 124204890073278970 336304029101655046 1337072817875378 104223538273124458) (.w4 362330353892132758 30332770679593902 20345807707772274 246501717401079134))) (.seq (.seq (.w4 301671276736221598 354028701974207322 389495846257624338 376694704819735770) (.w4 48777250225949395 302802601067350738 354451038893441602 114361057306807514)) (.seq (.w4 158829774230192566 211705710193498 54962827631205214 55522698131998230) (.w4 111968133444339238 116331420673579950 201469392376005906 228631543900870926)))) (.seq (.seq (.seq (.w4 275359868958477638 246503040172103322 336295761365772110 111968588724251058) (.w4 17808139376992638 55524119806148610 242568670052419110 246538289051675454)) (.seq (.w4 129976918422523281 132933088361516490 314338002753225474 208362476591061342) (.w4 45672830631611666 2181901371900410 243416543784796162 111964074594999130))) (.seq (.seq (.w4 336302774871337818 389495846041757890 116331029763926810 116366179948111694) (.w4 354177144493509165 376722622095362350 345021932065990185 85790994756863466)) (.seq (.w4 354458825666398646 209323326147071266 27799422849721998 52570784453430878) (.seq (.w4 36943605725987334 157278994628150302 354451403947976526 174772237493670550) (.w4 3026923631087029 354029303324681862 167692181416781658 309668541476968658))))))) (.seq (.seq (.seq (.seq (.seq (.w4 51722459663762094 51972603716375354 47396959445386562 22871287158610789) (.w4 173178426689917762 22166801159360094 52566154171057466 70375187219038)) (.seq (.w4 36803989224226826 161778874622739474 158968325524750814 44272821534396810) (.w4 131389249578144406 110975420207664258 354451434028863154 118294787546884530))) (.seq (.seq (.w4 55523255380051046 101974345809077150 209312344036938462 116330995311650446) (.w4 27807149550642831 36945070571718102 123507967364635362 356563226522232462)) (.seq (.w4 167411320573470542 16824952455236898 77057814372748550 354451373899058746) (.w4 246753335084387562 245240367027651282 16959513900680050 22177650016453398)))) (.seq (.seq (.seq (.w4 52566154171057466 211125576860254 37225080702697474 37085455644689430) (.w4 158966762261388002 347274565174628746 161923438907433342 112671163459900262)) (.seq (.w4 167412170998090834 16824952450781854 77057814372748550 354451373899058746) (.w4 108689859007810794 101830820683384346 85782885858872270 87479810463174358))) (.seq (.seq (.w4 69886765273354747 39341460313933426 223572802609679650 133633795093103070) (.w4 87472418566114550 354451275112976050 347273520439601586 354451403986118194)) (.seq (.w4 279550336716839122 59753232247753978 99718341202480350 91270578430348094) (.seq (.w4 364722908374042170 344036941707946142 223566613567177826 375562027174398094) (.w4 376975487191852890 375558501023943470 87470966867168490 372332194843890187)))))) (.seq (.seq (.seq (.seq (.w4 344036615018059070 85782168637477386 131382523574422610 354451434023749774) (.w4 88464000977971634 123501125439523218 354591613069886158 17804299784100222)) (.seq (.w4 354458168748343298 375564810241772758 344068883092278562 126600270972915293) (.w4 633947926758330 254110075850401702 81137981728558714 56085575216735822))) (.seq (.seq (.w4 3027563300462334 344036941651454010 113509708868691790 117308246679552306) (.w4 118291063857156758 375564810272966134 345590434583118670 189508343190988922)) (.seq (.w4 257903506918934050 86203689503361586 354591613162039538 17804299784100222) (.seq (.w4 304496540504358914 110559345463994426 53692260513550034 128143834971835682) (.w4 223561828925122394 117308246679562674 362330916759839887 106330520688986594))))) (.seq (.seq (.seq (.w4 116330836638764762 375568804670672598 100845648806907142 258616394261271554) (.w4 61153610590914666 74381439831967298 328843254346746338 101966090664870366)) (.seq (.w4 113514832592704222 112663922228268266 354451434023749774 121501686081726898) (.w4 113647641528313390 327990802000714106 362339828875331114 125328505137204458))) (.seq (.seq (.w4 223566609446145594 78471523391613362 212706392870522 49047854368626354) (.w4 183312324837182902 370915336414239906 157844096195430450 116330338262389122)) (.seq (.w4 131381157760798422 167411153083106930 354451446830531678 243658781082851538) (.seq (.w4 279293547834311742 2046094607982342 68331819691082510 55524407406560802) (.w4 15978934210725406 362339828847683630 488833491330 0))))))))
def a13 : List (Nat × Nat) := [(2030,1228109365533442170262822330480),(273,3163296795289113682305747968743437086451373054532174094342),(826,14698479788),(2533,23386858736334647082186923414536471363562332479492),(119,4888640136312533106970491476107310),(2467,2854775811316877478129641240492910127882960906),(1150,40878649426334996429183262277128650828),(1154,344405802516316767924786926689608614772782),(1241,33234188828114817135583992119923523630),(2444,23112291889307318839279158175952982239132997132319),(2339,2230329079644862341935446804878159776061964319),(1630,104499885279684648167753173063081188227593850807097009473696546821),(113,4979167916510640500023900766677906951019997988765631862538796871806435919953049278830004636849741704614642483300945421713412)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 39343131066171845 109708245994376914 161359608800546086 167693826293043694) (.w4 125329445667936466 131382356019186950 16020350528989018 340514578561958121)) (.seq (.w4 34833694477189446 57213326272171446 99574859185594862 318007674669696546) (.w4 369376595642615858 157701172721684178 161358968850420086 118290346786358898))) (.seq (.seq (.w4 16824952450647542 77057354846505438 116330351123172922 223711151085431218) (.w4 326583019003253338 163186790689474474 362339828847683630 58065675193491842)) (.seq (.w4 116321885703045598 362330916759836887 229476557228811494 370355818075461846) (.w4 125329445667936466 133633795093111950 128143834750848662 174737053243477710)))) (.seq (.seq (.seq (.w4 359655190796608655 71642242678794 157278999032830682 70168854370091463) (.w4 229616921063129822 74137608726082 136031989090822194 133775056485941702)) (.seq (.w4 354028766274980934 133352680856162006 113514832542246746 167693830696665394) (.w4 40156586283964626 305613038766982470 237497554797792542 101261630079437202))) (.seq (.seq (.w4 123498823268764562 55944846245822466 3036767701239318 301681864023681150) (.w4 29766466550828826 133641049293784566 128143834750848662 329258882653032142)) (.seq (.w4 167553312098946202 375564810268512926 17673529518696654 41728676075610654) (.seq (.w4 43879711768910554 136033840228410525 15977787335582074 223566613567187150) (.w4 131382523559487310 174737053243477562 108867462340519054 88459492253436006)))))) (.seq (.seq (.seq (.seq (.w4 25829308520926734 229616723410354894 133490716766051542 118433944480976602) (.w4 354451275114817358 113508312782940594 240000529561616690 222009022159338)) (.seq (.w4 71968636077274 355152390082205930 39619241612218742 162770143707366222) (.w4 61153610594458806 54959683618801218 331376395993155650 169802131210970242))) (.seq (.seq (.w4 93944053836092126 182467839524243523 93945522713732434 16820846494525431) (.w4 58338556055857142 133633795089574094 77057213104590486 375568804675522106)) (.seq (.w4 160800153889379174 116883684646790974 133774596999679358 332358405666317378) (.w4 364731339680191006 136031984743950394 223566613567177950 116745824770533198)))) (.seq (.seq (.seq (.w4 329260686333380750 125328505176787422 375568804670679246 55248949866177679) (.w4 106470983317391466 88877495877042654 116321885962571242 128145552751398614)) (.seq (.w4 161894513711327066 117309621069096574 326556739190466994 368383943045878302) (.w4 136031314785413246 2886323572513882 167551529783197998 119704056435249822))) (.seq (.seq (.w4 2922650432776026 101263665943880173 55522650797705854 375569045410219574) (.w4 340384784852625023 112384052712016010 55241218913806498 58478417197738286)) (.seq (.w4 110975059708421758 371026998040267190 2888943417493558 116745824743655562) (.seq (.w4 354451017500787710 157566605816605106 360081015389071355 68052675882488478) (.w4 66930015170530938 121533394690836390 37367772521365506 27376875419926634))))))) (.seq (.seq (.seq (.seq (.seq (.w4 240175252105792950 157705364637294394 49055525450486142 133500431990981866) (.w4 118433944480976602 20900614541085942 119708222636753238 358012447454209870)) (.seq (.w4 84234940976143977 55241510810490386 58478679438862638 344140129093618142) (.w4 54539640102003194 369367876922838302 362339244732257898 42855022887896702))) (.seq (.seq (.w4 6966920173258186 129408122690928650 34832642188574834 123500665782994002) (.w4 295204786975873146 116746546363437442 12033693090517658 354028805162864106)) (.seq (.w4 357969351531505950 367542773398179506 133634254669549114 35511957110466394) (.w4 133772071492584682 2754987477237762 357976751931850858 360080688658977438)))) (.seq (.seq (.seq (.w4 133352680787087026 367539603917835926 358012447454209870 366837917786770813) (.w4 53692552575126158 65937315096888470 123498849048921702 55663371009855194)) (.seq (.w4 2754987446445430 301681864023670906 357967139800164310 132364245936180714) (.w4 167553097374040146 133633795313572050 116745657282662038 375568804893625674))) (.seq (.seq (.w4 331790306304623615 16821379095009886 110974127432206474 229859592085252530) (.w4 319410737183001798 358529587258134110 133490416352962158 118433944480976602)) (.seq (.w4 12043859264081558 358011803228769970 79589603197395333 61861133478467462) (.seq (.w4 237498280735215198 346154794064612734 53692260455491186 115760662573419810) (.w4 58761940816306990 131382356253673522 79729975769246130 55523256599643674)))))) (.seq (.seq (.seq (.seq (.w4 169944067137676366 76637487434735431 113934244596616398 133780807518456290) (.w4 101967843257425734 128141571317629522 354029230151634638 375568804893625674)) (.seq (.w4 75937987519390850 116324716308268586 263506687929815774 133772621248660302) (.w4 311246055886498210 85086736086802898 161365565895018026 116745296710929670))) (.seq (.seq (.w4 132363975176164058 133352680817885266 367539603834080918 161394179012372314) (.w4 55808785875805401 196823063340190746 73960898362549586 133776014335085358)) (.seq (.w4 116330338446682046 101969496644586714 128142580514361010 375562065869999822) (.seq (.w4 178641982568343386 79300132146298 29774021388078330 374999120139191398) (.w4 167128363809965874 360925440024841654 328843121003268146 116745657280826602))))) (.seq (.seq (.seq (.w4 354025789918745306 119706530408628566 107425931736983386 331791899737525270) (.w4 246047637341932498 70560138205178 123506511478464894 163751609003346322)) (.seq (.w4 304634336024929366 354028615999236030 116324716298833114 35958516444889430) (.w4 133634254669549114 375568804893625674 33426560100241899 12878242725298590))) (.seq (.seq (.w4 133774931954172682 362894244740930166 126595657960721574 75930471342613126) (.w4 65233520268740738 326441117678635058 169803329797432398 354025789855437534)) (.seq (.w4 88879376889348438 354451275045473942 50603679707015602 260578915021951474) (.seq (.w4 126603268697298418 182890704837743346 68330234914874554 55523256391502630) (.w4 2333183338939942 86204338105159262 327290026466151630 360959722495871030))))))))
def a14 : List (Nat × Nat) := [(311,234134873747432678786559925060974143709189),(2523,1054451976126084014523353408199397062985778442321254408197),(528,2854841152344451447126327584420208605788250158),(2557,348491185451050296743587845122055256113264),(2611,4056907815931984513621092788027438),(2463,348489191467052513836316755275621602508880),(2600,2821372334047594610338129118150580180003938334),(2558,3488814636074797843475298022318097),(255,4178671606356343799858917575966766),(20,42041723939980074209568716636914941998),(773,42041784871399386933171284339112501372),(1146,4056907809584681171220980100874271),(2209,23112682198630018603530999666404725370874130546734),(2564,77889697688402045359790010122898011623867861356449678175450115433833894487124735442601091563054293186973881445105681)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 310964512184543249 161359355150534282 2889157947490646 119698331368497966) (.w4 116330338224646350 128145552751398614 211152634635691866 55522616432203486)) (.seq (.w4 362339828589339906 94085362563361202 359485175412107550 359551797842872502) (.w4 331236650654830361 287461300132187770 57213558166716694 211184463534827022))) (.seq (.seq (.w4 110837276930149610 223566617861885654 94086921605024922 354451434246704842) (.w4 43843877831551410 213157730213636222 167558797104451274 343657223520064158)) (.seq (.w4 98596761844131885 358251045531883706 29772264672797806 98026467493481102) (.w4 133772612722297598 55522616393139762 55944850591262978 362339828822771222)))) (.seq (.seq (.seq (.w4 113511229276884298 213150836804233038 133641461624540238 375564810561851086) (.w4 211215335759751454 361916482361435241 56086914146478138 305762207265400086)) (.seq (.w4 55242502957108026 328694656824977710 375560339235997298 328730300801027306) (.w4 295205538673528245 125333556044304770 213157730215854674 59041388610914166))) (.seq (.seq (.w4 95079338203219862 343480897776322098 295243527647727306 69315843742571961) (.w4 375568804666346158 267799313412458010 115061544975011421 284079515776126586)) (.seq (.w4 267753413071546310 95074760025121902 53412683690347282 54959700799196890) (.seq (.w4 55944850591262978 119708291258975766 125329445958395426 223571986760013682) (.w4 128145492607838030 115619916289870926 367547412084234154 75935113381390170)))))) (.seq (.seq (.seq (.seq (.w4 54959683619849930 327013628108154394 359937907038954698 133633627588462734) (.w4 101969496644586714 375568804675521126 157842670362208247 29775159528068286)) (.seq (.w4 190914485433601310 33990253177015538 326589641833130402 123497148258525622) (.w4 203015504189007170 327009775508465706 110834322176550090 101969496644587222))) (.seq (.seq (.w4 359373191596802218 119703738593640746 115760593643579382 367540016346499686) (.w4 354035969182731982 360782250395871207 86205008120055346 73960872592741850)) (.seq (.w4 359378208168676142 110837277137502506 169809449906801882 133351882172075242) (.w4 343621562309873366 131382356289720010 326557143158826842 341791025974547346)))) (.seq (.seq (.seq (.w4 125329695103714954 169943628980103158 367540016129713702 133352848396455482) (.w4 281373335585630042 279153046523675670 51721329765844434 44685778312961390)) (.seq (.w4 106331255142024054 85790771515428126 133633795107130450 113509901968025434) (.w4 375564810234692706 265125301133706778 357130583211186757 133775056499844782))) (.seq (.seq (.w4 375568804653501510 3170057535296150 10767317984543294 348404171807434663) (.w4 118152366446675190 358110308034222686 10777316682696206 54966078792467270)) (.seq (.w4 116330338453358102 223561597219311318 329400164445301170 373310051535619562) (.seq (.w4 19914640266564794 36943605725987210 31184175105246238 39480935073517274) (.w4 167692868792156250 113374864095121074 255228794819248570 54961307280770291))))))) (.seq (.seq (.seq (.seq (.seq (.w4 373735631126207190 354625904164932030 133493044660215545 215828182031338734) (.w4 95493609414920030 116745816134584886 64814730967847338 207141859937291702)) (.seq (.w4 212866063532625421 347129189232876322 229058596682403082 203858348556229702) (.w4 132365976552541266 167692868792159562 354025626593330038 375562070088287198))) (.seq (.seq (.w4 50596219272537946 115900906030570214 133500797334522754 102393792223970794) (.w4 49053334787394314 167551469562430430 110981214049731682 44688222106618246)) (.seq (.w4 57213828498919130 116330836373605814 167692868792159562 375568804881045714) (.w4 355900783782298591 39481974379716801 136027633765515354 64813695783080606)))) (.seq (.seq (.seq (.w4 116330836373605814 354458825665485010 129408732791080035 227088838902484494) (.w4 354027928716514898 354458825666398166 332494019262454195 227081653378157094)) (.seq (.w4 17388538258950695 91412862028551354 17810355401853706 3174365231382946) (.w4 159108581898391938 70583932818228086 354031974844271946 158023832275848882))) (.seq (.seq (.w4 368805343542184493 157979456448301378 15552697211227518 70581596374771586) (.w4 354592184319151542 132366994459789470 136033625251843798 133352320352066926)) (.seq (.w4 128148305859251862 44590060886894414 211039147391650749 171639531411282510) (.seq (.w4 108729723736493070 54960877659294474 133775056557251166 64821048788059662) (.w4 357132799282186642 265088763837350462 133633795313576222 128152300146855574)))))) (.seq (.seq (.seq (.seq (.w4 113508347383716050 121528962422447471 114778785485232498 114633087603248762) (.w4 84091519028889178 635296641521282 67486230637903882 123500665904506738)) (.seq (.w4 136025585000449194 255238415406139454 364732477608631374 133641049430494470) (.w4 167692628273204886 301643712911972562 329125459278899066 39341967180762442))) (.seq (.seq (.w4 91270312136608398 55522624982814426 365848782511221074 116330351330535482) (.w4 116753207919186590 191334378826672467 133774635588061122 372184439371802482)) (.seq (.w4 167692795776535634 354451189200001234 372219022463150514 52713411377037877) (.seq (.w4 46805847117734270 88597622737931986 364585641356238082 123499252773361198) (.w4 53692552292542778 369651095753524042 102530591099652674 67205331176589950))))) (.seq (.seq (.seq (.w4 55524592077047330 365858059639784990 167692207160764474 370354525384153298) (.w4 372184327391218922 359137690231056818 110553379793997521 20207291029326894)) (.seq (.w4 55247333669971790 206542883566586182 370361315943058630 133490412091804906) (.w4 223566617832662702 354025987449487934 309809012677355354 82967113817334094))) (.seq (.seq (.w4 11893299279237978 27377390805001886 33004236169876874 300548980159349154) (.w4 65236939061274286 57212419748204970 57773355646258614 39346932316441930)) (.seq (.w4 133355592928399130 42478998561558230 54965365910346169 89168604379945550) (.seq (.w4 39337423052540878 136034205075966354 372184327391225822 167692786981349198) (.w4 375568804668053714 238907704355891539 132364447579309994 334464618))))))))
def a15 : List (Nat × Nat) := [(2554,344396829740520342395134395597389023363118),(2335,23112682198633009488235784923719593064938823483438),(2097,4178671610891586654959491417882629),(1902,42041399404091325449043493157408964636),(910,60452637219200746366910510),(2519,348491518001435678709409464649001341116540),(2528,856079515558026188525386467564211411295782069272338387903073696866332),(649,656106943465996223800981737941971143630912),(1883,4178671606356343799858917575966751),(2644,318538527115834825678858263016023955726366),(2551,20792286663397819535517672667216388112083790760108851554787358)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 68753916126898141 91842053859641722 369517255821561626 125338091530692734) (.w4 133633795313573230 167692628273204886 233948981013059794 106327174787960014)) (.seq (.w4 348396127142091746 110834261888933954 354025768409829078 213147826118000730) (.w4 251192049567076042 119697347672612717 261423421613211650 238199563009857182))) (.seq (.seq (.w4 114360026288428766 3170057708831294 105634787244579026 54818928984791030) (.w4 56086932402678194 55805315688891958 130364385455834670 86204419709542366)) (.seq (.w4 205972559243847890 102530591100050402 369367232604605154 223572557986465310) (.w4 133634310483154858 370362162057383630 226526729911504106 70722565784280954)))) (.seq (.seq (.seq (.w4 222439120186313390 15551782605629426 360220472901697554 114353218960559898) (.w4 133352848391344798 223561597218914878 375562053061247814 3205688757919086)) (.seq (.w4 131378542356146433 265082970215098802 119708166934790235 133781176814216630) (.w4 215831055532631150 105626528081054350 55805435744029238 55522616393139746))) (.seq (.seq (.w4 54818959015216686 133641049521072286 370362161935492954 32304572131937514) (.w4 42581068299048330 211108493197734 360507737441632566 112665472711197454)) (.seq (.w4 348397016103326122 354452482003118514 226486921992798782 86203457819189114) (.seq (.w4 375568804666346158 97189425582348583 226522105086020070 94085147765581286) (.w4 223565050103670306 133634310483154858 375568804668051150 223572630971259091)))))) (.seq (.seq (.seq (.seq (.w4 133214537459240426 354451434026769774 194683221531503026 349383948226859538) (.w4 93947459808339106 6412911328331374 53275957950873602 189085808600485586)) (.seq (.w4 112663226391404650 328836567073754330 54961212632663618 55242666164298954) (.w4 177403673656763454 169950496597281506 169803342481788138 375562070079505270))) (.seq (.seq (.w4 20347430385330010 354034061978969982 290697364672155194 118152400840100406) (.w4 54961998634621534 110979599247418570 375568804675522262 57220060606799979)) (.seq (.w4 375560854620801182 116329646677369986 248053390488545151 160515256569628622) (.seq (.w4 377116964389457278 355717654706726514 290697364836257206 133641049286969734) (.w4 375568804675522198 169944049919003826 54961268495950978 292003193644459210))))) (.seq (.seq (.seq (.w4 27376952834985565 86210248083443322 133493276840633206 109708246221131482) (.w4 375561997152619814 29495307819493210 163617807034581298 327154039234562994)) (.seq (.w4 115056846167019130 279722911454528266 53702800344681910 316881272029515482) (.w4 20199053301714154 375171288175683406 354451227769250473 284369592759200178))) (.seq (.seq (.w4 133499036379188554 123501095590495758 237498031405599118 10776985975589838) (.w4 291963959028679494 131382523780861082 128152944597864142 54961161342356698)) (.seq (.w4 326442290112570570 265084245648411882 115059912680972395 354448504982012610) (.seq (.w4 69600959963048370 27799603417910654 354030832052148730 237498117349247418) (.w4 119697579694426502 90990855826511166 157144867199061718 81313564454982827))))))) (.seq (.seq (.seq (.seq (.seq (.w4 25554800106738989 37368283622474518 30895858313006462 68331583317021866) (.w4 65237008035284522 290697364644242562 107458258617961554 11340171922178626)) (.seq (.w4 131382484974636362 331368093602090702 291963744508382442 157848554640838358) (.w4 343334095840384171 116329204321558830 312052720521259442 39054659686833506))) (.seq (.seq (.w4 27806599864717782 186129402203410014 55242666182118618 328835132417713214) (.w4 169943324220919514 85786747019922414 113367957456882770 191336268290916674)) (.seq (.w4 90990855825591986 265082609416341018 354451442766253546 157841888851208626) (.w4 222861397174817159 27806599709922434 53273213195980382 96338373749707142)))) (.seq (.seq (.seq (.w4 169809741928795046 110980380947712390 20339846433147446 11332827738476090) (.w4 131382484974636362 331368093602090702 291963744508382442 157883739012927190)) (.seq (.w4 129410480704003441 280849764789718542 3729545620560798 2326985490371542) (.w4 85789534451466562 91975335492652762 119697854569059038 133352779691922750))) (.seq (.seq (.w4 116329646677363226 133639155219766638 354029062875326298 170227212795154823) (.w4 327291199044653658 157840862238541742 131382523574422610 54961161098432206)) (.seq (.w4 327005248621847754 125328522392441566 328844602992566378 361172397618302186) (.seq (.w4 44413683541281390 354451433954421138 354025768393451954 97604169221450131) (.w4 360686459732954842 114212451359985245 180499280023324382 69041940795304030)))))) (.seq (.seq (.seq (.seq (.w4 116322972334491226 58619154807196890 123507950040845802 129384033642162010) (.w4 27376952742320518 33010081432803790 375568804831232002 29636045307841750)) (.seq (.w4 48485079704372726 25974560113229990 23538524349989926 232434836144981346) (.w4 216247130188743354 167266683264632742 65240997882040974 29636045307842026))) (.seq (.seq (.w4 354451442574624246 163617806991993266 115056846231243698 354030793427714826) (.w4 115619070165197614 133489874974739746 261953293064415066 41456130567638266)) (.seq (.w4 33008556689132666 110556544970462342 119697601345818322 374435856683444318) (.seq (.w4 360643423858132470 125328724244759102 68331381441372266 56367230311925334) (.w4 326442281476621858 354035187457533006 133352779693100266 128144973158229850))))) (.seq (.seq (.seq (.w4 265084245648411866 41174492357238891 492600538760206 168956374856572018) (.w4 53701215380513438 20196179727549258 55672236159050723 108019301572216346)) (.seq (.w4 323207724476599274 86204329515224754 327290026466151630 164877547562666798) (.w4 131382523780866154 115760495070088910 116327623854727982 243273666319985074))) (.seq (.seq (.w4 71487621765926 157138257062468786 157169489925571134 206541792824725085) (.w4 343058092649679002 71375944617158 237498117371012078 115619924858577710)) (.seq (.w4 331368093615718974 169809741928795046 29484802336297694 377248467600870690) (.seq (.w4 361769367005761002 116329569440959078 354028684692494250 342876502760171354) (.w4 342951603316000922 0 0 0))))))))
def a16 : List (Nat × Nat) := [(1883,62267059182470199463477306),(729,13915612561859005797412711645372250776159132311439815700281783773522174091),(2527,2854823456497749377526449132001223322513842288),(2218,18270688559416208452600116820393730065559202431008),(577,1337036905024577970557511196853),(2660,2308399382522677724700939870972290345017401373),(2583,11430680552108775449865288690627292414830541939251870983418330627793207324),(41,2596448040075770357924031537291271),(2296,17539435897755056332125160450201256017108108943389),(2074,60452637219200747776344122),(1116,21376769845349637286112241563376393522612518903837),(2436,7528316298091819887382531750017773012014124090782991827820782510971869957891073376288)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 157136032440585821 133633627529875154 331368093614146110 29496016479388430) (.w4 361769367005761002 328843945656650342 133214537564097770 334860113786251698)) (.seq (.w4 119707677183773378 213150459054467114 354451434028468838 331368093823609266) (.w4 79840557763818 113647637307395562 319268036884636086 96196704018699994))) (.seq (.seq (.w4 66923955257413046 115766619671954970 110834322028438318 20199899147734742) (.w4 354458825667188650 346014171639686990 107454775365010990 100707858533125118)) (.seq (.w4 110837276961344466 169809450091482826 133352681031273690 375568804675784342) (.w4 59753231192657130 202454413992596058 209494552698626542 96619376070560530)))) (.seq (.seq (.seq (.w4 75931167157193342 55522616393140770 362339828589332022 85782885842626994) (.w4 296331274044147850 312793163234346022 237357285352867606 105634293490980854)) (.seq (.w4 375560764458207898 286059762080746742 70863281946924867 7392431189593222) (.w4 354166737916856866 130536414968352354 84653605911462770 242139087191475222))) (.seq (.seq (.w4 119848625001012242 9929717464636526 187682801719908974 212445543227920922) (.w4 84797152173303074 209489428665010278 354593202341351150 257622225440935706)) (.seq (.w4 2604822590983286 158833717058931862 116330836440846746 87472448639011922) (.seq (.w4 132508260220866202 217758959973508954 365857690273253922 209526322720483162) (.w4 119845236612599277 209491176780015246 76915917276914450 375568791785900470)))))) (.seq (.seq (.seq (.seq (.w4 110975523363032298 354456094069034678 115906893219531387 286054784282332654) (.w4 206289544858111058 36240249235511997 332636625185213774 215822564226567434)) (.seq (.w4 91974991749781694 91271553387924154 55522616393141198 316027703043757674) (.w4 116330995583363230 134336550521081078 2607103460843458 297986092679112526))) (.seq (.seq (.w4 118152950466683674 375560764593739070 114353308914879570 322925824343871258) (.w4 286059762287059734 332668541210501399 57783405629744785 332636882869356482)) (.seq (.w4 134483764767950734 316035885234589006 116745296730990414 354456094069034066) (.seq (.w4 55810684418827031 302377957682644910 346858129345414698 375568804888783006) (.w4 323741993713339626 126738061800046958 90988828690161762 132506499360433998))))) (.seq (.seq (.seq (.w4 91521483072939866 82544592260499002 323766985071597114 99433825222328890) (.w4 10347918604830234 136027625100092826 134054826393276834 119839717362173910)) (.seq (.w4 286059762287059930 219624409282418999 125470144664110698 119840340074764598) (.w4 118300444210300722 114358853752922978 132507731948145274 116745296730990414))) (.seq (.seq (.w4 286053044753338010 264483806171172566 178384961918666190 286060582323815526) (.w4 264552932276636822 129557888530845309 179800716553552706 312509712564817282)) (.seq (.w4 58065258792687026 2607103238408334 11471284599194382 375569152495388566) (.seq (.w4 53693033338702402 134204566192196062 361952452890402754 119838609379239905) (.w4 116330836457105454 81135512406393614 53702409252963898 286059762076813790))))))) (.seq (.seq (.seq (.seq (.seq (.w4 304805589386176559 134482742851603949 286052958848623846 27514258775287642) (.w4 55100412749621070 332390313022400570 273810390675162025 361941985743277270)) (.seq (.w4 196548610844593165 134477915073489162 134194859756169262 99715330353340886) (.w4 107878276359064606 55100421107942946 354036209691854390 134337946390833586))) (.seq (.seq (.w4 116330836662230978 327682200938286230 56231230186654002 375568804664641462) (.w4 276872428621203226 216392917518486670 20661956266885706 212431479709369)) (.seq (.w4 33003952731914242 2607171997996422 217342051576644366 75510638296768010) (.w4 68470491110253742 130540121508616822 63965817919963970 84937485904448662)))) (.seq (.seq (.seq (.w4 55242357145537082 131523097813526830 125471183932689642 354025231440354654) (.w4 67731813839218522 330418514993943846 76076564855066129 68476907772511442)) (.seq (.w4 327708012768199578 20619938352270946 121669678557234714 115619409467607346) (.w4 118294959247000650 183313389712508406 88887043334146414 2604483447033326))) (.seq (.seq (.w4 286052958848624462 54968070638380890 105492074142172846 79028195065800978) (.w4 215830952266893454 92115578883218594 370915336427865698 125468662804973374)) (.seq (.w4 116745356757117378 2607103239072030 318002576528704270 375565849761746714) (.seq (.w4 286052958848616498 20909010322564954 53702396666225291 89025593909290830) (.w4 299316801385728050 260579327380103561 134196908371150350 237362890362391818)))))) (.seq (.seq (.seq (.seq (.w4 299003380550802050 91974862865238970 113367597005606134 11471284295106634) (.w4 89168604315329358 136034248224345582 311103875452834210 106330520729233230)) (.seq (.w4 354456094069165802 92256741821555535 125470192026715674 109714005770839398) (.w4 119849449759902670 354035294649787018 134337946430024114 116330836662230978))) (.seq (.seq (.w4 208511958683395303 112523158876391370 276064492591320450 161501424256886590) (.w4 158833059873104254 134194859554311414 113508394608697282 280174364004385074)) (.seq (.w4 259312359309780081 160653005007167638 381328553291482214 54818929244048538) (.seq (.w4 365848795441333966 296749089499326898 99716073297611154 95078187152377402) (.w4 116330591570822706 128284572235402530 280181884794506978 58056320813443249))))) (.seq (.seq (.seq (.w4 75929925897357098 168964328085096342 305614993142521030 29767188081349078) (.w4 58058043265057074 55524029482207374 134194859796408478 116323547852906738)) (.seq (.w4 56086932218776822 128285830893340214 80961013190567770 130543531727718478) (.w4 29349000030785122 359239446605660938 88877693485913454 12040986123242990))) (.seq (.seq (.w4 58057871297938002 115627149220056638 68329809464854390 54547238198642218) (.w4 131521813811891942 286053036147281130 55944863241283418 59190199564478522)) (.seq (.w4 121669446626645562 11896271468825934 229614047728697686 64539509367571362) (.seq (.w4 29633597274521602 354026923650654382 68330062851280086 54547238198642218) (.w4 131521813811891942 296784269634374890 0 0))))))))
def a17 : List (Nat × Nat) := [(949,7379472316796966109242),(1488,345768926515610983072919545061917817126976),(2363,344185717895123634210757402653),(670,4746593939003313675077663016353850),(1879,21103462017481622807427663072736813068),(2165,90392635779570989208912449734373343309),(2571,316951037030845278058715652125),(588,2596448040076840404199290158891016),(1905,1416229365285050750574530182245204491642314759),(2347,5999246222512335255911953575085206854213287966),(2210,5128631743990670401553),(2126,42374274412022678853319646121437519996),(2361,328071085809332993924319290214665066856477),(2108,1570584754261829564418580589265889447554852210447701460979017446858810)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 63976005599043825 55805315434350106 201861800023361070 296749098137488430) (.w4 123640514537400378 134338023679403238 354451442760748698 324191517015580915)) (.seq (.w4 116330995485837362 288416695384346266 134199970579285298 68190300541752614) (.w4 257902119595607586 286472435406405646 249608323030385750 382739428801978038))) (.seq (.seq (.w4 375699341766493002 375561597646218706 64813176210787562 136027887219707546) (.w4 311103875227390370 340699004787304270 89168664602021357 134478018344722746)) (.seq (.w4 136032276632249810 94374628622672114 354029165729615594 158825805749233498) (.w4 16785826460147650 27802686194944142 81278401462472050 127722657344072466)))) (.seq (.seq (.seq (.w4 115476056545365558 7812053737872030 256082513728969442 354447667254991898) (.w4 112246876632066482 328837292784554638 331368093602091426 354025231520304362)) (.seq (.w4 125161466365019210 162527431669518858 191336521774605541 90997603421983242) (.w4 349138074336560666 257772304189689141 257806711275716890 88876069800186933))) (.seq (.seq (.w4 379924498450682890 354455226429276242 257764169627675058 256748230586470170) (.w4 256811910878658882 349104509098593589 54960168952080218 326442290078360778)) (.seq (.w4 169950496597280342 256775627066774234 158825805705711386 237188507320658354) (.seq (.w4 177407496267960850 97885760047616730 217059631744617298 110978749064090126) (.w4 127863652572798106 56368927091795650 331368093614147274 169950479417149546)))))) (.seq (.seq (.seq (.seq (.w4 328837292867261146 354036613225975018 37374287117651234 81842536824245726) (.w4 125752744821459238 120824325931436315 87329774329204190 81991426242579666)) (.seq (.w4 163607942341529078 326581816363785126 197250601536399070 177403424548653446) (.w4 316879184700843866 136027912990298762 61152158909534626 97885760077106106))) (.seq (.seq (.w4 169950479417150374 375561447479907034 54960929143852278 328843292807603402) (.w4 121352255800020202 126461680962831398 354025643750269546 71612403623770)) (.seq (.w4 16154469512060634 249043427512493381 286053787987542474 167975288489054938) (.seq (.w4 158832290926760618 116329646677362378 296328834491189870 116742886908691158) (.w4 249597959259723271 16115153465705126 354029126978831666 167271601044662106))))) (.seq (.seq (.seq (.w4 23895035645596326 198373194310817793 114631412335447642 158826406850537306) (.w4 23892179695379694 354025643998387893 167975288597189022 61155285867237146)) (.seq (.w4 42189612233590298 129270009502701957 375564879304136198 110553349515053678) (.w4 378981688728687934 378939181584554737 42151820525768310 23860598577500686))) (.seq (.seq (.w4 136027882916882254 55241545148076450 327005248637445182 65233593389880030) (.w4 110553349515060354 331368093602092350 41553472837717226 225257967259026846)) (.seq (.w4 24700371995270054 216247010007384634 113645859114919674 136027887219713882) (.seq (.w4 65242630152720802 493305120981659 249601794665284286 130260145489642802) (.w4 115477812892469530 110553349426578086 167136584626801958 136027908694676106))))))) (.seq (.seq (.seq (.seq (.seq (.w4 68189179419370626 169804966177736226 331368093602092350 86067988906872042) (.w4 296331275150363846 375568804586132998 82016397139840246 81983291440961537)) (.seq (.w4 117593169172735834 16122042618946598 53271641282249582 166993759602419546) (.w4 158826406851449510 55241545187919562 332638235764139070 191342650670917454))) (.seq (.seq (.w4 116329646677363226 126457626512099611 354028645932406014 375561537761781594) (.w4 165305093219257274 23435292707754522 325603779269693118 44408516606366234)) (.seq (.w4 158692335325481582 158832290926760618 104921878537505306 169804966177736226) (.w4 116753207816558782 331368093607068746 277993080119954666 118575004100002854)))) (.seq (.seq (.seq (.w4 69597228541087034 90708075167156518 325603779361309242 110974127432339994) (.w4 354448719596426946 90991916718428574 38636003334494398 256785660055980722)) (.seq (.w4 332644514995965722 44448666046768258 11053947715655173 351080327071600294) (.w4 86483798747450886 266352944701706794 131241524073146078 332634408901223546))) (.seq (.seq (.w4 316875297937761986 105625351330534030 107040822122318758 169804966178260522) (.w4 38636003334494398 256785660055980722 116322414207504154 354036613202514338)) (.seq (.w4 11053945843715362 351073803024403858 178533589454358910 87614049495222618) (.seq (.w4 125891674379724494 209208645234664686 132091150229113454 118300512741172342) (.w4 99995851795408730 68197425659841418 85085773938886762 169950496597281762)))))) (.seq (.seq (.seq (.seq (.w4 328837292867261146 133635092172311162 133042765937715634 375568804670548422) (.w4 2895763707823343 103937442217788654 75797250031029230 116324720602711586)) (.seq (.w4 2931120024523482 2890287744486709 54960168952080218 326442290078360778) (.w4 169950496597280342 256775627066774234 158825805705711386 278414025789221298))) (.seq (.seq (.w4 75088413078390802 93944964476903358 132230732342298766 2889020600290962) (.w4 103936501366204250 55241777327965722 256780729540617278 116322414207504154)) (.seq (.w4 354036613202514338 80714887678502594 183313887976425702 116607307779474282) (.seq (.w4 162767868126369182 36952766943264778 113230698979724810 178385292802854266) (.w4 7811474131714266 125186298925744130 63970314609693082 256776726475246742))))) (.seq (.seq (.seq (.w4 354036613225975578 354451425413498478 97604169221444559 115336998200087502) (.w4 133070398452865630 93953090618337714 221171443416077263 5426886603637442)) (.seq (.w4 375568804656645158 115483489784926862 70865214657724986 19915482145170298) (.w4 135742439247904782 256074993466671106 126035834922926362 376971201892650270))) (.seq (.seq (.w4 178387384486922398 203867922267967898 56368140939104906 103937441971111626) (.w4 97885760077106106 326442290116365222 169809759108925810 43427481781604914)) (.seq (.w4 285631708639986106 113370848276064090 54960929143852278 158686704643417290) (.seq (.w4 94374521260020394 2889196730649834 290696959854880590 91977134904380742) (.w4 256785660055981038 116322414207504154 2988347953570 0))))))))
def a18 : List (Nat × Nat) := [(670,579418205444740438852253786170),(2361,4888640136312533106970491408752686),(1154,2821372334213666947980039932882248369061609502),(1824,61658795815498299828477959),(1685,3335081484729889841068483355000107744955924242854791200907),(166,11430640046770576849198274674752641049988563695584045141339373616335429661),(1158,1337052623015749979729907220667),(1409,2576165630472561368818309642002454),(2480,328071085687569198059793883275998452465693),(315,585325718154344523976723622828984276353070),(20,2821372338699811396601421018219152851293552669),(695,105324997999970428959042436644390369954192006199153285540279066653)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 285637536957139677 121213150394656602 114079195762337526 86485868885871787) (.w4 115053654912470642 37365968773775486 118014875935247502 131240759550349966)) (.seq (.w4 115055324465833818 207517862626528854 126321110669923670 17803457756075386) (.w4 256071862215311778 71710855215382810 131240076664178906 5738628363396954))) (.seq (.seq (.w4 125056023890827337 15557262934474914 77622744319329490 131241743100618462) (.w4 285626820755131714 316875297755309914 103936501470271138 55242301313975834)) (.seq (.w4 2608825570894910 94374521260022914 375562065895558378 135846950080685902) (.w4 295482413510760134 354032988450783314 328837292977891162 54961161160561058)))) (.seq (.seq (.seq (.w4 349138074115843274 126456578226721973 181492225064373430 277889638943753918) (.w4 354458168442168730 167272726318223770 112662225739648794 12883172258973274)) (.seq (.w4 248757369816547330 114492311428868330 354458168578213802 93945711655457426) (.w4 132787755453294827 53271177361172702 338690304193269030 165159349200948710))) (.seq (.seq (.w4 336582635027899426 123359039271274074 316875297937762126 158826406884747698) (.w4 54961212638037706 104921878538953930 169804966177736226 328834909008759938)) (.seq (.w4 122627470025362666 10344817539359470 202039000604806302 191343299481505178) (.seq (.w4 325458828483303226 158692979570976590 158832290926760618 91974184230259226) (.w4 55241777327965722 169803329649452094 110981244332712995 325459446993462394)))))) (.seq (.seq (.seq (.seq (.w4 54962067623978842 327005248657892554 116322414059393758 200314563597510338) (.w4 132930348113528790 86208958487823982 131241768897809358 124310070947817306)) (.seq (.w4 354449982530332542 54961268507085366 348652589286761674 348821900125217550) (.w4 200349747051695462 133641062173443694 54961161093063810 349102889743754442))) (.seq (.seq (.w4 322923273255429155 131241472784010566 136026332616009550 289993397229818274) (.w4 122797090018630254 116330995576022862 119102783676813082 114499827361317210)) (.seq (.w4 165447640136879410 10353772544201306 354448316073577630 169809449977844126) (.seq (.w4 79732634150578610 322932279582985098 110982313666749570 170227212893202179) (.w4 58619275064713934 375561374585132738 68197425659841418 169804966177736226))))) (.seq (.seq (.seq (.w4 354028702054556634 120692251177717086 354458168681895738 326442290085438594) (.w4 351391506037543646 328555053444307549 118300581471522222 331368093867124570)) (.seq (.w4 169950496597281762 349109272331096794 133633125077296258 120545045628757763) (.w4 209209959675399518 328844602992568142 331368093617424950 169950479417149546))) (.seq (.seq (.w4 125020101864656106 132226630775412138 379931572507053378 354458168738260002) (.w4 158832290926766514 326442290078355158 94369667928625886 121951196363138755)) (.seq (.w4 31033859697220774 39625417906520066 286053783479845146 76773478992515750) (.seq (.w4 349494282621226566 117591392295128218 128565948404406090 209808076668210970) (.w4 352511610265605 51863364383211526 167271605212742962 198405011548571075))))))) (.seq (.seq (.seq (.seq (.seq (.w4 356279432228703850 349525110759165574 209779377665804094 118433974552825602) (.w4 222861478753799142 354028611589971074 328837292783766774 96337587600036258)) (.seq (.w4 326442290085431186 132649105091662558 107457202329816842 331368093611399278) (.w4 116322414059397934 107217598954940850 127015976248878065 121957935195033194))) (.seq (.seq (.w4 354026103608508710 158826406842672986 60844116319864410 202178324875645670) (.w4 128574031568378294 57219545100396134 61161255670449774 289964167536379758)) (.seq (.w4 120123279870329862 107175379399027222 132656861802598154 349103469599201390) (.w4 375567658125174606 133635092370231066 331368093617425206 55241777082861302)))) (.seq (.seq (.seq (.w4 327005248611361854 116322414059393758 300690611241658051 354451167688198994) (.w4 57916343507029226 107209494336023259 224133394523947945 295904466977228082)) (.seq (.w4 354449484316219394 25975109914372631 116753315197944870 361906801501344398) (.w4 27514258676712950 127695656208639822 268177910655550274 228070062823116330))) (.seq (.seq (.w4 295904419953838950 91841281028066158 99858241193968850 163054321265615910) (.w4 168120600107093062 92960390364595778 55524205558041510 375559166852277326)) (.seq (.w4 128706200567483058 61152519662807574 385975832580001562 118290698631191902) (.seq (.w4 115625340814688582 169804966177736226 116751782090442266 354026790824905962) (.w4 385975832552089434 118291497829735774 331368093626083162 169804966177736226)))))) (.seq (.seq (.seq (.seq (.w4 116329569606503638 354025991626362006 162770796571099462 77056886678167906) (.w4 331368093847457362 169804966177736226 116329569370704494 82122787678233643)) (.seq (.w4 115479006979361106 162623832410497778 77481577291910730 193728608139813498) (.w4 17804299714887890 256071862214263006 63968751280524758 11479599433845642))) (.seq (.seq (.w4 121107711897569902 286050124156313898 27519025970746026 287924534007758922) (.w4 287881511073682965 117450435674312234 237497786760235406 325740161748377914)) (.seq (.w4 109004464233850714 55523535767930402 115621028720223310 11480909597450890) (.seq (.w4 116753207746959550 331368093607070870 239439594199518442 127441796491838266) (.w4 25862633378617346 276910098787279001 110553439623122326 167975292773535014))))) (.seq (.seq (.seq (.w4 122336850963792970 232568860687148794 115619409389487226 194570013709074583) (.w4 54536754107848922 382595087729623190 33432328241089806 41165970929550530)) (.seq (.w4 492587878912906 17944031913377814 17803852787417606 325597504321946090) (.w4 340094131352048154 286053787805493082 167271601078865014 103936501470270118))) (.seq (.seq (.w4 169950479417149330 27514258538042074 375559166852268358 54960929213451510) (.w4 336855794793784522 158825805705711386 32415186662532942 235528024366711502)) (.seq (.w4 198935418466274782 243969456226239290 17803848475279374 86064558293975530) (.seq (.w4 385839072183395366 340095243823549486 325740406478153062 168120600107099994) (.w4 103939482327256858 9259 0 0))))))))
def a19 : List (Nat × Nat) := [(810,10952996420325149940954807348445208),(1289,14909345981530594220032940341465274885165793173222286619639366492126306335),(2618,67145725388456301769609816997682134000922326073588565379055113227996061776530438359154695),(1423,544493662643942048499353723999681029603356),(2699,281787034405080209445589800213089526169628),(857,281787034303673121650153983519774522851356),(368,42205585329073993059030411518484537351),(1409,314473343563545088966877454358),(2271,14909221376531089252321977952983383662156723400024983196823848873123127373),(2480,579416391022777169400566382650),(761,4888640136312533093453094383132718),(2693,11430640046770576849194532043090993608654844411634017141868428135397302279),(2742,180358986803380122353817388654159590107473064495628317),(37,6071492507058632959159113460188742922695653416630008473853594369024542495885981122581),(2314,20293747568219106180600813165971171552368238619406756642706719101854443037951206681206602886080274900567879557132)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 55242790731719721 115621028720223294 11480909316816970 116753207746959550) (.w4 331368093607070870 94375139968093418 160942278613241558 135602234407330066)) (.seq (.w4 69457681020687790 97604169236547462 20206109700458302 135885148471365198) (.w4 375568804910801962 136027908694546082 75789218449396130 169950479417150490))) (.seq (.seq (.w4 354025991626363610 57917554565654210 386010626070488194 130115508126154917) (.w4 295623121032128250 354458168507042886 54959855513964314 326442290085438666)) (.seq (.w4 328834909079409374 295656630207057130 130115508126154917 118014876038932218) (.w4 53696538310682446 368948288768478491 103234549161596010 77056886746718418)))) (.seq (.seq (.seq (.w4 361914523815841250 158826407024985590 54961161129232074 55241777086538954) (.w4 2608825570894910 93942623846728462 180816038261229166 310537493857898149)) (.seq (.w4 4574206772972754 162622170160113910 158544596990762094 158826406853151990) (.w4 38635900257373066 101684602803257670 334999584048220302 300689107853186838))) (.seq (.seq (.w4 93951003117291662 276875001333089902 69457977148114446 196401233147792290) (.w4 115475996462617054 500026542856730 18230476166725650 97608124717662730)) (.seq (.w4 336855653088821738 43426691461743166 132225973783045158 57925255529042962) (.seq (.w4 203861677266904922 158826406851449486 68197425659841418 109004021627684866) (.w4 169804966177736226 116322414207509130 354025991626362006 349099690029679690)))))) (.seq (.seq (.seq (.seq (.w4 286335627922811611 264519740949601434 116753207760988206 2607103238409334) (.w4 354451008713327374 366242868587078282 97603786850509842 118996263165690334)) (.seq (.w4 54960168958232130 55242790690038986 169803329649452094 354450983035013962) (.w4 97604169221445423 208787553949783746 163893798200221994 109712120178346382))) (.seq (.seq (.w4 169386305458867150 354459143482838338 158826406851452866 109003265709377118) (.w4 55522681069438498 115621028720223310 27514258736620170 222868466487732046)) (.seq (.w4 116753207835427914 331368093607070870 75472659008522874 69455782645139694) (.w4 170787005914092550 57916901852779262 171104313800591410 178816095088217481)))) (.seq (.seq (.seq (.w4 363738433173524074 88881318250612818 128567528939652926 286050583949286750) (.w4 158826406851449566 38633280222071958 311103883817979554 266031102499301198)) (.seq (.w4 127016573473326290 370501228797955254 128565948405844826 115620693681186638) (.w4 102291786663530146 65233945620450949 336862486382314298 121952154060128830))) (.seq (.seq (.w4 287319544608268586 238763775477615658 67628497159790498 135323117495455062) (.w4 38632790800926702 354450824021476110 316874017973801374 158826406851455410)) (.seq (.w4 107456154088048814 68189226824697370 109004386699905026 85077553624057378) (.seq (.w4 169804966178260522 94374521458467466 101025136381725930 258608212348574889) (.w4 73819164231927874 169804966177736226 74424982212905582 114498994342273765))))))) (.seq (.seq (.seq (.seq (.seq (.w4 162205403530462342 43422400896765198 324056491789058050 29774304818569366) (.w4 64811359646974258 74383510070823314 158686356751066970 166990216215338946)) (.seq (.w4 54961161184022298 328842635675116746 118292726183038186 77061653012252150) (.w4 124204765569419314 55249499700666574 169803329649452094 27380602476923502))) (.seq (.seq (.w4 126177268007898666 334324268244734986 86203457848018858 113506775175728546) (.w4 136033599578114866 331368093579678114 169950496597280342 133640899149501146)) (.seq (.w4 57916343442941774 100876474662593666 323770429530118589 354451206387076166) (.w4 180464444745646654 186269808955565342 354458168520540630 180466330012945642)))) (.seq (.seq (.seq (.w4 358390644817601822 358426748589509702 127307368309657197 358391744588746186) (.w4 189644764244541778 77479786298938542 229337185547386886 117594913957545118)) (.seq (.w4 276619535742346278 294353361240795774 354458168507040318 116750476259568050) (.w4 158832290926760618 54961161098432214 327005248611361994 115619396632515294))) (.seq (.seq (.w4 53694231670623030 323911355001841346 70161454194822518 77064772303394962) (.w4 57211556482983758 231835238608473518 126315922632278486 33009939740691526)) (.seq (.w4 325606867445686222 382739415918379010 20204812530687590 132085893230431794) (.seq (.w4 354458168463133490 168116116279857566 56369442305675034 331368093614147274) (.w4 57916343442941634 100876474662593666 328844603012876353 169950479417149546)))))) (.seq (.seq (.seq (.seq (.w4 237464737970719978 122796703539988882 229378383097433682 229343219969886273) (.w4 54968024743614654 326442290085438666 229372103633474270 106330520459745885)) (.seq (.w4 354451206388518298 89164162310056370 228244124953152214 114215221366954509) (.w4 297594927480507942 69041940795295898 124344201682691810 136033599700277590))) (.seq (.seq (.w4 331368093579678114 57079013756177434 169804966178260522 328835132313504366) (.w4 309555895198649578 336862426461966102 116752563679464626 331368093665267482)) (.seq (.w4 169950479417149330 116329569606505178 29203206214756174 121249372871132686) (.seq (.w4 221311841769166858 354458168484898818 101684581294869102 336859079377256754) (.w4 326588632551983946 132085893188496086 354458168507046262 158832290926766514))))) (.seq (.seq (.seq (.w4 66922541928746710 75797250031029130 116324720602711586 100989801649214170) (.w4 118855147692002099 296468486566781054 229614356898454710 293517921127304414)) (.seq (.w4 381328553291488842 116750476259432130 169804966177736226 103939482147689098) (.w4 64813142011872794 375565849725046062 311103896698948434 354458168521467010))) (.seq (.seq (.w4 33426560100248151 12880948400816542 119139740674228934 76642637272910062) (.w4 297169790154902710 381331688672657886 374998149538842102 375561619310970930)) (.seq (.w4 158826406850664098 55241777086531474 327005248637445182 86205240091415262) (.seq (.w4 354451008813205298 116329569646486154 119276449726376535 82827630471223298) (.w4 209033974213446978 120270910583409886 118607190495923498 0))))))))
def a20 : List (Nat × Nat) := [(1215,321802021357225123611600965772030670175061896079982622),(717,579416391022777169400566333469),(528,1557204808612314280346672723453790054890131867353227837456),(1583,188590803732863690105904250580586536809157696587792400),(1259,189339092571200252764313365814371536998021398884892688),(1621,154147450979886022415311007),(716,4888640130871075443922878377762874),(2709,23112682198630018603481473600064874833565530308636),(842,10908674389777892590413021230174155835106038379430817411584117889088871137131158847304313180870963169328918413970076432728072)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 40744780632100137 243125173031994410 276619535742346278 273816463985942158) (.w4 228209516057658186 114349825930237634 120404565628103254 375568804645244206)) (.seq (.w4 203866981551509914 136027912989643406 331368093614150050 326442290116364178) (.w4 349108834048742110 133633795071747202 296431413360273230 37507784332483026))) (.seq (.seq (.w4 160100311388590594 324056491516560594 29774304814112918 334323542235087154) (.w4 213854747620348662 116323457647061410 166993759602413978 57917004921769754)) (.seq (.w4 123921104523823506 354458168702864726 62982403360200639 292392540973637858) (.w4 125617655201997834 213854103235668750 333486410196259422 57916107186046554)))) (.seq (.seq (.seq (.w4 135323117402394050 115625340803156786 89862628003358402 62700632041130090) (.w4 61152481015564462 54959675029131942 331376378813812506 94369667978568834)) (.seq (.w4 116330995576022862 94403748533440930 212868116238640225 70589580856993382) (.w4 125476144670377778 67486230637909310 74241827645884974 132507594532653446))) (.seq (.seq (.w4 134343177774899634 79344339181964954 128003097222651049 375568804645115542) (.w4 55100412553268354 128846951049241447 55523256587980482 354458422155216422)) (.seq (.w4 162485271377717682 354457094797991822 162520074383724962 301678818598264857) (.seq (.w4 284219660557812822 125190057078235562 108866655905057998 286053792282905390) (.w4 327290026659876102 164877517748507354 107886088817020054 56086932145505834)))))) (.seq (.seq (.seq (.seq (.w4 55663379687605814 199360911285921850 218499097569987006 70650071816278) (.w4 6270289562632198 284219660809732534 203440096131490218 85077824000040438)) (.seq (.w4 116330591570560554 79309154691125666 354025231520311130 106479413126464586) (.w4 136031456298470906 158833716880545430 133633125042818310 77064603712202586))) (.seq (.seq (.w4 100700922412076598 92678730955695962 196967919802422935 93947455508780578) (.w4 74247978017950234 192147867952023710 213577223973702922 85501990792793490)) (.seq (.w4 68470860590025934 99997157388912378 55241158596036378 75789454685046298) (.w4 69878836808327314 203440096134236318 8092905960970718 249599926354378762)))) (.seq (.seq (.seq (.w4 165024435449563198 327287896155426054 164877517748507354 38643244546198678) (.w4 79310533282172058 318886781240674938 4440263926947157 351073133001507542)) (.seq (.w4 93945711804614334 352762566918474902 14852707981493951 70375218289414) (.w4 34032017347510782 167274096313701557 33996747340452486 77479846379717330))) (.seq (.seq (.w4 129271435412573366 86065035131161670 108867411754683598 352762571253025746) (.w4 107878233421055554 54818946130183886 354458422155216422 116750476259561890)) (.seq (.w4 327290026659876102 164877517748507354 38643244546198678 20055485253716667) (.seq (.w4 230461341835267594 86062651434403530 108871006771023054 93953090682031058) (.w4 169809767799661358 113369078532745650 364271804875867766 207484758061680938))))))) (.seq (.seq (.seq (.seq (.seq (.w4 264942206736204346 27802687072966582 90851922177887854 61152390846155658) (.w4 112671163503412802 132928690275159190 111257121765304154 23294573364712350)) (.seq (.w4 238342933335049070 356280681098873274 129981071353387414 199357235784915574) (.w4 68048983027943306 165017756722071282 116330995404055638 58198415431635534))) (.seq (.seq (.w4 18089867588077630 135883322760299170 87611914802243290 77620163043723886) (.w4 352090925633218 249599204761207970 158826406850661638 38637399390227130)) (.seq (.w4 354449784966676554 349983027386845818 127297670262232241 299949825035413326) (.w4 100004699349780030 85501990792793490 77618857605139662 211353437277890)))) (.seq (.seq (.seq (.w4 167267778406842378 96622507142749110 2604822654428006 158833717058931862) (.w4 94366906265571742 123326184114949846 354450686660381062 169809767799661358)) (.seq (.w4 123396624578062770 57211474842429497 87474480377563242 124204271714895482) (.w4 168679036069258147 9219347024909410 301671276816564230 113224518444194762))) (.seq (.seq (.w4 67209179465584406 336716131011463714 158686356731013178 163753069300096962) (.w4 164877517748511830 303222709035933706 336754472462913018 57915454343944349)) (.seq (.w4 336682042964379710 70589645168125742 123360465255729310 163753069285282314) (.seq (.w4 133632665565602902 164877517748512602 12883167946312314 121251863948624442) (.w4 123217803508783510 86492921302945366 202456819093933262 97742196400398902)))))) (.seq (.seq (.seq (.seq (.w4 94789981969648206 38070764096654094 55242266696815250 249324077799907878) (.w4 103940856496852762 103382742687222682 100700041696061638 163753026364182162)) (.seq (.w4 101404227545801814 354028590153011930 158825805749233498 164877530408096158) (.w4 123605120523767046 91694388643043374 91841066176027778 239051886191906126))) (.seq (.seq (.w4 354458168538243490 363845636822477234 71294243386763106 119560059382992358) (.w4 55381896099072110 362330336711738946 128004450216382234 46091988184704858)) (.seq (.w4 25403350737289450 182047800321180014 351635327034263682 170930887368445082) (.seq (.w4 116745652932384250 2607103225172698 100418515086936878 55381896099071894) (.w4 168819464279500858 117313426289136330 375565823991809098 354451013031372622))))) (.seq (.seq (.seq (.w4 20337037695553079 169245331754257586 132790976528716486 118439313190099634) (.w4 55381896132892122 11333519179458618 119560441319070850 106471429746395534)) (.seq (.w4 158833072813837334 316874035153670558 132509527469396526 38637472216066482) (.w4 53273164911971118 125048782596024114 217092779211040906 165018607354054794))) (.seq (.seq (.w4 104218427355761474 56086098921850410 158826407032325686 70572981789015) (.w4 378098905364371194 132232033641505182 95074180182774386 56085592164600594)) (.seq (.w4 55381908969162282 110975660935030842 131238814084563266 354450437583342914) (.seq (.w4 163757737929544098 79309618558084182 94369517604776370 119595759131099210) (.w4 353047044052029065 195030588884979478 0 0))))))))
def a21 : List (Nat × Nat) := [(670,70729539919772603686592570),(431,90473392490782544006038567980343671653794114044746732554997690588232719507468),(241,50015611063551481373904810345786318884),(585,14463148179829051269257),(876,42041724009306832287988753011766198300),(648,39050535018858406583922268615319052316),(563,4888555942484927081999610447134778),(941,40047760249369197636662767890830303296),(849,42041723922640448632847595351931568157),(1385,4506035648587455009400562891253943062578172048060286800811784817383983284165753858783089248051206)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 298158453001229733 165019736759538466 55241137120415070 55523535534622238) (.w4 158826407032325670 128847517911943606 220861403680804546 191901979943829650)) (.seq (.w4 3870562288205838 177682275197190378 115344024890579010 112524825298805018) (.w4 217093999028936182 116745296501213238 113368090676366598 132930588614393930))) (.seq (.seq (.w4 75937081240650758 362330353892132690 354451039006560026 217127607360498098) (.w4 178244031155739397 378091732998750314 301677431295648158 120402027481203010)) (.seq (.w4 354458168415554886 117308774763538866 367363678701816442 307443845894834234) (.w4 322925467935378994 318990350146146074 119419764041256018 354458168506912178)))) (.seq (.seq (.seq (.w4 163757737914732962 375562031546049622 371445181907930346 118434734892975566) (.w4 100140141265751326 118292206256721158 127307776430213919 353049986095055730)) (.seq (.w4 174447731135031074 100139780485228150 165019547782415462 103937411880517702) (.w4 100418794532962606 55944863241276330 170508683449145190 55381896103139166))) (.seq (.seq (.w4 125896948397713466 270710236098533770 327287698586929290 375563019338715866) (.w4 128849227333838670 106615928668530522 62709643011362582 55241609586347038)) (.seq (.w4 55381883308541482 238061612976378578 66922426126372346 76915294643619354) (.seq (.w4 101406207350606262 375562031546049622 2466962796383466 76959026078616926) (.w4 250447800209840701 10626150732334694 55384043797022250 302807763918464266)))))) (.seq (.seq (.seq (.seq (.w4 36242250751869506 120404711865385030 119560261019700930 169809767799788078) (.w4 354458168486989494 158545627611212210 94369517620892062 76220270015580367)) (.seq (.w4 91839884910070598 131526478152666686 353290325038669762 77055555207369730) (.w4 55100412553268354 128993980584727555 99715412037145602 55522650752617466))) (.seq (.seq (.w4 364019203752789550 27514258535950394 163757737914083150 354451408292750422) (.w4 119596712392468914 100284593752579253 57921201128410582 375561636355443274)) (.seq (.w4 11473685264927978 101406542331840718 133633125092362862 112947887199201114) (.w4 176557406195095114 221318198127961850 14397163148348014 12877495374119342)))) (.seq (.seq (.seq (.w4 32443841535220854 260722951120947354 381050273770049070 128995904733905614) (.w4 330810430778969158 109143642451806466 127580403752831890 180216048254780986)) (.seq (.w4 364019203751740982 354451515789748282 117309732541108642 354025991729515734) (.w4 106471004558524742 163757737921677710 164885428886643798 351073514374925546))) (.seq (.seq (.w4 61300292465397106 55385701425155626 375568804888782954 27514258535948226) (.w4 327606818893539150 298726239315496305 17247469928390874 76212964401549762)) (.seq (.w4 96338090072283778 184156680791328458 160943314557019754 18085169189427690) (.seq (.w4 71620734681554 241858647235035146 330808270456691546 108863696465759558) (.w4 117308259485946270 354025991626362006 100700093142991946 327290026659875650))))))) (.seq (.seq (.seq (.seq (.seq (.w4 354451442617750234 94369517604776370 72978355650202951 103523123900647446) (.w4 79172716576708870 107878465328842970 55245054136485998 353323158931834426)) (.seq (.w4 55381874609686046 77055555475941482 163751716395229734 93951943900860978) (.w4 354451408292744002 116745824770533810 113367485099217486 79305925057774350))) (.seq (.seq (.w4 189612230923062062 286053787913618934 163751341716902538 316881581246982526) (.w4 115476013577211630 57774729705624846 68758082166390794 91836341754987682)) (.seq (.w4 239051886167661494 375568804673823138 2607223656221930 100698022983700182) (.w4 354028800551357050 346014171732216014 107454775365010990 6691620351085566)))) (.seq (.seq (.seq (.w4 168118357993791870 33151497495707654 2607103278646186 135713943219012366) (.w4 361907441501668046 107315949188090950 108863696486205838 11470945074751322)) (.seq (.w4 327290026659875630 164877517748507354 354028731831884914 106189727156440851) (.w4 55384236841307182 354458168750582334 327290026659875630 164877517748507354))) (.seq (.seq (.w4 107737383289327378 109708112927073618 19779404609949358 253117646381318154) (.w4 112240975326026678 93950092591568890 119557112976706370 133635092172318554)) (.seq (.w4 354025991711821062 214522766347927878 55522616511498350 364019203751749434) (.seq (.w4 101404798831110202 183206805802257006 199357214276520353 84936712952549990) (.w4 97603134030155542 293376174392149530 125892395805509438 73963140135197722)))))) (.seq (.seq (.seq (.seq (.w4 116323466240001658 113367575295102198 132082483191022350 286053044715981634) (.w4 303226135480215386 78467116761715106 32443502225198702 108307597031312678)) (.seq (.w4 125892661976700122 17526685751646786 165015175653949930 2607103238409478) (.w4 327290030954840846 375566717322334938 354025768439188714 109152739221244886))) (.seq (.seq (.w4 54960422353307178 204113011426526742 7389708152144610 4574206868524326) (.w4 89157201195502598 168114771997952726 277473164790665894 135883739470957598)) (.seq (.w4 158833313356645926 113367575333638554 11471284295106634 256223414692417258) (.seq (.w4 277509946764100158 298717881055252077 69455636391856494 97608124875213394) (.w4 29066438258265046 19779404689900362 41732507145930558 249599703212954282))))) (.seq (.seq (.seq (.w4 112240975268482842 214554917564128974 134337963556407918 27515357952675142) (.w4 354458168518705226 117308774882021794 324157269776730746 128285994043384282)) (.seq (.w4 375568804673823138 364023012564901826 258581060837255226 92686466093485046) (.w4 202031016083007594 108863722235694126 101404433508273150 327290026659875438))) (.seq (.seq (.w4 164877517748507354 209635861300156015 258610548686918262 169803308124671458) (.w4 166327343862189618 11893110214830669 351076543205412466 90004615334662774)) (.seq (.w4 132226896898754670 109708245921498658 363034041333524282 307584132349503546) (.seq (.w4 101404227438841394 354458168715055834 112662779751239382 324226868667944262) (.w4 340375378848983161 68787545642046730 0 0))))))))
def a22 : List (Nat × Nat) := [(563,596747551572772493249154121786),(941,328071251962832458877557906537078560505885),(1347,3568530311475299721692368495017744711870054407),(767,18779925010248971706555),(1820,794789545334449087366677504029),(964,23112682199991148071202374118573886232514202558493),(1301,180359078336798319789435104708525722519345857332363296),(849,4888555942484927081999610447085597),(2586,22016500220129974555991757563206510238682795868206),(2303,42041723922640449407664897891812982830),(488,28023507862563275775456501418097057111768501616598217887301660)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 336857809108797345 123639861405878834 131528428007793074 116330995576022862) (.w4 32688380942294978 273805687685972906 122937990797525710 86064588446436422)) (.seq (.w4 108863722262825362 115626663658195966 316881259041065774 375563169859047982) (.w4 249709273115200746 13448824700339614 2182335210127934 275111452514124214))) (.seq (.seq (.w4 115337745750363813 275075026924538858 158831461873418678 29626880158532158) (.w4 308148766130765826 99714209211288206 169809449871672890 55524231598378218)) (.seq (.w4 371944814563624486 126317588793465277 131952182256412410 354025768394368858) (.w4 12881419866178474 219490861363434678 39064563922439846 168118448405939258)))) (.seq (.seq (.seq (.w4 371903904818205330 273805687802363906 308148765925777582 107878465340508814) (.w4 55522650752616142 362330353892525614 100701253039886750 316873322252403262)) (.seq (.w4 375563169859047982 189506788467870954 94366906458245026 294398458253741782) (.w4 221735398436708149 353950462313010 57220069059530210 92679787400332910))) (.seq (.seq (.w4 163753850989650094 68755445244432946 354035045521490494 158825805749233498) (.w4 164878045946122654 119558916659809542 53696413626573823 75226904219294902)) (.seq (.w4 54959675048142602 55381874608899626 169803308125064426 354451296534334274) (.seq (.w4 55242180987099099 57220876815769918 362332089093523250 77055555207370714) (.w4 116745296711323214 214873827331609306 2181901524737461 336862937517859574)))))) (.seq (.seq (.seq (.seq (.w4 10775671393689258 114357938957521314 351073548683805246 32721828990619026) (.w4 129971072674370662 85921875425952586 309559319161670862 68336479587075882)) (.seq (.w4 55522809677022822 163892333842859558 134339114818015790 116330995576020930) (.w4 125856370823463486 136025568095438762 163754624075499214 124206015656432178))) (.seq (.seq (.w4 119566389940129450 116330995576022862 164878045946122658 119594101031898374) (.w4 354034397164670285 32414701491136346 125749583890154190 354455437004836314)) (.seq (.w4 354025231522408882 227365257698443590 354458168604036450 351669596799145667) (.seq (.w4 354028645933190454 232572325645625178 41307606307117322 8514620193708806) (.w4 182047396845125854 197949074886955762 116746585201518346 11471284363266882))))) (.seq (.seq (.seq (.w4 256218513975872666 120552462874250502 25266306014225406 197669690533056042) (.w4 351638531044612238 120549477794516522 75930939490502642 115619426869258062)) (.seq (.w4 32410724095697918 354870347865590966 118997182206246922 92683253496218786) (.w4 193867584625649722 354458168423814850 324191899058113798 25263368266943278))) (.seq (.seq (.w4 124060733799079130 204987774708944334 86064588446436422 108863722262825362) (.w4 354458168512285694 327290026659876054 116330995547837146 172723358664168014)) (.seq (.w4 38644082068620374 301671173618074382 2467748911588618 158822893559284742) (.seq (.w4 225394941615769078 224128390959535602 123221561710152094 259875588381420122) (.w4 308148766203381238 57635044554379986 55804465050487802 55944850332517946))))))) (.seq (.seq (.seq (.seq (.seq (.w4 311110399566874150 2464012019761494 354028426981609010 115620689407190874) (.w4 169809767799661358 164877517748511742 135747089718414126 311110399575756563)) (.seq (.w4 135744951800759302 354028225106870846 117309539267454810 324193986609353262) (.w4 107352550905555378 233843344916021357 351598975503762438 106610191587157830))) (.seq (.seq (.w4 117305536565546774 327290030954843350 116330995547837146 75928242206872142) (.w4 311111275454334506 354451296795168094 38074827134633375 243406746718637298)) (.seq (.w4 777309706589382 113086718810718210 53693016110858362 269730335170430950) (.w4 117308259367194106 327290026517400790 164877517700666074 67202517928838150)))) (.seq (.seq (.seq (.w4 169521635537782610 362330353892132454 120410415315495346 269769397795891022) (.w4 24986751781901673 127299160724934034 193023804069972362 124209065105884970)) (.seq (.w4 101410090001040798 164877517556884566 158691699621560662 20904355603350534) (.w4 169520621921440162 362330353892132454 120410415315495346 249708663406012250))) (.seq (.seq (.w4 254242279485674186 305189714051661934 301675979684258206 20899884530214154) (.w4 132085807168291846 79309223564872682 158545627832985422 117308774882021790)) (.seq (.w4 284230912343247482 210057459628051954 285487676687591482 54960302220445218) (.seq (.w4 76774557176370766 128569246912154038 117309728246278578 106471988278660834) (.w4 131804705931332218 76818301218918150 244819511751147781 289427115107491762)))))) (.seq (.seq (.seq (.seq (.w4 303227592474698110 354451455526900130 284265346098339778 40332124503611049) (.w4 39054792612316294 30900359458914306 375561949859221126 286053787805487522)) (.seq (.w4 85782379027303670 354449784762994338 354025231520304306 121922330898924618) (.w4 27803722351450274 163899609438817470 134057639841305130 164877517748510658))) (.seq (.seq (.w4 125612286464559738 63967609001676546 114773940826185435 213575909876376674) (.w4 113231789805079946 79730203150846306 56086485476902902 285491061094417946)) (.seq (.w4 54818959074200650 362337496680039974 163612331997596626 286053036196701270) (.seq (.w4 112665391090969010 284223191056976314 135323117370411142 132649160934231302) (.w4 288408715335108814 129796092483536178 221875130849367558 110694159936327302))))) (.seq (.seq (.seq (.w4 23718400753472818 495559820247666 167267782935775594 249599926505509518) (.w4 69878578956668698 284223191046097338 163892054441791906 134057639841305130)) (.seq (.w4 116330995370368962 132647700645352014 354449784762994338 59186055131662470) (.w4 227787346818959014 31181091054355590 230040838640043110 135180408503470678))) (.seq (.seq (.w4 285491056901948970 200631501045566538 362337496680039974 284223139518024226) (.w4 158685566207199366 131803907096775926 327290026517401350 354449784761815770)) (.seq (.w4 116330995370368962 273912680777847374 71526283811550 6404751900737758) (.seq (.w4 264525762538576026 38633280222071958 24981893393908038 197392146524606058) (.w4 5611 0 0 0))))))))
def a23 : List (Nat × Nat) := [(1954,42205565034280152425707453421573218310),(1962,310371915205536669289652706622636816703519),(2498,1064699465815123712292102070318),(856,585324721375344359556009267078857679577134),(906,614078712418140880266083115054),(2710,4198815353074183755203936369483793),(563,72845160104098204742328378),(219,6288304634823919630221218282782742),(545,495228004874509828322887204922),(2247,340302972105048731288581696647032048181277),(1402,450216410259344211058077250792312273280420310394654563529382906577751623311034495334162366493)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 363739532681483753 75930471342876602 55381908969031226 115619095935914578) (.w4 286053036092888114 11480909316818998 354451386779503070 82122444333950907)) (.seq (.w4 127019077318413706 17249682051634694 159953075618387286 194440516248866014) (.w4 18086371436201278 493833199747538 41448468073742338 167975322726892706))) (.seq (.seq (.w4 136030391262450318 53702272099355766 112664450532707618 158688830632562246) (.w4 27514258696768774 109148550464251726 55391121673882918 88884453542270002)) (.seq (.w4 39058787047378502 76494700388656986 114916121639459342 145738095184906638) (.w4 146301071014957094 147286263498740350 148693681333276774 144612332823056526)))) (.seq (.seq (.seq (.w4 143767942251745454 142923547385598150 142079148224483558 141516224040210678) (.w4 140812549482680590 301112561603776790 139968176091369774 139405234727363642)) (.seq (.w4 138842301953282386 138560560700658450 161078966849442142 382601985522605546) (.w4 16396890249563994 153474241917288678 168112203426500774 249599926471037606))) (.seq (.seq (.w4 112240975326026670 135462811435083834 316311338419684438 354025991659917522) (.w4 136589909432406102 158827334534631202 106472640989827666 169809767799656198)) (.seq (.w4 76777331560360370 131804581366269562 117309539342946598 286051365421126706) (.seq (.w4 154505394805083862 55103788361522357 136026319738447062 29767188053302470) (.w4 286053792062965238 10771599846477046 228069985658635767 127019545373513202)))))) (.seq (.seq (.seq (.seq (.w4 84524168325826742 105062744887724122 75930471348374558 55946735823160890) (.w4 354036209660134950 115619976394116330 133638974839264306 89016790037628982)) (.seq (.w4 79309498263605002 57220059367057242 135463176184046943 85082265016141302) (.w4 289428334982661674 123921989477804090 239611125224509734 106471489943834182))) (.seq (.seq (.w4 169809767773179554 286059762031202018 164877517748506326 276163917934430842) (.w4 158833059960393498 114357939139841762 129832959594375951 287316572574515918)) (.seq (.w4 97608077764660518 380487933769746918 375558827352988786 134057639662522962) (.w4 354025768393318338 164877547824680434 109143595160512346 380530041585600042)))) (.seq (.seq (.seq (.w4 123921989224438333 55522990056745534 163892935138280998 134057639841305134) (.w4 125611758497374146 354452396086340366 55805259749960255 373596598598043310)) (.seq (.w4 58198200731240794 102107038588275274 63967131204422358 364160327791871514) (.w4 69455851275359426 86064936514817418 130818611515959674 115476013313232650))) (.seq (.seq (.w4 2604483211367694 327290022222433430 20199379719230170 92679061372610382) (.w4 65234091714350818 164885802507636386 158826406851454810 33285019671135290)) (.seq (.w4 117312313707528202 335449910362407859 125619819832217026 117307039503166222) (.seq (.w4 327290026487516934 354449784761815770 116330995370368962 130785309410267726) (.w4 31034916255631354 263674001675190862 118439308843886370 362337496422621630))))))) (.seq (.seq (.seq (.seq (.seq (.w4 10634977049251610 158833717058932210 286053036196695814 354451287999054854) (.w4 380906860650594607 11338583002909938 76353542915294282 74947971824422338)) (.seq (.w4 79729997128214282 85078652919678966 54959700809812078 55946765990692394) (.w4 289436770239710742 106472945898694714 169809767799792430 2467937708747186))) (.seq (.seq (.w4 163751733489772366 87473900384094598 58901518775027766 128567773950447330) (.w4 379327718382962894 163892956545752194 181905873090314542 116330995575623238)) (.seq (.w4 134055337587708322 163751733489770434 131804705931333334 87514350333923078) (.w4 55244646397713589 178219993628739102 123922813808614350 365286824857635162)))) (.seq (.seq (.seq (.w4 67204747085417078 166004920558487082 301672496642331242 322932348588729558) (.w4 87471838692712862 158545627626408326 106472945898688926 169809767773179554)) (.seq (.w4 116330995512315618 354025227207643726 79310571994547206 289392567582926682) (.w4 316311119408990610 286053036147808574 94368615676054482 163751733489771146))) (.seq (.seq (.w4 354029230359382222 58901351438651143 75930265243028978 128569246909532214) (.w4 311111275757110822 163751733489765590 94366906281168546 133638975044527950)) (.seq (.w4 38351161271421563 128423909473985130 103940474379376330 55242240928319178) (.seq (.w4 331652012381638078 106337856492218238 354036656081669074 167130610105919922) (.w4 136027912990298762 133915106831704098 377005394132541378 117586182276717085)))))) (.seq (.seq (.seq (.seq (.w4 325603796629259426 20345412784426206 135046877998547830 107455385469916986) (.w4 54959675063077770 375568791975044306 166990216254393578 289430796045193874)) (.seq (.w4 286053031846939014 307874759958925730 327261350271981922 100700922161599962) (.w4 110976691797299790 307867342564298398 116330995576019298 228666114105352130))) (.seq (.seq (.w4 1337119986753077 304627202184773634 245911903544607018 366802008725193938) (.w4 67205700595287986 68329852396701286 95079634844976682 125478528313919026)) (.seq (.w4 6695842258331482 301675734991307842 492823878767574 33144698562478086) (.seq (.w4 27514520757928874 272823450222921358 312658039157228114 331516484943028246) (.w4 99714986636941302 104219200441748410 54959700799196910 55944850591254058))))) (.seq (.seq (.seq (.w4 354036209691854358 286053792302573402 343726304747923742 88457606762793234) (.w4 4437214786293346 76646106071978 71010328654974338 338967149195233242)) (.seq (.w4 328701537418677998 203863090513127246 136027908694413966 134338019416024322) (.w4 328732435626663874 220746561031609 180640670148921826 131522732668296226))) (.seq (.seq (.w4 203869069024235242 168116056039428750 20899592330612506 338553693071845198) (.w4 86213155870934962 107601680576221902 57493856091704286 88877714959173154)) (.seq (.w4 289004507582500334 333338994119877758 116330995575623230 286053031868698266) (.seq (.w4 9789666370889562 20199319506322190 328728488369529258 328696177272231405) (.w4 302228486 0 0 0))))))))
def a24 : List (Nat × Nat) := [(2391,4422092718621647707505834102734987),(2755,326708959298888600984899733084473760538655),(2654,2843689417618249745714730018957304183118053406),(670,7379472316796966281274),(1624,72845160104098204742058042),(1938,316951037916288993596841123857),(1147,10506714058406686193940292100521995),(419,306288361906681040994914763994570546184204),(632,2854775811316512357607389886036647444171972625),(2368,2854823456497729095110496258184701338204979246),(2335,23274220356538614530957341),(2305,13915538337254803633825082139020845114294877653404620657026516105159843871)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 328131818782133777 99715412034790606 99012003575565242 55522616393139762) (.w4 365848773921539630 375568804881049658 319088744703528170 113645820662844706)) (.seq (.w4 158823928625439550 112671163437485234 365850333044180503 89160164863972726) (.w4 54821080993303842 286060406532548006 17215507857221918 106327715953839310))) (.seq (.seq (.w4 159948158000759222 388791462948441838 10494089294847454 286053044978257390) (.w4 354025227138574170 383553051192009118 367962267173854142 11190316200561218)) (.seq (.w4 365848902769772074 286060406532548666 302807510189015614 175968210763190690) (.w4 15551606529523714 11196118767961298 302796781377232834 158826406851449510)))) (.seq (.seq (.seq (.w4 199783335428133903 116330995308497662 199743732333480622 98876119357392754) (.w4 55523836417215206 16403032116234102 41732202203251250 382736503905394090)) (.seq (.w4 2463522482366898 167269930428737358 69316148773064474 131523282684157406) (.w4 133638974839134562 315852224916687482 123639998916790758 289012642508379150))) (.seq (.seq (.w4 133920561670727078 354029165729884446 133638974822754138 128391874585102970) (.w4 354450712453122114 128390044821032170 177297489407054766 176273710716099229)) (.seq (.w4 6410945514374166 286053783390593294 136027908694543478 122345148839039394) (.seq (.w4 368947326696759258 101966563095550674 116330351278100050 93945711756776154) (.w4 52292920241784430 125750575829163942 163611142321933570 241587158114831570)))))) (.seq (.seq (.seq (.seq (.w4 73819164446497998 131100773713906514 375567658007996250 158826406850663054) (.w4 105626656935970506 75789338958693914 169950479417150374 328834909008761562)) (.seq (.w4 94369895754172482 131135704690659030 197528533367334829 270291339611281710) (.w4 286619813151448574 316875641299994674 112249608191939290 105626656935970506))) (.seq (.seq (.w4 105659577822284398 96196704018703217 124344794448956079 322785430394572194) (.w4 94375302886658990 158832290926762338 331368093579677398 55242666148169730)) (.seq (.w4 169803329649452094 297733915883572970 110839020687656922 131663736701789142) (.w4 375568804649045554 169806756962963158 54961161128060034 93945711706842314)))) (.seq (.seq (.seq (.w4 12883172187672298 64815177811562006 10207245442942554 317441086534519966) (.w4 205277306957405086 354450712453123838 167272726258323870 61154516909756186)) (.seq (.w4 93945711907112474 116323633978213998 354028353874758834 12883172155824482) (.w4 64815177811562006 74146281358938 243971904259162402 354453628660163390))) (.seq (.seq (.w4 167272726258323870 61154516909756186 93945711907112474 116323633978213998) (.w4 228638853842275506 114349508084540167 117586775182835991 325597453080395786)) (.seq (.w4 158693198311791542 168116034564592350 235278512633745178 235246506398649853) (.seq (.w4 70730215368362670 133635092190668634 57923589009901422 20199379494577282) (.w4 70762749774728102 322784812048780973 57916678422204062 94368564343809870))))))) (.seq (.seq (.seq (.seq (.seq (.w4 116323633978218850 375004029352053671 253397966021132294 119979028817449842) (.w4 354458168604298818 167975288486434466 375035069092139690 286617399195147825)) (.seq (.w4 294634166063664274 38351083688624354 11193799551030130 375568804656907022) (.w4 168116026008996982 103936385497501466 20899592269925454 193729040845875022))) (.seq (.seq (.w4 16824376959763210 5985078015760078 9077711897035826 211129855313874) (.w4 4153081155616770 124341684782170234 175155477337415762 375558307996441634)) (.seq (.w4 167131988769968538 328837292784554634 54961161128055202 2466455961806026) (.w4 133641062337675858 32412480939566926 173881336539710958 33431422237611706)))) (.seq (.seq (.seq (.w4 492725125841066 4292620096569366 70444458121166958 126040675308342430) (.w4 20902976851086746 375004888333492246 94369324553021262 375567658007989462)) (.seq (.w4 167975288486434466 133635092370231066 331368093617425142 55524205558040150) (.w4 134339114671481934 132199131049561322 125045896506973218 354458168524344990))) (.seq (.seq (.w4 167131988895009402 328837292784554634 133635092172312298 299704141944163238) (.w4 325568669126301386 122515830069471870 110839591963402566 113375491044746198)) (.seq (.w4 158692335325481894 375567658007988858 328837292784685706 54961268534743458) (.seq (.w4 327005248657892554 116323633830105822 236790826336029607 24700857332736138) (.w4 115479006998236674 216246056509966490 203299049631197366 97040635143197274)))))) (.seq (.seq (.seq (.seq (.w4 128426340579609262 228207828185321042 98729390687987546 62708663613983626) (.w4 326442290116364178 58620627949261534 131628673503929474 354451300879508986)) (.seq (.w4 93945823573911986 186548045689556563 110551661608111638 117592552007470374) (.w4 19774117694739430 71642232717322 29632832885957670 158692335121541758))) (.seq (.seq (.w4 203861677277385434 54961161192673930 128986524492965066 136027882924870566) (.w4 133635092172317826 228638853911351018 12886514854173599 77479511478969330)) (.seq (.w4 368250828877924098 70022529187386622 96197034840889886 65239417310614554) (.seq (.w4 158692979570973014 54961002196567918 109003265701258442 169804966177736226) (.w4 20198696524254362 167130872088301138 158825805705711386 354028031858511574))))) (.seq (.seq (.seq (.w4 235246745921493346 93946291719703630 94375303147097682 136027887219710306) (.w4 104921586547233186 129024642365334658 14566452496499113 113646284215620466)) (.seq (.w4 80433869205868134 183312917310679114 88876361714698322 128426619678820402) (.w4 166991251523839822 68192160105435794 326442290085431298 169950496597281138))) (.seq (.seq (.w4 65233614812287706 42962320673285250 34413801268905162 56793136426976626) (.w4 116461111290567486 122798627692679926 335597425274987550 317720259721633746)) (.seq (.w4 289007393719910994 65234027126655590 158551597837130070 375567658007988858) (.seq (.w4 158826406851316854 103937648123383510 109011297282886638 107032601807488546) (.w4 169804966178260522 134343967923963522 271941754677693674 253332166))))))))
def a25 : List (Nat × Nat) := [(1911,348483375404877410464889661099231481815057),(1283,2921011153531240528252869252718609),(477,745940989690121016021225536021792168321120),(492,2687520222327471799678859976311264107416641553),(954,596757828696960121168229957690),(2115,359202028925770592244146977838361848594425054903902224),(683,124528694486220833060692107),(69,23274220320509816572452871),(1671,2854823456498114478215059799812904265491800109),(1786,37222440755130952061199359566842028039),(745,5132046387552348090342452142932026),(916,5132046387552348090335305317351482),(405,42041724006828836109550740560968892462),(1932,10953135080189089833361831940915359)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 286615277409607217 354449106151214750 54961161123998130 104923347484484810) (.w4 209068912774121047 233135637447246702 16396589577869562 351858866717234)) (.seq (.w4 41872870982618334 242852472812799138 2474586237377462 158692335107510014) (.seq (.w4 166990130311793274 158826406851449490 331368093614149334 20199765971109778) (.w4 228212814872249942 169950479417150490 328836343501099738 124311518110355178)))) (.seq (.seq (.w4 235248224672359758 110833630649715398 354458168625664682 375567658007989974) (.seq (.w4 109011297282886638 55524205782828578 58622345936315470 116323633978215334) (.w4 132191623402163794 131669770967128606 104921586475929170 94368564343809870))) (.seq (.w4 116323633978218850 135600572443298727 118438265224236682 103519795196398802) (.seq (.w4 77063917609750294 158544218961160646 54961161184022298 326442290085438666) (.w4 93669815942451934 257622225239740154 116329569646874190 334753811143305650))))) (.seq (.seq (.seq (.w4 253401994664938558 257628989830398546 203869713332637262 136027908694413966) (.w4 93665645479404674 129941013571374842 200202962157109614 122232254601172030)) (.seq (.w4 10207258214467182 9788700878638238 20196729653764926 158692322267303090) (.seq (.w4 136027887219578530 66922542024172674 93664348599551514 83924841336213242) (.w4 74953980558510318 128848282361858526 132084123593413338 120369670149442246)))) (.seq (.seq (.w4 222022018723158974 23715209655159254 41873540987159154 29632420569091158) (.seq (.w4 328414861138537086 65234787521990422 134906995206325890 85079078131142314) (.w4 167268418381744234 55241158699717258 328843104023416602 354029251662254814))) (.seq (.w4 158825805749233498 134376094269509334 96194320458780089 41730724845781002) (.seq (.w4 249324077831490018 133920561477127742 354458168695265930 228630929733263298) (.w4 33111211901259014 183459324248260614 134759922644747086 86204338181312254)))))) (.seq (.seq (.seq (.seq (.w4 109708254562684110 108026010442470634 354450613648560858 94368564122036658) (.w4 100701252927035746 158407225485922026 52855540792098834 292247096422629378)) (.seq (.w4 167833060595404098 196824532288340030 107878465528603382 115336066180389826) (.seq (.w4 289428335062092958 158833059936675206 110833866697542918 375563169859045990) (.w4 132223778820526670 131522062766253014 354450914337824706 10492718036785506)))) (.seq (.seq (.w4 29772195879002662 131663736735469230 239608290614251058 158686365099566938) (.seq (.w4 228630929733263298 119810100343147782 269021768543177390 289711948828311830) (.w4 302944738969456350 354025768552048474 129690366772153839 86067238464589246))) (.seq (.w4 188380510553311634 169803076392916442 354458168512286190 100702704580766130) (.seq (.w4 275635154893049327 113649041685547162 337989911190513742 354025768392140858) (.w4 270148467302011610 354456094066420146 283489740648423850 113653160499547282))))) (.seq (.seq (.seq (.w4 251716773998824878 119425012503223214 93670786570068306 169802874525256782) (.w4 131523200926425398 239609063604686318 116330995576022862 133638974862201250)) (.seq (.w4 117309728311282298 119807630736952110 123640209462991678 74101090179811806) (.seq (.w4 239051886187979226 286059762287059362 38361777349692678 182052576226774162) (.w4 33148886311829510 301671796449942646 11191694847051762 119980403206986558)))) (.seq (.seq (.w4 354036209690150438 113508364321493410 88884453472275902 119946238126526018) (.seq (.w4 92683124687964302 129690366548840218 86064893412445630 110834145884047762) (.w4 327291035857521958 286054127054687230 375568804881042386 117309728246271210))) (.seq (.w4 110842021766728494 375568804673818270 338828224393161139 115483489856228506) (.seq (.w4 180640339497395782 352447269506382 91836307169413498 133920561429420982) (.w4 3807 0 0 0)))))))
def a26 : List (Nat × Nat) := [(954,72846414608822395642708026),(1127,626470505038506535996202287162),(2032,40047760249369198190191210131794436142),(715,23112682199989984732997595339525972298670975492142),(2668,42041724009304716151228032203727945786),(806,348489191284466259748169026426302354030669),(951,4681073056573423565048536662133243089632522184678948208418803648606142988826715573235774564704263)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 56 then (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e720b04158825104820863e786b20d5f19ea2c845478a8414e829705228a42147e28f051b09df133825ac4aa088a0fa41f3c35f06680b6616042a6853c0a760c0016682cc04d407f40f88014 else (if page < 2 then 0x287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff else 0x28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f)) else (if page < 5 then (if page < 4 then 0x297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f else 0x29fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf) else (if page < 6 then 0x2a8054fca9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a809500 else 0x2b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad2559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa11541))) else (if page < 10 then (if page < 8 then 0x2b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac19582 else (if page < 9 then 0x2c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945720ae395c62b8a5710ae195c2 else 0x2c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b021603)) else (if page < 12 then (if page < 11 then 0x2d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b221643 else 0x2d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b421683) else (if page < 13 then 0x2e085c0cb8117012dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c3 else 0x2e8c5d14ba217422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb831705)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x2f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba41747 else (if page < 16 then 0x2f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc49788 else 0x300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c8)) else (if page < 19 then (if page < 18 then 0x30926120c239846308a6110c21984230826100c1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b181430266048c089810301e6038c06980c30166028c049808 else 0x31146224c441887310c6214c42188331046204c40187f30fc61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a) else (if page < 20 then 0x3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a9314e6298c5298a431466288c50989f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b else 0x3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd))) else (if page < 24 then (if page < 22 then 0x32a0653cca7194d32986528ca49948328e6518ca2994432866508ca0193f327c64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87190d else (if page < 23 then 0x33226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995d32b8656ccad195932b0655ccab195532a8654cca91951 else 0x33a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc99992)) else (if page < 26 then (if page < 25 then 0x34246844d081a0f341c6834d061a0b34146824d041a07340c6814d021a0334046804d0019ff33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da33b26760ceb99d633aa6750ce999d2 else 0x34a66948d289a50349e6938d269a4c34966928d249a48348e6918d229a4434866908d209a40347e68f8d1e9a3c347668e8d1c9a38346e68d8d1a9a34346668c8d181a2f345c68b4d161a2b345468a4d141a27344c6894d121a2334446884d101a1f343c6874d0e1a1b34346864d0c1a17342c6854d0a1a13) else (if page < 27 then 0x35266a48d489a90351e6a38d469a8c35166a28d449a88350e6a18d429a8435066a08d409a8034fe69f8d3e9a7c34f669e8d3c9a7834ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a54 else 0x35a66b48d689ad0359e6b38d669acc35966b28d649ac8358e6b18d629ac435866b08d609ac0357e6af8d5e9abc35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98352e6a58d4a9a94))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then 0x36286c4cd891b1136206c3cd871b0d36186c2cd851b0936106c1cd831b0536086c0cd811b0136006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad5 else (if page < 30 then 0x36aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46368a6d10da19b4236826d00d9f9b3e367a6cf0d9d9b3a36726ce0d9b9b36366a6cd0d999b3236626cc0d979b2e36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b15 else 0x372c6e54dca1b9337246e40dc79b8e371a6e30dc59b8a37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b56)) else (if page < 33 then (if page < 32 then 0x37ac6f54dea1bd337a46f44de81bcf379c6f34de61bcb37946f24de41bc7378c6f14de21bc337846f04de01bbf377c6ef4dde1bbb37746ee4ddc1bb7376c6ed4dda1bb337646ec4dd81baf375c6eb4dd61bab37546ea4dd41ba7374c6e94dd21ba337446e84dd01b9f373c6e74dce1b9b37346e64dcc1b97 else 0x382c7054e0a1c1338247044e081c0f381c7034e061c0b38147024e041c07380c7014e021c0338047004e001bff37fc6ff4dfe1bfb37f46fe4dfc1bf737ec6fd4dfa1bf337e46fc4df81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd7) else (if page < 34 then 0x38ac7154e2a1c5338a47144e281c4f389c7134e261c4b38947124e241c47388c7114e221c4338847104e201c3f387c70f4e1e1c3b387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f383c7074e0e1c1b38347064e0c1c17 else 0x392e7258e4a9c9439267248e489c90391e7238e469c8c39167228e449c88390e7218e429c8439067208e409c8038fc71f4e3e1c7b38f471e4e3c1c7738ec71d4e3a1c7338e471c4e381c6f38dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c57))) else (if page < 38 then (if page < 36 then 0x39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e641cc7398c7310e619cc239827300e5f9cbe397a72f0e5d9cba397272dce5b1cb5396872cce591cb1396072bce571cad395872ace549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98 else (if page < 37 then 0x3a367468e8c9d183a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc else 0x3ab8756cead1d593ab0755ceab1d553aa8754cea91d513aa0753cea71d4d3a98752cea51d493a90751cea31d453a88750cea11d413a8074fce9f1d3d3a7874ece9d1d393a7074dce9b1d353a6874cce991d313a6074bce971d2d3a5874ace951d293a50749ce931d253a48748ce911d213a40747ce8f1d1d)) else (if page < 40 then (if page < 39 then 0x3b3a7670ecd9d9a3b327660ecb1d953b28764cec91d913b20763cec71d8d3b18762cec51d893b10761cec31d853b08760cec11d813b0075fcebf1d7d3af875ecebd1d793af075dcebb1d753ae875cceb91d713ae075bceb71d6d3ad875aceb51d693ad0759ceb31d653ac8758ceb11d613ac0757ceaf1d5d else 0x3bba7770eed9dda3bb27760eeb9dd63baa7750ee99dd23ba27740ee79dce3b9a7730ee59dca3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e) else (if page < 41 then 0x3c3c7874f0e1e1b3c347864f0c1e173c2c7854f0a1e133c247844f081e0f3c1c7834f061e0b3c147824f041e073c0c7814f021e033c047804f001dff3bfc77f4efe1dfb3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde else 0x3cbe7978f2e9e5c3cb67968f2c9e583cae7958f2a9e543ca67948f289e503c9e7938f269e4c3c967928f249e483c8e7918f229e443c867908f209e403c7e78f8f1e9e3c3c7678e8f1c9e373c6c78d4f1a1e333c6478c4f181e2f3c5c78b4f161e2b3c5478a4f141e273c4c7894f121e233c447884f101e1f)))) else (if page < 49 then (if page < 45 then (if page < 43 then 0x3d427a80f4f9e9e3d3a7a70f4d9e9a3d327a60f4b9e963d2a7a50f491e913d207a3cf471e8d3d187a2cf451e893d107a1cf431e853d087a0cf411e813d0079fcf3e9e7c3cf679e8f3c9e783cee79d8f3a9e743ce679c8f389e703cde79b8f369e6c3cd679a8f349e683cce7998f329e643cc67988f309e60 else (if page < 44 then 0x3dc47b84f701edf3dbc7b74f6e1edb3db47b64f6c1ed73dac7b54f6a1ed33da47b44f681ecf3d9c7b30f659eca3d927b20f639ec63d8a7b10f619ec23d827b00f5f9ebe3d7a7af0f5d9eba3d727ae0f5b9eb63d6a7ad0f599eb23d627ac0f579eae3d5a7ab0f559eaa3d527aa0f539ea63d4a7a90f519ea2 else 0x3e447c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f173e2c7c54f8a1f133e247c44f881f0f3e1c7c34f861f0b3e147c24f841f073e0c7c14f821f033e047c04f801eff3dfc7bf4f7e1efb3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee3)) else (if page < 47 then (if page < 46 then 0x3ec87d8cfb11f613ec07d7cfaf1f5d3eb87d6cfad1f593eb07d5cfaa9f543ea67d48fa89f503e9e7d38fa69f4c3e967d28fa49f483e8e7d18fa29f443e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c9f383e6e7cd8f9a9f343e667cc8f989f303e5e7cb4f961f2b3e547ca4f941f273e4c7c94f921f23 else 0x3f4a7e90fd19fa23f427e80fcf9f9e3f3a7e70fcd9f9a3f327e60fcb9f963f2a7e50fc99f923f207e3cfc71f8d3f187e2cfc51f893f107e1cfc31f853f087e0cfc11f813f007dfcfbf1f7d3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f65) else (if page < 48 then 0x3fd07f9cff31fe53fc87f8cff11fe13fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f867f08fe09fc03f7e7ef8fde9fbc3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5c7eb4fd61fab3f547ea4fd39fa6 else 0x405680a9014a028404e8099012a02440468089010a020403c807500e201b4034806500c2017402c805500a201340248045008200f401c8035006200b401480250042007400c8015002200340047ffcfff1ffd3ff87fecffd1ff93ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe9))) else (if page < 52 then (if page < 50 then 0x40dc81b5036206b40d481a5034206740cc8195032206340c48185030205f40bc817502da05a40b2816102ba05540a8814d029205140a0813d027204d4098812d0252049408e8119022a04440868109020a040407e80f901ea03c407680e901ca038406e80d901aa034406680c9018a030405e80b9016a02c else (if page < 51 then 0x415e82b9056a0ac415682a9054a0a8414e8299052a0a441468289050a0a0413e827904ea09c4136826904ca098412e825904aa09441268249048a090411e8239046a08c41168229044a088410e8219042a08441068209040a07f40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f else 0x41e083bd07720ed41d883ad07520e941d0839d07320e541c8838d07120e141c0837d06f20dd41b8836d06d20d941b0835d06b20d441a68349068a0d0419e8339066a0cc41968329064a0c8418e8319062a0c441868309060a0c0417e82f905ea0bc417682e905ca0b8416e82d905aa0b4416682c9058a0b0)) else (if page < 54 then (if page < 53 then 0x426684c9098a130425c84b5096212b425484a50942127424c8495092212342448485090211f423c847508e211a4232846108ba116422a8451089a11242228441087a10e421a8431085a10a42128421083a106420a8411081a1024202840107fa0fe41fa83f107da0fa41f283dd07b20f541e883cd07920f1 else 0x42e885cd0b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0af215d42b8856d0ad215942b0855d0ab215542a8854d0a9215142a0853d0a7214d4298852d0a521494290851d0a32145428685090a0a140427e84f909ea13c427684e909ca138426e84d909aa134) else (if page < 55 then 0x436c86d50da21b3436486c50d821af435c86b50d5a1aa435286a10d3a1a6434a86910d1a1a2434286810cfa19e433a86710cda19a433286610cba196432a86510c9a192432286410c7a18e431a86310c5a18a431286210c3a186430a86110c1a182430285fd0bf217d42f885ed0bd217942f085dd0bb2175 else 0x43f087dd0fb21f543e887cd0f921f143e087bd0f721ed43d887a90f4a1e843ce87990f2a1e443c687890f0a1e043be87790eea1dc43b687690eca1d843ae87590eaa1d443a687490e8a1d0439e87390e6a1cc439687290e4a1c8438e87190e2a1c4438687090e0a1c0437e86f90dea1bc437686e90dca1b8)))))) else (if page < 84 then (if page < 70 then (if page < 63 then (if page < 59 then (if page < 57 then 0x447088dd11b2235446888cd1192231446088bd117222d445888ad11522294450889d11322254448888d11122214440887d10f221d4438886d10d22194430885d10b22154428884d10922114420883d107220d4418882d10522094410881d10322054408880d1012201440087fd0ff21fd43f887ed0fd21f9 else (if page < 58 then 0x44f289e113ba27644ea89d1139a27244e289c1137a26e44da89b1135a26a44d289a1133a26644ca8991131a26244c2898112fa25e44ba897112da25a44b2896112ba25644aa8951129a25244a2893d127224d4498892d12522494490891d12322454488890d1212241448088fd11f223d447888ed11d2239 else 0x45748ae515c22b7456c8ad515a22b345648ac515822af455c8ab515622ab45548aa515422a7454c8a9515222a345448a8114fa29e453a8a7114da29a45328a6114ba296452a8a51149a29245228a41147a28e451a8a31145a28a45128a21143a286450a8a11141a28245028a0113fa27e44fa89f113da27a)) else (if page < 61 then (if page < 60 then 0x45f68be917ca2f845ee8bd917aa2f445e68bc9178a2f045de8bb9176a2ec45d68ba9174a2e845ce8b99172a2e445c68b89170a2e045be8b7916ea2dc45b68b6916ca2d845ae8b5916aa2d445a68b49168a2d0459e8b39166a2cc45968b29164a2c8458e8b19162a2c445868b09160a2c0457e8af915ea2bb else 0x467c8cf519e233a46728ce119ba336466a8cd1199a33246628cc1197a32e465a8cb1195a32a46528ca1193a32646488c8d190a320463e8c7918ea31c46368c6918ca318462e8c5918aa31446268c49188a310461e8c39186a30c46168c29184a308460e8c19182a30446068c09180a30045fe8bf917ea2fc) else (if page < 62 then 0x47008dfd1bf237d46f88ded1bd237946f08ddd1bb237546e88dcd1b9237146e08dbd1b7236d46d88dad1b5236946d08d9d1b3236546c88d8d1b1236046be8d791aea35c46b68d691aca35846ae8d591aaa35446a68d491a8a350469e8d391a6234b46948d251a42347468c8d151a2234346848d051a0233f else 0x47868f091e0a3c0477e8ef91dea3bc47768ee91dca3b8476e8ed91daa3b447668ec91d8a3b0475c8eb51d623ab47548ea51d423a7474c8e951d223a347428e811cfa39e473a8e711cda39a47308e5d1cb239547288e4d1c9239147208e3d1c7238d47188e2d1c5238947108e1d1c3238547088e0d1c12381))) else (if page < 66 then (if page < 64 then 0x480a9011201a402480290011ffa3fe47fa8ff11fda3fa47f28fe11fba3f647ea8fd11f9a3f247e28fc11f7a3ee47da8fb11f5a3ea47d28fa11f3a3e647ca8f911f1a3e247c28f811efa3de47ba8f711eda3da47b28f5d1eb23d447a68f491e8a3d0479e8f391e6a3cc47968f291e4a3c8478e8f191e2a3c4 else (if page < 65 then 0x488e9119222a44448869109220243f487c90f521e243b487490e521c2437486c90d521a2433486490c5218242f485c90b5216242b485490a52142427484c9095212242348449085210241f483c907520e241b4834906520c2417482c905520a241348249045208240f481c9035206240b481490252042407 else 0x490e9219242a48449069209240a48048fe91f923ea47c48f691e923ca47848ee91d923aa47448e691c9238a47048de91b9236a46c48d691a9234a46848ce9199232a46448c69189230a46048be917922ea45c48b6916922ca45848ae915922aa45448a69149228a450489e9139226a44c48969129224a448)) else (if page < 68 then (if page < 67 then 0x498e9319262a4c449869309260a4c0497e92f925ea4bc497692e925ca4b8496e92d925aa4b4496692c9258a4b0495e92b9256a4ac495692a9254a4a8494e9299252a4a449469289250a4a0493e927924ea49c4936926924ca498492e925924aa49449269249248a490491e9239246a48c49169229244a488 else 0x4a18942d28525094a0e9419282a5044a04940528024ff49fc93f527e24fb49f493e527c24f749ec93d5279a4f249e293c1277a4ee49da93b1275a4ea49d293a1273a4e649ca9391271a4e249c2938126fa4de49ba937126da4da49b2936126ba4d649aa9351269a4d249a0933d26724cd4998932d264a4c8) else (if page < 69 then 0x4aa695492a8a5504a9e95352a5a5494a90951d2a325434a8495052a0253f4a7c94f529da53a4a7294e129ba5364a6a94d1299a5324a6294c1297a52e4a5a94b1295a52a4a5294a1293a5264a4a948d29125214a40947d28f251d4a38946d28d25194a30945d28b25154a28944d28925114a20943d287250d else 0x4b28964d2c925914b20963d2c7258d4b18962d2c525894b10961d2c325854b08960d2c125814b0095fd2bf257d4af895ed2bd25794af095dd2bb25754ae895cd2b925714ae095bd2b7256d4ad895ad2b525694ad0959d2b325654ac8958d2b125614ac0957d2af255d4ab8956d2ad25594ab0955d2aaa554)))) else (if page < 77 then (if page < 73 then (if page < 71 then 0x4ba8974d2e925d14ba0973d2e725cd4b98972d2e525c94b90971d2e325c54b88970d2e125c14b8096fd2df25bd4b7896ed2dd25b94b7096dd2db25b54b6896cd2d925b14b6096bd2d725ad4b5896ad2d525a94b50969d2d325a54b48968d2d125a14b40967d2cf259d4b38966d2cd25994b30965d2cb2595 else (if page < 72 then 0x4c2e985930aa6144c269849308a6104c1e9839306a60b4c14982530426064c08980d30126014c0097fd2ff25fd4bf897ed2fd25f94bf097dd2fb25f54be897cd2f925f14be097bd2f725ed4bd897ad2f525e94bd0979d2f325e54bc8978d2f125e14bc0977d2ef25dd4bb8976d2ed25d94bb0975d2eb25d5 else 0x4cb8996d32d26594cb0995932aa6544ca69949328a6504c9e9939326a64c4c969929324a6484c8e9919322a6444c869909320a6404c7e98f931ea63c4c7698e931ca6384c6e98d931aa6344c6698c9318a6304c5a98b1315a62a4c52989d31326244c469889310a6204c3e987930ea61c4c36986930ca618)) else (if page < 75 then (if page < 74 then 0x4d389a6d34d26994d309a5d34b26954d289a4d34926914d209a3d347268d4d189a2d34526894d109a1d34326854d089a0d34126814d0099fd33f267d4cf899ed33d26794cf099dd33b26754ce899cd33926714ce099bd337266d4cd899ad33526694cd0999d33326654cc8998d33126614cc0997d32f265d else 0x4dc49b8537026df4dbc9b7536e26db4db49b6536c26d74dac9b5536a26d14da09b3d36726cd4d989b2d36526c84d8e9b1536226c34d849b0536026bf4d7a9af135da6ba4d729ae135ba6b64d6a9ad1359a6b24d629ac1357a6ae4d5a9ab135526a94d509a9d35326a54d489a8d35126a14d409a7d34f269d) else (if page < 76 then 0x4e489c8d39127214e409c7938ea71c4e369c6938ca7184e2e9c5938aa7144e269c49388a7104e1e9c39386a70c4e169c29384a7084e0e9c19382a7044e069c09380a7004dfe9bf937ea6fc4df69be937ca6f84dee9bd937aa6f44de69bc9378a6f04dde9bb937626eb4dd49ba537426e74dcc9b9537226e3 else 0x4ec89d8d3b127614ec09d7d3af275d4eb89d6d3ad27594eb09d5d3ab27554ea89d4d3a927514ea09d3d3a7274d4e989d2d3a527494e909d1d3a327454e889d0d3a127414e809cfd39f273d4e789ced39d27394e709cdd39b27354e689ccd39927314e609cbd397272d4e589cad39527294e509c9d3932725))) else (if page < 80 then (if page < 78 then 0x4f489e8d3d127a14f409e7d3cf279d4f389e6d3cd27994f309e5d3cb27954f289e4d3c927914f209e3d3c7278d4f189e2d3c527894f109e1d3c327854f089e0d3c127814f009dfd3bf277d4ef89ded3bd27794ef09ddd3bb27754ee89dcd3b927714ee09dbd3b7276d4ed89dad3b527694ed09d9d3b32765 else (if page < 79 then 0x4fca9f913f1a7e24fc29f7d3ef27dd4fb89f6d3ed27d94fb09f5d3eb27d54fa89f4d3e927d14fa09f3d3e727cd4f989f2d3e527c94f909f1d3e327c54f889f0d3e127c14f809efd3df27bd4f789eed3dd27b94f709edd3db27b54f689ecd3d927b14f609ebd3d727ad4f589ead3d527a94f509e9d3d327a5 else 0x504ca09541228235044a085410281f503ca07540e281b5034a06540c2817502ca05540a28135024a045408280f501ca035406280b5014a0254042807500ca01540228035004a00540027ff4ffc9ff53fe27fb4ff49fe53fba7f64fea9fd13f9a7f24fe29fc13f7a7ee4fda9fb13f5a7ea4fd29fa13f3a7e6)) else (if page < 82 then (if page < 81 then 0x50d0a19d433286550c8a18d430a86050bea17942ea85c50b6a16942ca85850aea15942aa85450a6a149428a850509ca135426284b5094a1254242847508ca11542228435084a105420283f507ca0f541e283b5074a0e541c2837506ca0d541a28335064a0c5418282f505ca0b5416282b5054a0a54142827 else 0x5150a29d45328a55148a28d45128a15140a27d44f289d5138a26d44d28995130a25d44b28955128a24d44928915120a23d447288d5118a22d44528895110a21d44328855108a20d44128815100a1fd43f287d50f8a1ed43d287950f0a1dd43b287550e8a1cd439287150e0a1bd437286d50d8a1ad4352869) else (if page < 83 then 0x51d6a3a9474a8e851cea399472a8e451c6a389470a8e051bea37946ea8dc51b6a36946c28d751aca35546a28d351a4a34546828cf519ca33546628cb5192a321463a8c6518aa311461a8c25182a30145fa8be517aa2f145da8ba5172a2e145ba8b6516aa2cd45928b15160a2bd45728ad5158a2ad45528a9 else 0x5256a4a9494a928524ea499492a9245246a489490a920523ea47948ea91c5236a46948ca918522ea45948aa9145226a449488a910521ea439486a90c5216a429484a908520ea419482a9045206a409480a90051fea3f947ea8fc51f6a3e947ca8f851eea3d947aa8f451e6a3c9478a8f051dea3b9476a8ec))))) else (if page < 98 then (if page < 91 then (if page < 87 then (if page < 85 then 0x52d8a5ad4b5296952d0a59d4b3296552c8a58d4b1296152c0a57d4af295d52b8a56d4ad295952b0a55d4ab295552a8a54d4a9295152a0a53d4a7294d5298a52d4a529495290a51d4a329455288a50d4a129415280a4fd49f293d5276a4e949ca938526ea4d949aa9345266a4c9498a930525ea4b9496a92c else (if page < 86 then 0x535ea6b94d6a9ab5354a6a54d429a7534ca6954d229a35344a6854cfa99e533aa6714cda99a5332a6614cba996532aa6514c9a9925320a63d4c7298d5318a62d4c529895310a61d4c329855308a60d4c129815300a5fd4bf297d52f8a5ed4bd297952f0a5dd4bb297552e8a5cd4b9297152e0a5bd4b7296d else 0x53e4a7c54f829ef53dca7b54f629eb53d4a7a54f429e653caa7914f1a9e253c2a7814ef29dd53b8a76d4ed29d953b0a75d4eb29d553a8a74d4e929d153a0a7394e6a9cc5396a7294e4a9c8538ea7194e2a9c45386a7094e0a9c0537ea6f94dea9bc5376a6e94dca9b8536ea6d94daa9b45366a6c94d8a9b0)) else (if page < 89 then (if page < 88 then 0x5466a8c95182a2f545ca8b55162a2b5454a8a55142a27544ca8955122a235444a8855102a1f543ca87550e2a1b5434a86550c2a17542ca85550a2a135424a8455082a0f541ca8355062a0b5414a8255042a07540ca8155022a035404a80550029ff53fca7f54fe29fb53f4a7e54fc29f753eca7d54fa29f3 else 0x54eca9d553a2a7354e4a9c55382a6f54dca9b55362a6b54d4a9a55342a6754cca9955322a6354c4a9855302a5f54bca97552d2a5954b0a95d52b2a5554a8a94d5292a5154a0a93d5272a4d5498a92d5252a495490a91d5232a455488a90d5212a415480a8fd51eaa3c5476a8e951caa38546ea8d951aaa34) else (if page < 90 then 0x5576aae555c2ab7556caad5559aab25562aac1557aaae555aaab1555aaaa5552aaa1553aaa6554aaa91551aaa25542aa8154faa9e553aaa7154daa995530aa5d54b2a945526aa49548aa90551eaa39546aa8c5516aa255442a87550caa155422a835504aa055402a7f54fca9f553e2a7b54f4a9e553c2a77 else 0x55f6abe957caaf855eeabd957aaaf455e6abc9578aaf055deabb9576aaec55d6aba9574aae855ceab99572aae455c6ab89570aae055beab7956eaadc55b6ab6956caad855aeab5956aaad455a6ab49568aad0559eab39566aacc5596ab29564aac8558eab19562aac45586ab09560aac0557eaaf955eaabc))) else (if page < 94 then (if page < 92 then 0x567aacf159dab3a5672ace159bab36566aacd1599ab325662acc1597ab2e565aacb1595ab2a5652aca1593ab26564aac91591ab225642ac8158fab1e563aac7158dab1a5632ac6158bab16562aac51589ab125622ac41587ab0e561aac31585ab0a5612ac21583ab06560aac0d5812b015600abfd57f2afd else (if page < 93 then 0x56fcadf55be2b7b56f4ade55bc2b7756ecadd55ba2b7356e4adc55b82b6f56dcadb55b62b6b56d4ada55b42b6656caad915b1ab6256c2ad815afab5e56baad715adab5a56b2ad615abab5656aaad515a9ab5256a2ad415a7ab4e569aad315a5ab4a5692ad215a3ab46568aad115a1ab425682ad0159fab3e else 0x5784af055e02bbf577caef55dd2bb95770aedd5db2bb55768aecd5d92bb15760aebd5d72bad5758aead5d52ba95750ae9d5d32ba55748ae8d5d12ba15740ae7d5cf2b9d5738ae6d5cd2b995730ae5d5cb2b955728ae4d5c92b915720ae3d5c72b8d5718ae2d5c52b89570eae195c2ab845706ae095c0ab80)) else (if page < 96 then (if page < 95 then 0x580cb0156022c035804b0056002bff57fcaff55fe2bfb57f4afe55fc2bf757ecafd55fa2bf357e4afc15f7abee57daafb15f5abe957d0af9d5f32be557c8af895f0abe057beaf795eeabdc57b6af695ecabd857aeaf595eaabd457a6af495e8abd0579eaf395e62bcb5794af255e42bc7578caf155e22bc3 else 0x589cb1356262c4b5894b1256242c47588cb1156222c435882b10161fac3e587ab0f161dac3a5872b0e161bac36586ab0d1619ac325862b0c1617ac2e585ab0b1615ac295850b09d611ac225842b08160fac1e5838b06960cac18582eb05560a2c135824b0456082c0f581cb0356062c0b5814b0256042c07) else (if page < 97 then 0x5922b241647ac8e591ab231645ac8a5912b221643ac86590ab211641ac825902b20163fac7e58fab1f163dac7a58f2b1e163bac7658eab1d1639ac7258e2b1c1637ac6e58dab1b1635ac6a58d2b1a1633ac6658cab191631ac6258c2b18162fac5e58bab17162dac5a58b2b16162bac5558a8b14d6292c4f else 0x59a4b3456682ccf599cb3356662ccb5994b3256642cc7598cb3156622cc35984b3056602cbf597cb2f565e2cbb5974b2e565c2cb7596cb2d1659acb25962b2c1657acae595ab2b1655acaa5952b2a1653aca6594ab291651aca25942b28164fac9e593ab27164dac9a5932b26164bac96592ab251649ac92)))) else (if page < 105 then (if page < 101 then (if page < 99 then 0x5a24b4456882d0f5a1cb4356862d0b5a14b4256842d075a0cb4156822d035a04b4056802cff59fcb3f567e2cfb59f4b3e567c2cf759ecb3d567a2cf359e4b3c56782cef59dcb3b56762ceb59d4b3a56742ce759ccb3956722ce359c4b3856702cdf59bcb37566e2cdb59b4b36566c2cd759acb35566a2cd3 else (if page < 100 then 0x5aa4b5456a82d4f5a9cb5356a62d4b5a94b5256a42d475a8cb5156a22d435a84b5056a02d3f5a7cb4f569e2d3b5a74b4e569c2d375a6cb4d569a2d335a64b4c56982d2f5a5cb4b56962d2b5a54b4a56942d275a4cb4956922d235a44b4856902d1f5a3cb47568e2d1b5a34b46568c2d175a2cb45568a2d13 else 0x5b26b6496c8ad905b1eb6396c6ad8c5b16b6296c4ad885b0eb6156c22d835b04b6056c02d7f5afcb5f56be2d7b5af4b5e56bc2d775aecb5d56ba2d735ae4b5c56b82d6f5adcb5b56b62d6b5ad4b5a56b42d675accb5956b22d635ac4b5856b02d5f5abcb5756ae2d5b5ab4b5656ac2d575aacb5556aa2d53)) else (if page < 103 then (if page < 102 then 0x5ba8b74d6e92dd15ba0b73d6e72dcd5b98b72d6e52dc95b90b71d6e32dc55b88b70d6e12dc15b80b6fd6df2dbd5b78b6ed6dd2db95b70b6dd6db2db55b68b6cd6d92db15b60b6bd6d72dad5b56b6a96d4ada85b4eb6996d2ada45b46b6896d0ada05b3eb6796cead9c5b36b6696ccad985b2eb6596caad94 else 0x5c28b84d7092e115c20b83d7072e0d5c18b82d7052e095c10b81d7032e055c08b80d7012e015c00b7fd6ff2dfd5bf8b7ed6fd2df95bf0b7dd6fb2df55be8b7cd6f92df15be0b7bd6f72ded5bd8b7ad6f52de95bd0b79d6f32de55bc8b78d6f12de15bc0b77d6ef2ddd5bb8b76d6ed2dd95bb0b75d6eb2dd5) else (if page < 104 then 0x5ca8b94d7292e515ca0b93d7272e4d5c98b92d7252e495c90b91d7232e455c88b90d7212e415c80b8fd71f2e3d5c78b8ed71d2e395c70b8dd71b2e355c68b8cd7192e315c60b8bd7172e2d5c58b8ad7152e295c50b89d7132e255c48b88d7112e215c40b87d70f2e1d5c38b86d70d2e195c30b85d70b2e15 else 0x5d2cba5574a2e935d24ba457482e8f5d1cba35745ae8a5d12ba21743ae865d08ba0d7412e815d00b9fd73f2e7d5cf8b9ed73d2e795cf0b9dd73b2e755ce8b9cd7392e715ce0b9bd7372e6d5cd8b9ad7352e695cd0b99d7332e655cc8b98d7312e615cc0b97d72f2e5d5cb8b96d72d2e595cb0b95d72b2e55))) else (if page < 108 then (if page < 106 then 0x5daebb5976aaed45da6bb49768aed05d9ebb39766aecc5d96bb29764aec85d8ebb19762aec45d84bb057602ebf5d7cbaf575e2ebb5d74bae575c2eb75d6cbad575a2eb35d64bac57582eaf5d5cbab57562eab5d54baa57542ea75d4cba957522ea35d44ba857502e9f5d3cba7574e2e9b5d34ba6574c2e97 else (if page < 107 then 0x5e3abc7178daf1a5e32bc6178baf165e2abc51789af125e22bc3d786af0a5e12bc21783af055e08bc0d7812f015e00bbf977eaefc5df6bbe977caef85deebbd977aaef45de6bbc9778aef05ddebbb9776aeec5dd6bba9774aee85dcebb99772aee45dc6bb89770aee05dbebb7976eaedc5db6bb6976caed8 else 0x5edebdb97b62f6b5ed4bda57b3af665ecabd8d7b12f615ec0bd7d7af2f5a5eb2bd617abaf555ea8bd4d7a92f515ea0bd317a5af485e8cbd157a22f435e84bd0579eaf3c5e76bce979caf385e6ebcd979aaf345e66bcc9798af305e5ebcb9796af2c5e56bca57942f265e4abc91791af225e42bc8178faf1e)) else (if page < 110 then (if page < 109 then 0x5f78bee97dc2fb75f6cbed57da2fb35f64bec57d82fae5f5abeb17d5afaa5f52bea17d3afa65f4abe8d7d12fa05f3ebe797ceaf9c5f36be697ccaf985f2ebe597ca2f935f24be457c82f8f5f1cbe357c62f8b5f14be257c42f875f08be0d7c12f7f5efcbded7bd2f795ef0bddd7bb2f755ee8bdcd7b8af70 else 0x7394e8198b139b76144e8419b2b13c7032ccedbf3b74e6166c691b8631847144c3d1881305b6d3aea2d835374a6bcedf5d84537326102d7adbb937db71c2eb69d5ab76871c6e6b1c563a747088eae1be83ac771d2c361b95398e7230dbe1b5c35836f3ce8c99c338a46b14e105b3d311a6208bf097dfafbe) else (if page < 111 then 0x6f7ada0d964ba8975dce6098833ac1676ace0dcf6b7d56f9ad501ba3b32a67b0cacd93a311c63b4da01a7530507560cc91c8535ac6336ce11d5b35ba74cad4d19aab1666962c345b60374b72c8e335cab3277746ce281bc139666bf6cf81c91b0547484ea3d93638d56568e82dd01385c744accc1d14ba53 else 0x67c4cd45d4bb2f67036d2499f2b72560e0cb59c3732086a5ce5298e734a6)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<12331 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-12331)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg101 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg102 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg103 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg104 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg105 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg106 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg107 : ∀ i : Fin 64, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg108 : ∀ i : Fin 64, wantedMask (6912+i.val)=outRhs (6912+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg109 : ∀ i : Fin 64, wantedMask (6976+i.val)=outRhs (6976+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg110 : ∀ i : Fin 64, wantedMask (7040+i.val)=outRhs (7040+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg111 : ∀ i : Fin 16, wantedMask (7104+i.val)=outRhs (7104+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<7120) : wantedMask i=outRhs i := by
  by_cases he0_56 : i<3584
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
  · by_cases he56_84 : i<5376
    · by_cases he56_70 : i<4480
      · by_cases he56_63 : i<4032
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
              · have h := outPg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
        · by_cases he63_66 : i<4224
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
              · have h := outPg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
      · by_cases he70_77 : i<4928
        · by_cases he70_73 : i<4672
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
          · by_cases he80_82 : i<5248
            · by_cases he80_81 : i<5184
              · have h := outPg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := outPg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
            · by_cases he82_83 : i<5312
              · have h := outPg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · have h := outPg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
    · by_cases he84_98 : i<6272
      · by_cases he84_91 : i<5824
        · by_cases he84_87 : i<5568
          · by_cases he84_85 : i<5440
            · have h := outPg84 ⟨i-5376,by omega⟩
              rw [show 5376+(i-5376)=i by omega] at h
              exact h
            · by_cases he85_86 : i<5504
              · have h := outPg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := outPg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
          · by_cases he87_89 : i<5696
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
              · have h := outPg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
        · by_cases he91_94 : i<6016
          · by_cases he91_92 : i<5888
            · have h := outPg91 ⟨i-5824,by omega⟩
              rw [show 5824+(i-5824)=i by omega] at h
              exact h
            · by_cases he92_93 : i<5952
              · have h := outPg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := outPg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
          · by_cases he94_96 : i<6144
            · by_cases he94_95 : i<6080
              · have h := outPg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := outPg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
            · by_cases he96_97 : i<6208
              · have h := outPg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := outPg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
      · by_cases he98_105 : i<6720
        · by_cases he98_101 : i<6464
          · by_cases he98_99 : i<6336
            · have h := outPg98 ⟨i-6272,by omega⟩
              rw [show 6272+(i-6272)=i by omega] at h
              exact h
            · by_cases he99_100 : i<6400
              · have h := outPg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := outPg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
          · by_cases he101_103 : i<6592
            · by_cases he101_102 : i<6528
              · have h := outPg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := outPg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
            · by_cases he103_104 : i<6656
              · have h := outPg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · have h := outPg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
        · by_cases he105_108 : i<6912
          · by_cases he105_106 : i<6784
            · have h := outPg105 ⟨i-6720,by omega⟩
              rw [show 6720+(i-6720)=i by omega] at h
              exact h
            · by_cases he106_107 : i<6848
              · have h := outPg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := outPg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
          · by_cases he108_110 : i<7040
            · by_cases he108_109 : i<6976
              · have h := outPg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := outPg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
            · by_cases he110_111 : i<7104
              · have h := outPg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := outPg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2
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
