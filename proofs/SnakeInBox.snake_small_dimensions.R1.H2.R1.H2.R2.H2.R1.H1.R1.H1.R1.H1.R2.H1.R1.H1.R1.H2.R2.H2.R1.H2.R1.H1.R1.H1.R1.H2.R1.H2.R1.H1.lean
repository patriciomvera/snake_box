import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 45).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3540d403480d103400cf03380c503100b702d80b502b80ad029c09a0254094024c0920244090022c08a0224088021c07a018c0620184060017c05e017405c0168051012c04a0124048011c0460114044010c04200fc03d00f003b00bc02e00ac02a0094024006c01a00640180058014 else 0x67819a0664198065c1960654194064c192064418e063418c062c1890614182060416c05ac1640578157054414d052413c04d813304c813104c012f04b812d04b012b04a012704981250490123043410c042c10a04241080410103040810104000ff03d00f103c00dc03680d8035c0d6) else (if page < 3 then 0x9ac26709982650984260097c25a0964258095c253093c23d08f023b08e823908e023408c022f0860211083820d082c20908081ff07f01fb07e41f607d41f307c81f007bc1ee07b41ec07ac1ea07941e407881e1072c1ca07241c8071c1c607081c006fc1be06f41b806c81a4068c1a0 else (if page < 4 then 0xd983620d843600d7c34f0cf833d0cd83350ccc3300ca03250c903170c583150c503130c182e10b7c2dd0b702d70b582d50b502d30b482d10b402cf0b382be0aec2b60ad42b40acc2ac0aac2aa0aa42a80a9c2a20a842a00a7c29e0a742980a5c2960a5429409e827909d427309c426c else 0x11ac458114444f113444c112c44a112044210f843a10e443810d843410cc43210b442c106c41a1064416103040b102840910203fb0f683d60f4c3cf0f383cd0f303c40f0c3c20f043c00ef03b90ed43ab0ea83a90e7839c0e283890e203870e1837a0de43780ddc3750dcc3720db436a))) else (if page < 8 then (if page < 6 then 0x143850d143050b142850914205071414504140c4f113b84ed13b04eb13a84e913a04e713984e4138c4e2136c4d613444c913044c012fc4be12f44bb12e84b912e04b612d44b412cc4b212bc4ae12b44ab1260494123c48e1220484120c47e11f447c11ec47a11e447811d847411c8471 else (if page < 7 then 0x16a85a81678599165859516505931644590163c58e162858916145841608581160057f15f857d15e857915e057715d856d15b056b15a4568159c5661594560157c55e1574552154054f153854d151854014fc53e14f453c14ec53a14e453814dc52f14a8525149051a1450511144050f else 0x18c463018bc62e18ac629189c625188461f18606161854610183860d183060b180c60118005ff17f45fc17ec5fa17e45f717d05f317c85f017b85ed17b05ea17a45e817945e4178c5df17785d917545d317445ca17245c817145c4170c5c216ec5b616d45b416cc5b216c45ae16b05ab)) else (if page < 9 then 0x1b2c6c51afc6be1af46bc1aec6ba1ae46b81adc6b61ad06b31ac86b11ab46ac1aa06a71a906981a586951a286891a186841a0c68219d467419c867119c066f19a8669199c66619946641988660197865c196465619506531948651193864c192c64a1924644190463f18f863c18d4632 else (if page < 10 then 0x1d887611d8075f1d7075b1d687591d607551d4c74b1d187431d087381cd47341ccc7321cc072e1ca87281c9c7251c907211c8071f1c7871b1c687181c587151c507131c487111c3870c1c2c70a1c247081c1c7061c146fc1bc46f01bbc6ee1bb46ea1ba46e81b9c6e61b906e21b546cc else 0x2028809201c7fe1fcc7f21fc47f01fbc7ee1fb47ec1fac7ea1f947de1f607d71f587d51f507d31f307cb1f287c91f207c71f187c51f107c31f007be1ef47bc1eec7ba1ee47b41eb87a31e687961e547941e4078f1e3878a1e247881e107831e087811dfc77d1dec7791dd876f1da4763)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x22ac8aa22a48a8223888d221c8852210883220888121d487321c887121c086f21608572158854214c8522144850213c84a2120847211884520d883420ac82a20a4828209c82620948232088821208081f207881d207081b20688192060817205881520508132048810203c80e203480b else 0x255c955254094f253894d250093f24f893d24e493824bc92e24b492c24ac92a247891d247091b24689192460917245891524509132448904240490023f48fb23e88f923cc8ed23b08eb23a88e923a08e523708d923608d723488d0233c8ce23348cc232c8be22f48bc22ec8b622b48ac) else (if page < 14 then 0x275c9d627509d027389cc27249c7270c9c126f49b926e09b626d49b226c09ac26ac9aa26949a0267c99e267499c266c99a2660995264c98c2618983260498025f897d25f097b25e897825d497325c897125c096f25b896d25b096b259896525909622584960257895d257095a2564958 else (if page < 15 then 0x2980a5f2978a5c296ca5a2964a582948a512938a48291ca452910a422904a3e28eca3328c8a3128c0a2f28b8a2b28a8a2928a0a21287ca122840a0f2838a0d2830a0a2824a08281ca0628089fe27f09f927dc9f527c89ee27b49ec27a09e4278c9e227849e027789dd27709db27649d8 else 0x2eccbad2e64b772dc4b4f2cd0b322c90b222c84b1f2c78b1c2c4cb0e2bf4af62bc4ae02b0cabb2ab4aa72a3ca8e2a34a8c2a2ca8a2a24a882a1ca862a14a842a0ca7f29f8a7d29f0a7929e0a7729d8a7329c8a7129c0a6f29b8a6d29b0a6b29a8a6929a0a672998a652990a632988a61))) else (if page < 19 then (if page < 17 then 0x3a50e913a40e7c39ece6f39a8e5b3958e453900e293850e0f37e0df33728dc93700d9035d8d6e359cd653590d623584d5f355cd523508d3d34e0d2c349cd0633fccf833cccf233c0ce93364cc332f8c8b3214c8331dcc6b319cc65318cc613174c4730ecc353088c0d2fdcbe32f74bc3 else (if page < 18 then 0x411504040f90374065018405d01640550073ffcff83fd8ff53fccff23fc0fe93f64fd23f34fcc3f28fb43eb4fa63e84fa03e78f703dbcf6d3db0f6a3d84f5b3d20f463cf8f373cd4f323cc4f2f3ca0f233c50f023becef63bd4ef33b68ed53afcebd3aeceab3a7ce9c3a68e983a58e95 else 0x48e5221484520147d91ee477d1d147151b7469d199462d17d45b9160454514544ed13544a111b443d10643fd0f543b90e643710cf42cd0ad42a50a642950a242850a0423908c422907941e107741d50744195064418d0614181059416105541510534149051414104b41290494121046)) else (if page < 20 then 0x50d543450cd43250c543050bd42950a14275091422507d41e507541c506d41a50654135049411504140e50314095019405501140350013fe4ff53824dfd3734d9d35c4d593484ced3304cad3204c6530e4c252ff4be12e74b5d2cb4b0d2b44a9d2a34a5d28749d926649612534919242 else (if page < 21 then 0x5269498525d4965255492523d48d523148b522948952214875219485521147c51ed47a51e547851dd47651d547451cd47251c547051b546c51ad46a51a1467519946551914635189460517d45e517545c514544f513944d513144b5129448511d445511144350f143b50e943850dd436 else 0x5425508541d506541550154014ff53f94fd53f14fa53e54f853dd4f553d14f353b94ed53b14eb53a94e953a14e353894e153814db53454c953154c4530d4c252fd4be52f14ba52e54b852dd4b652d54b452cd4b252c54b052bd4ae52b54ab52a14a652954a352894a1528149e527549b))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x568d5a1568159b565d595564558d560d57e55e557455c556f55b1569558d560557955d5565551554154f553554b5521547551153a54e153754d953454cd53254c553054bd52e54b552c54ad5265495524548d5225485520547951d547151b546951954615175455514544d512544550a else 0x5a3968c5a216865a0d68159fd67d59e567759d967559c967159a9669599566259856545931645590163b58e163658bd62e58b5625587d61e583160b5825608581d60658155f957d95f157c15e757715db57695d957515d057355c557115c256fd5bd56ed5ba56e15b556d15b256b15ab) else (if page < 25 then 0x5e8579f5e7979c5e697975e597955e4d7925e4578c5e2d78a5e0d7805de57735dc17665d757595d5d7565d4974e5d357445c9171b5c557145c3d7085c117035be56f75bd56f35bad6e95b7d6de5b616cf5b296c95af16ba5ae16b55acd6b05abd6aa5aa56a45a856a05a756995a61697 else (if page < 26 then 0x6135848611d84260fd83e60f583a60e583660cd83160bd82c60a1824608d821608181e607181a60598116035808600d80160017fe5ff57fb5fe17f75fd97f55fc57f05fbd7ee5f8d7e25f817de5f757d85f557d15f257c25efd7be5ef57ba5ee17b75ed97b25ec17ad5ea17a45e8d7a2 else 0x648d921648191e646d917644d911644190f643990d6429908641190264058ff63f98fc63d58f263bd8ee63b18ea63a18e363858df63758dc636d8da63658d463218c763158bc62d98b562d18b162c18a862918a362818996255893620987e61cd86c619d8666195863617d85b6161851))) else (if page < 30 then (if page < 28 then 0x672d9c567119c267019bf66f59bc66cd9b166c19ac66a19a766999a4668d9a266859a0667d99e667599a6661997665999566519936631985660d98165fd97965e197765b596b6591961657d95a655d955653994d653194a6511942650594064f193b64dd93564d192e64ad92a64a1926 else (if page < 29 then 0x6a85aa06a65a986a59a8a6a1da7e69eda7369c9a6f69b1a6b6985a5e6975a5c6969a576955a546945a4b6919a4568e9a2f68b9a2d68b1a2b68a5a266885a1e6865a186851a1368319fe67e59f567c19ef67b59ec67a99e9679d9e667959e4678d9e2677d9dc676d9da67559d167399cd else 0x6db5b6b6da9b686d99b626d79b5d6d6db596d3db4d6d25b3f6cedb3a6ce1b376cd5b326ca5b236c79b1d6c71b1b6c69b196c61b176c51b136c45b106c35b076c0db016c01afe6bedaf76bd9af26bc1aed6bb1ada6b61ad56b51abd6af1abb6ad9ab56ad1ab26ac5aab6aa1aa76a95aa4)) else (if page < 31 then 0x712dc4a7119c3f70f9c3d70f1c3a70ddc2f70b5c28707dc197061c127041c087015bff6ff9bfc6fedbfa6fe5bef6f85bde6f59bd56f51bd26f2dbc76f15bc06ef5bb96eddbb66ed1bb36ec9bb16e9dba66e91ba36e75b9c6e6db9a6e65b926e45b8b6e15b806dedb7a6de5b736dc9b6e else (if page < 32 then 0x73ddcf673cdcf273bdcee73a9ce87399ce17381cde7371cd5734dcd27331cca7315cbd72edcb972e1cb772d9cb572d1cb272bdcac72a9ca67295ca27269c987251c937241c8e7209c8171f5c7c71edc7671cdc7171c1c6c71adc657185c60717dc5d716dc5a7165c577145c507135c4c else 0x76dddb476cddae76b1dab76a9da976a1da5768dd9d7639d8d762dd8975e9d7875d9d7575cdd6f75b9d6c75a9d6975a1d677591d5e756dd59755dd527545d4b7525d48751dd447505d4074fdd3d74edd3974d5d2c7495d237489d157445d0c742dd097419d047409d0073fdcfd73e9cf9)))) else (if page < 38 then (if page < 35 then (if page < 34 then 0x7a05e7e79dde7379c5e7079bde6c79ade6a799de64798de627985e5b7965e567931e4778e5e3778d9e3178bde2e78a1e267891e237881e1f7879e1d7871e1b7855e107839e0c781ddfd77f1dfb77e9df677b5de977a1de57779ddc7769dd9774ddcb7721dc17701dbf76f9dbb76e9db9 else 0x7d91f627d85f5d7d71f527d45f507d2df457d0df407cedf3a7cd9f347ccdf2e7cb1f2b7ca9f297c95f217c81f1f7c79f197c41f0f7c01efd7be9ef97be1ef47ba9ee77b7dedd7b3dece7b2dec57b05ebc7abdeae7ab5eac7aa5ea87a9dea67a95ea47a59e947a39e8d7a2de8a7a25e85) else (if page < 36 then 0x7fadfe77f99fe57f91fe37f81fdf7f79fdd7f71fdb7f61fd67f51fd37f41fcd7f31fcb7f29fc97f15fc37f09fbd7ef1fbb7ee9fb97ed5fb47ebdfad7e99fa07e7df9e7e71f9b7e65f967e39f897e1df867e15f847e0df807dfdf7e7df5f767dd5f737dc9f6f7db9f6a7da5f687d99f65 else (if page < 37 then 0x81e607781da06d81b206b81a2061817e05a8166058815604f813a04c812e049811e044810e03e80f603980ca03180c2022808601e807601c806e01a80660168056014804a011804200e803200b8026007801a003800a0017ffdffe7ff1ffb7fe5ff67fd1ff37fc9ff17fc1fef7fb9fec else 0x849a123848a121848211f847a11a8466118845e116845210d842e109840e10284060fa83de0f683c20ed83b20e883960de83760dc836e0d9834e0cb832a0c983120c283060c082f20bb82ea0b982e20b682ca0af829e09a8262097825a091824208f822e08a82220868216084820e07d))) else (if page < 41 then (if page < 39 then 0x873a1c9870e1bf86ea1b986de1b486ca1b186be1ad86b21ab86a61a5868e1a2867e19d866a199865e1968656194864e192863a18d863218b862618285fe17e85f617b85d617485ce17185b616c8592163857e15d8566157855a152853a14d851e145850613984e213284c613084ae128 else (if page < 40 then 0x895e253894224f893624b892a246890623e88ce23288c622f88ba22c88ae227889a2258892222887e21e887621c886e21a8862217885a2158852213884a211884220f883220b880a1ff87e21f087ba1ea879a1e587921e3878a1df87761db876a1d987621d7875a1d5874e1d287461cf else 0x8b522d38b4a2d18b362ca8b262c88b1a2c58b0e2c28b062c08afe2bd8af22ba8ae62b88ade2b68ad62b48ace2b28aba2ac8aae2a98aa22a58a9229b8a662988a462908a3e28d8a3228a8a1e27e89f627c89ee27a89e627889de27189b226a89a62688996263898a260897225b8966258)) else (if page < 42 then 0x8cea3398ce23368cd63348cce3328cc63308cbe32e8cb232b8caa3278c9a3248c8e3218c8231f8c7a31c8c6e31a8c663188c5e3168c4a3118c4230d8c3230b8c2a3048c0a3018c022fe8bf62fb8bea2f78bda2f28bbe2ec8bae2e88b8a2e18b822df8b7a2dc8b6a2d98b622d78b5a2d5 else (if page < 43 then 0x8e5a3958e4e3928e4638f8e3638c8e2e3898e223878e163848e0a3818e0237f8dfa37d8df23778dda3758dd23738dca3718dc236e8db636c8dae36a8da63688d9e3668d963648d8e3628d7a35d8d6a3578d563538d4a3518d4234f8d3a34a8d263488d1e3468d163448d0e33f8cf233b else 0x90c241e904e3cb8f263c78f163c48f0e3c28f063bf8efa3bd8eee3ba8ee63b88ede3b58ed23b38eca3a98e8e3a18e8239f8e7a39d8e723998e62397))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2786 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 34, refAt (2752+i.val)<9265 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2786) : refAt i<9265 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4211, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2786) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4211, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 159666682817227653 376974697948061174 186551769312726094 183596269169872722) (.w4 140389890359630078 139550245728489374 142077103832502062 391887103660591502)) (.seq (.w4 390628849787930306 85544201690098466 305898379142437085 293085821680026694) (.w4 264658635844944266 264520389438934138 116745004540959014 107878581263992386))) (.seq (.seq (.w4 86065309978399994 295771786970599214 107316593459532982 134198798117703510) (.w4 186130244037449982 60880923158974322 388517757397838714 136735413497735166)) (.seq (.w4 122233959850512142 230177856702057630 305901166540164050 186129556847660110) (.w4 138137119863279442 104645192563365430 60880923158974322 388517757397838714)))) (.seq (.seq (.seq (.w4 38780012623013886 34974440814744530 134193618474041346 58625239592442110) (.w4 161498894399114306 140249500717223726 226525060106620870 106753123941947886)) (.seq (.w4 56085583526694134 188943370309667838 137998800676395406 199781080330735486) (.w4 186130244037448802 60880923158974322 388517757397838714 338695843886376958))) (.seq (.seq (.w4 223002409454473710 13866205392476654 8940122735314490 149117135031174778) (.w4 362621724570489014 132937615482891038 391887103660593642 139546912856805858)) (.seq (.w4 388509481070693354 60879956779930722 57608773588429690 58760334709299606) (.seq (.w4 188944963869413722 339113891188378702 69738713356897234 103232642150106734) (.w4 122375002187695666 138137119907058858 134198798042863150 106715969054903198)))))) (.seq (.seq (.seq (.seq (.w4 191340735161765374 199923299658435662 377962140871858807 30755425645170406) (.w4 27377562718611959 206110741082083134 27796407943234222 211116988498154)) (.seq (.w4 11188976351379470 176421796814979398 303506361730143122 23856041756531066) (.w4 181491601950966126 134194133949158430 243833597988509950 271135754904371594))) (.seq (.seq (.w4 264520943478843894 219905592003725978 142498409967064998 377814350971472242) (.w4 80434444923512230 163612100001337798 214421000605470910 139265485060905590)) (.seq (.w4 85922004240505026 104640180530384594 119427709786984166 186137249160304182) (.w4 388509111647407954 178674119874684926 391039113575333942 50463702378713986)))) (.seq (.seq (.seq (.w4 209636479857791946 33285985816881454 258192266089267754 225957587470847778) (.w4 139122363885227862 223565599907449898 264520213333609414 197526772208438234)) (.seq (.w4 32443175887377974 239755997878780778 180360591198716158 127589187009194298) (.w4 32440929756712850 138420248422715878 140676145608724170 203302957847351630))) (.seq (.seq (.w4 62278136377050862 223569572768589062 56087365984390106 110835017765686522) (.w4 55947380118981526 186553569011505314 107316593459532986 135465938024075094)) (.seq (.w4 157279058962485486 182467482207360170 390768775444245210 371336878825997750) (.seq (.w4 226380529954525626 139122634616021494 145316110452592466 110834128725807586) (.w4 295764760384704406 371382040539762558 155871318891767053 244251704244113350))))))) (.seq (.seq (.seq (.seq (.seq (.w4 114913870885361874 137998804952356158 199923707633404906 157279058962485486) (.w4 329124136649952158 295764760356137822 360223281901539198 347273891016911163)) (.seq (.w4 138557253482127498 181208498407051158 149121172175397366 109142590397812626) (.w4 184439826468900806 391885256566834862 121253423082312014 139265485060246798))) (.seq (.seq (.w4 295764760283916602 139545431093612446 199923707633404906 157279058962485486) (.w4 311955653185705130 360220958091455266 371382968385866830 166004203297515589)) (.seq (.w4 107321167823963822 109989540607890994 139128342350728270 329124136649953122) (.w4 149116022871370590 293340944114062506 142078229023098418 229617384832830858)))) (.seq (.seq (.seq (.w4 8945663255970262 139545431058613082 190358785369246698 109995420386529774) (.w4 19496576840961102 138560303145877506 226381122689372398 388515880721911090)) (.seq (.w4 186137249178133154 5281990778660862 135602870110588718 122374697382514058) (.w4 56367067147078614 289428433903100050 70551314433038 137997353018270198))) (.seq (.seq (.w4 152493284243345278 295624774534631458 388515356735900574 110841765151051618) (.w4 289473161809831050 135602633816737909 113086035992845086 56087365984389250)) (.seq (.w4 186697111081782466 135465933642993490 360783744880415202 360220958324236962) (.seq (.w4 371347784013777998 166005831380279331 69314971931055942 70963722129218) (.w4 165974616457683446 16536927807416790 70963900256698 138565079006650870)))))) (.seq (.seq (.seq (.seq (.w4 334438957583241306 8093000464406342 49047528155185154 119139212718707742) (.w4 30752977669132154 135464048191277174 139263973247881590 58056556960747854)) (.seq (.w4 116888323194160698 147285919938713138 114071185612277634 289432385273005634) (.w4 360783744857083730 107323667244589730 390626942814464802 159635992259531946))) (.seq (.seq (.w4 32440955436476514 21893623708721658 147284081651155062 56368845262622478) (.w4 116886072770761038 138004439873164514 135464048152350590 157279058962485486)) (.seq (.w4 311955653185705130 360220958091455266 371382968385866830 76182999357007937) (.seq (.w4 244254049304643202 76635013521414354 114913870892698566 117449490898687294) (.w4 109989729782272490 199920877249828026 186130244075327242 388515356735900574))))) (.seq (.seq (.seq (.w4 371382040730215562 60172730292313589 380591417799281566 298724443958083842) (.w4 195281376283920006 312236213364261486 161498331751842186 137998804737532118)) (.seq (.w4 200062555307446142 104642417989980398 118857054781777934 388511937799589114) (.w4 116744269984237098 107876996468247494 199782558045377786 145316372680746122))) (.seq (.seq (.w4 360223281678585750 166000205007069399 67668882948685826 67629837136374041) (.w4 111253923145647002 269868366756777834 137994943658400598 134197994914778966)) (.seq (.w4 106752621304941470 121953206359494550 107876996482927594 145316372490687738) (.seq (.w4 207943266253739178 246259678896002606 373732285154922937 379085953270092270) (.w4 353077482 0 0 0))))))))
def a0 : List (Nat × Nat) := [(411,10080954328123530982707730326839368),(1693,40047821165930208312305640799082758283),(2775,68008534443394507660132416),(2563,2687546084951101693497187228929634261958918175),(2312,19786767287204044509491428832899616345489321131537439146745890),(2056,42041744306580179814302380782473330827),(2638,557139213451324394774628728896),(2101,42706013382169186380107771615291965504),(480,71587282918591060743832969475644725792735233338254980902522445853),(1749,12856981848158220809929995408384580732116291135159300742709279),(2693,87497079417334665283452878389739101288896421360300888713535658661744624505311316132754825612053983012294974049509786611456548878)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 13871586927127061 246224571728330870 295763553612009262 107316593459531918) (.w4 157278797020467030 139128527370259358 199923948131781938 56086562840849186)) (.seq (.w4 186558873262164986 161085976410920494 157320320751308834 137996476788841825) (.w4 136729129737751454 244253632873957807 161358895630064298 122514657372475766))) (.seq (.seq (.w4 108017733909679046 188943705325767674 360783745052907286 186553221044572642) (.w4 360229457802628990 329120717706044066 106757619578940254 55945468808340742)) (.seq (.w4 110836800336631970 200064037146924270 213575608143941330 23574794216086150) (.w4 29343781355192926 116323694142096186 140389933205235166 30189155601945906)))) (.seq (.seq (.seq (.w4 263292690423775903 269588674131070401 181063058995482258 180500104621791162) (.w4 361913351180584474 70705930110494 146019428527054138 372502627532745050)) (.seq (.w4 192888954931187137 96056327509973170 66781671338609486 190916100361627966) (.w4 122372949151385898 131663706433588082 59041294181795370 123078083985082478))) (.seq (.seq (.w4 107315901971243414 146017796436332242 136307806434071722 179373036439543930) (.w4 372464595570862898 135038039020869710 112942553948167482 134053421906723070)) (.seq (.w4 145034214565680742 275641189421483770 186693971409569422 199781080521314130) (.seq (.w4 190914687370073654 134619820824792946 116604511725095334 57494410175778230) (.w4 124063852030265122 109004914962009758 122654441353579690 245659603125870994)))))) (.seq (.seq (.seq (.seq (.w4 302518965745814466 133492782728286078 329117805667488938 360229457811549022) (.w4 18648282268730979 178389836867245946 361913295544451150 30751478391571894)) (.seq (.w4 341080851763266458 101685942833580282 262969730215119438 190916095949996650) (.w4 186129732973563762 18649347495199235 94508230998852506 231164427832334314))) (.seq (.seq (.w4 143352468518274638 62839840471318918 113086018733937886 138138056161433190) (.w4 140391745821808174 143909740635164530 116603480937008882 99010783806557746)) (.seq (.w4 103233741657409426 122232203116744106 122654441342307354 245659603125870994) (.w4 302518965745814466 133492782728286078 57495668590971802 225395500710170522)))) (.seq (.seq (.seq (.w4 145320310975698226 186135372492771082 18694822551431166 38774717834797537) (.w4 228493795824310798 30751478378731750 49194586744786842 373874586264732750)) (.seq (.w4 34974440877916290 4610142931451906 101830146360543985 227222713126947658) (.w4 4574387264366910 134339668669039106 32440560453361318 199781080359309210))) (.seq (.seq (.w4 139123291655312950 144612161061852302 116603480937008882 99010783806557746) (.w4 103233741657409426 122232203116744106 122654441342307354 245659603125870994)) (.seq (.w4 302518965745814466 133492782728286078 57495668590971802 290136025401465094) (.seq (.w4 388515356526055458 360223281903510666 213717261551043091 633320855906350) (.w4 140245764019258158 8948424850083050 145034214469861846 146018539650223246))))))) (.seq (.seq (.seq (.seq (.seq (.w4 57495668510753298 131663401709017926 71708222169353458 122654424107910722) (.w4 75937107113872786 138137119863279442 104501830809751250 144612160998018354)) (.seq (.w4 290136025401465094 388515356526055458 360223281903510666 257619996107121047) (.w4 266627534749630850 97183657580232902 269726314993885498 139124833488539458))) (.seq (.seq (.w4 269764261035312026 13019074519040817 49332039470223138 145040390631522558) (.w4 139124833493126922 70550217658422 22166182681313446 112664734103834626)) (.seq (.w4 13862769438558314 116603901892169634 55524725283817010 122654441353579922) (.w4 146016134258566326 218885766025383950 101686278015620818 186128551847988678)))) (.seq (.seq (.seq (.w4 311948854328890550 133495608892133206 105907315880561562 109004940776246130) (.w4 81983330083474602 86487350674000542 330666463416879402 388509464040246250)) (.seq (.w4 80154434535892106 109006920938982427 127864464229597522 138840927511055602) (.w4 330666463641929266 104500860143471002 144607896095493426 225400319764398474))) (.seq (.seq (.w4 145320310975698226 186135372492771082 11939423110375422 332783444277923485) (.w4 31596543375911242 133492782747553610 186129784482106674 79991923190091)) (.seq (.w4 3166733420800382 13863005662151278 139123222878162926 140807983935064986) (.seq (.w4 190917281478812054 135464267365946550 390626943073067682 387204379171558570) (.w4 387277753109644946 61857388428336629 107315785983395394 262264487022401078)))))) (.seq (.seq (.seq (.seq (.w4 144900580852695066 97183459917373338 204425443250608394 113789985463542074) (.w4 116182539789993866 56367092862617182 134336129578108918 137433080465005426)) (.seq (.w4 138137119863280826 190914476916676150 140813507237842226 387417425422914730) (.w4 264659022305626109 5812966704484178 37225093587992766 334184694449383742))) (.seq (.seq (.w4 122097770654273538 139543292133969302 140807983935065810 80864096021684539) (.w4 55804885995163186 145030486655967546 138138056210066178 116886111308551730)) (.seq (.w4 387243603719028854 138841829477258806 247209497966748758 185005082870351970) (.seq (.w4 144608759405939610 290136025401465094 115592485456383754 122097770870804334) (.w4 55805959742621578 139543416646862402 138981797302734546 371480326642142423))))) (.seq (.seq (.seq (.w4 139543292133969302 341080851809144530 80997983047977210 145030486472066610) (.w4 14013535741086370 199923299613747970 185002995524112242 75509959752094866)) (.seq (.w4 200061529070964742 186553367148039146 387280063802187830 327296846876446773) (.w4 302515594247342178 186553221087041798 135464267365945042 388517757593133730))) (.seq (.seq (.w4 214528349862307838 373693580079335534 155163327893012482 261142633959464598) (.w4 113650197048790170 13867455117725074 33145170295754854 47077422191542986)) (.seq (.w4 231729250347189550 187957404758646610 30610612047653630 236515755131342646) (.seq (.w4 186549853747744870 149537655283979450 77055744193795242 86487350693399026) (.w4 117589446696963950 125333413488987538 387242302595730570 360681426))))))))
def a1 : List (Nat × Nat) := [(1083,11155924517833515456196450138169483),(619,130571072865337058436382864),(1032,68009161632693013784887360),(2061,40047557457461718979268553905475403914),(1509,212278726142795733112755343259786753299695670747475540140945022988),(32,403928495661660959944277822029789712126530078739555451153066199098933426098774028),(2642,2687559699236582118563176646895013451614511135),(2325,191583959097292255868115410857504344312395359990136928),(1756,2698718237781886035294215843106660831741509772),(2126,554103752900561159543654924300579545045837502439245398087667090172061406227229266317399916550),(821,147498100627510491568734376),(482,407091144565023968126088717183706693435391315959939096),(2149,4766923378842408529520766097096768),(84,990420041180426421511644127374),(2751,3371866503986492456335268024939774550552718623595398938643618555143717788555499567803792935027931422385787010677658062949612315876266178755007275039)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 201894079597456125 86486775303051882 207803761527035738 220332868199844478) (.w4 122233405657124522 63546289665543386 55522650849741662 193307752992544594)) (.seq (.w4 225397463532115314 139546912856806894 200064436531825642 145320310926284338) (.w4 390626943001759498 210095118110108450 187822693170750541 113928944715633890))) (.seq (.seq (.w4 187964894186539118 236796985476193958 107314652086737014 122515460448784082) (.w4 11199975828920439 70375198622758 3166771941933230 334044833101185898)) (.seq (.w4 262127744703074306 13866716505643594 371797634420510626 373457119820189721) (.w4 280704315716735030 187114079459938310 139545431265972086 140394498838170602)))) (.seq (.seq (.seq (.w4 81138900905299962 135465937895497730 140808280288460918 191336122312104054) (.w4 143487566838568182 5811841470369770 26248218036477214 125052330376105986)) (.seq (.w4 261142509265293150 137998800409922714 140810590946135934 48873574422089706) (.w4 23997208519312302 46655914084860098 145738086616335098 86487445270241458))) (.seq (.seq (.w4 373730030483972275 22166182347211506 81561521567109122 97183657453884638) (.w4 137441554344774302 185285187773992786 94929959322981526 4154232053894310)) (.seq (.w4 32444365621232010 136450675189420086 107320970032122266 262264486987664794) (.seq (.w4 144889920720012018 231728099446034434 261142509318507994 137998800409922714) (.w4 185427291037568894 144226421419872162 231733262011410789 76916067579141970)))))) (.seq (.seq (.seq (.seq (.w4 187961523581816598 138987119734493186 139545383755652970 113929520241249258) (.w4 56086365272345542 114632378701778114 115337522150967462 191336118016871882)) (.seq (.w4 144607896160507126 75791512034673034 228454476419502134 3176787940935150) (.w4 13862769333174894 144329882825171123 146023543007420594 210338329075191098))) (.seq (.seq (.w4 138138056106774506 135468686803408430 143486282591178646 56090613012041270) (.w4 199923364085566658 67877073835070650 98562772796903166 125330540963764202)) (.seq (.w4 186554221906696634 185146271413505918 98730481393538198 77901698107247630) (.w4 201328496914139690 133492984668818570 135468686747836046 119138739951570486)))) (.seq (.seq (.seq (.w4 140807983996938566 138137347418560630 311950323168513874 122515258789398938) (.w4 188805179743733306 329120717801723730 388516829747555166 78190572279140386)) (.seq (.w4 278874861695207294 98731469331832946 185002067964006254 81138295292499086) (.w4 114632378737821574 371764228136572126 220328951230300278 138137347418557850))) (.seq (.seq (.w4 311951061941555026 191336122312101030 199926834436576502 107318032508855434) (.w4 360229457838018258 373730030476498063 144327232779124826 146019376889140366)) (.seq (.w4 371764228142206094 133493723315375954 113930499421442042 13867055685766554) (.seq (.w4 114913870991789986 186694379480225086 210057120372297710 329124136449286550) (.w4 371804253193317214 32441350719351665 373451381383696410 280704315716730970))))))) (.seq (.seq (.seq (.seq (.seq (.w4 187114079318904838 210343521632851162 220328835138912650 114913870892697858) (.w4 143908495055852862 186693958593221878 138137119863279442 145320310926284338)) (.seq (.w4 390626943001759498 302519515785145122 197530826783496019 199923707556859074) (.w4 922797351278427 159248975666938254 275918811726027418 55525824899776630))) (.seq (.seq (.w4 208932195382399290 107318028023437574 199923707690815318 239643062649818834) (.w4 67906265678422329 145033484311397938 140812261936272702 134342499170587894)) (.seq (.w4 105627657651949422 186132554876521870 199921817849106258 81138900904643210) (.w4 201612690637920374 107315704378103382 113935554739504026 290136029714515514)))) (.seq (.seq (.seq (.w4 133491812228599562 36944705523718811 12033461129248950 21884806266953078) (.w4 14989180331794983 86771836458434562 30472769393329454 236657450452980250)) (.seq (.w4 135187744229363814 95774826697527726 211599481693081078 55525824899776630) (.w4 153200149993689434 186132206934628338 138138103409349814 102672127552591406))) (.seq (.seq (.w4 220326670559938554 110412010750285490 280425787097418730 293793641117977766) (.w4 188099903181359202 210058013661667114 388515356535230358 329121035399792898)) (.seq (.w4 302526224362449758 185005082833887019 71853800162402090 110410864060597818) (.seq (.w4 140394876862271238 329126473111639226 302554850509398690 144756373351636273) (.w4 6404683471455246 13299699092488510 145030254491795826 231449746740154090)))))) (.seq (.seq (.seq (.seq (.w4 89723380898009142 297450384722824282 138003198448045462 135464048152350590) (.w4 143345270224522506 75932172086347882 118855998102638606 371934987687333867)) (.seq (.w4 5982462128101297 21896029238394882 139545431053242374 143486261110967274) (.w4 75932172086349582 144154748119224334 282956442115315290 138137119863277978))) (.seq (.seq (.w4 144224815154796086 261141482808877013 201192514075298970 144194046038447706) (.w4 55524089587239466 59605803193273754 56087387467878010 4156130526565694)) (.seq (.w4 135602887235800994 139545431093613750 188803414591343594 117448799312744462) (.seq (.w4 77668405253367 28078015864307726 29909183842553746 134338358614360318) (.w4 116604980094901930 122372949154925506 372050900175228934 210340214507900210))))) (.seq (.seq (.seq (.w4 56087048154844354 137998804687460470 133495613187099626 145877990933205006) (.w4 186551674991225718 90849056380654762 99015770262539082 55805564599995250)) (.seq (.w4 330665677499862442 213396363980376474 70551314433038 103094614729632126) (.w4 118862797208882266 107316593459530650 143908155745963862 13867055685766206))) (.seq (.seq (.w4 140854034613735330 121956096814161633 122515434807301718 56085708134353862) (.w4 188802499708262234 139545431093612526 117448799263722474 145320311166537778)) (.seq (.w4 390626943001759498 388515068810433718 125051938285266942 113790380573267634) (.seq (.w4 55804486568840210 71989413767349826 75516093139591162 145877771896557550) (.w4 135894162 0 0 0))))))))
def a2 : List (Nat × Nat) := [(1565,1356855129139375753702275162208),(2092,8738657466493625142571020457501300148723508695638339527843857),(1494,20144898496161853489290),(2149,557121984265979893162044883008),(1036,3885784330769829971168929915139813401668749753647685255943896548899662708051867664448)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 302527177843609649 186693971455844406 199787857789128574 311948777152124466) (.w4 388510271282948958 293371269582856599 107316546141103286 118858635136668770)) (.seq (.w4 36533049036082426 11470120339309594 79703864055862 218116944367132810) (.w4 188945693889994229 55524227226864594 186551275402888754 104643925563084626))) (.seq (.seq (.w4 218049501468628274 141797767632978010 218112133967450246 31596071068307417) (.w4 226385323270147614 183597733782817846 185038858568145150 31599923687395265)) (.seq (.w4 213579344802579354 11048908643575854 329970446734786790 184018546205331302) (.w4 333907810867023598 116744982948023978 185005194537141818 199781080359310518)))) (.seq (.seq (.seq (.w4 140388838152279138 121953206350189874 116886111278934902 141231008146329470) (.w4 178532785269871786 140245974481314294 184302224362766338 56368927008165610)) (.seq (.w4 32443283258934842 110834206039151866 141660401794616410 137998800484896686) (.w4 134198798117703510 190914541252450558 391465045576847218 139544786785340394))) (.seq (.seq (.w4 219768840317340799 240736539927716810 312237523210404738 33988659639946982) (.w4 79704022910202 148940930861179018 32440955425597994 181065780681348266)) (.seq (.w4 33988496738690190 184439873937515663 329256344039002274 79703984641010) (.seq (.w4 218076172036808842 391465045576846102 139122634447987894 139545431093089586) (.w4 183596127464655850 75932013266147582 80015937687750762 242704317816179358)))))) (.seq (.seq (.seq (.seq (.w4 122380181856391554 183595328600609962 292843117395250982 223565007210613701) (.w4 137998804806210878 6832173259003442 236513474590091962 64812355777927262)) (.seq (.w4 55522650754452098 195275758398277934 32450086475598050 142501214680322502) (.w4 218781238298483442 292808066300448058 136447634272619790 138137119863280810))) (.seq (.seq (.w4 134198798055970358 135603763613866238 165969677186828398 22592647127050722) (.w4 134480298822274078 139545431141720234 135604854357692246 163612078302367830)) (.seq (.w4 138560599284453310 114913870900694058 191336113721646334 186128685040735794) (.seq (.w4 236938105132091498 107318028021075070 115479830522072786 242987446227242374) (.w4 166011384814306502 184158334390708706 138138103409350730 30755631724694430))))) (.seq (.seq (.seq (.w4 109568363218534490 261141916536343962 199923441323542058 110836452276507834) (.w4 186553143820490702 377111165032434666 57608335140923878 176415019391061794)) (.seq (.w4 166011152740847986 188107170187389410 119139105137692534 56085660867303018) (.w4 30751237971446978 147145792361534782 186132559065976766 107316593459532986))) (.seq (.seq (.w4 183596127522197334 135604854357692134 112524614910150766 334468214013729359) (.w4 19493158123278958 142750413906706886 306037871084375694 138982077465690114)) (.seq (.w4 141096202002566994 233313251547087466 31599923718852545 186129677175292826) (.seq (.w4 182331439894923771 306033670615407354 141512208330983930 139269380617216170) (.w4 113930735715687678 184015977620772938 238342443477307118 30755369703377998))))))) (.seq (.seq (.seq (.seq (.seq (.w4 141656587934045502 186553221041950638 107316593459532986 133493641797242710) (.w4 135603763548197986 112524614910150766 184021538772064846 104643925576718410)) (.seq (.w4 258886629175630311 295619191094453210 149541483064000630 137998787572209534) (.w4 156440818794927999 79708180775810 186130046392148106 225113746659020626))) (.seq (.seq (.w4 183598597071241334 258887123245502763 44834228614955630 21893623949754370) (.w4 122519953199141162 114636312872289834 109989729658408130 211605357303107426)) (.seq (.w4 186553221203296374 107316593459532986 133493641797242710 75932013378344034) (.seq (.w4 236934995624921194 121811820323971855 141550987500782186 19498625625430365) (.w4 211748670755013482 134194262485574134 134341634624690430 107316546290126774))))) (.seq (.seq (.seq (.w4 122516306629431126 142502546074830394 252453567197680810 334473711364020437) (.w4 30757538714037102 51440567771791590 16828062102492999 139265485146620374)) (.seq (.w4 261139700281056262 114632395861591666 30755369703378114 89865243758892350) (.w4 142501017091379114 137998804780258474 183598154689219562 102213344425875710))) (.seq (.seq (.w4 377671418764921546 78465296734295450 115477941916476602 154604904941291938) (.w4 107316593504358530 133495613129695906 225113708237492258 183598597071249618)) (.seq (.w4 114913870882218390 114632378703480974 191336135240911014 186700199291590194) (.seq (.w4 71658380699646 21892580304556194 56936283650328742 138559413909521962) (.w4 89867343997900094 139406643534302522 112524615060235022 186129466621626474)))))) (.seq (.seq (.seq (.seq (.w4 139545431093613750 138143364951247850 390626942897428022 183603909952081618) (.w4 13869296685916566 141833884122943422 334433103615825033 33285986143639478)) (.seq (.w4 140244909301104954 137715736305281406 266072457646509926 138137119861836942) (.w4 139123291566577918 56087146951019686 30756787116116986 186551168023728046))) (.seq (.seq (.w4 141094935038858798 178532785269871786 140245974481314294 184302224362766338) (.w4 139125877164412650 179371430344693655 212446462174496642 138840927567152026)) (.seq (.w4 225113708004314962 116745992296663966 188943370261695430 141656592057963658) (.seq (.w4 190916499833820330 246369092125824098 107876996474935190 188943361671241378) (.w4 141656592057963658 138138090527986858 183597879868724406 116886210092668466))))) (.seq (.seq (.seq (.w4 118856084193218430 179371430344693655 138701152048711554 246369148965555290) (.w4 275922329186537386 107595521443826854 30756787116116986 186553221040771002)) (.seq (.w4 183598154746629970 140388838152277734 133493233718596914 116889710488915902) (.w4 139129098375605110 185038871375187798 149820685012508909 138566105392022778))) (.seq (.seq (.w4 179660348155044342 183596269198447786 179686715056658686 149815561040896165) (.w4 190351333642274042 138559414079658274 190917272925181098 246369392786509682)) (.seq (.w4 107595521443826854 186554449445850106 190916005925033518 122094012648984366) (.seq (.w4 391465397766786298 186129866093562858 176419506632107190 27514653581710746) (.w4 783 0 0 0))))))))
def a3 : List (Nat × Nat) := [(2149,68008054719962200154898496),(2349,596758131629422842970451058827),(2781,150217925476230824344526987),(2339,46952680419271409278112912806462105181270577504270),(2080,676521393178839668192598729273058438242376),(1554,40213934100584115050346902169563840652),(1162,12103686730035670068688919905200549266874850710127980751421471),(2681,385392714629725559518751744058122594638108528630163183520368047850964932981104657),(1657,40214035522538979165200259059771785355),(1503,818993956547194978127733189717309281384058075115130084060746695827473),(1098,54736315471489905607606959615525849357845991030654539693406651507975186014225),(1839,85574975589139827558212041611597931542849968490853871940087816209),(1005,45309405591604687617867786556076914346049543708688),(553,856080751494629602472367876296045124569301686999201600149283817127953),(799,4563943302059374495249652544766016),(1007,85576532494294364722606449087999672329816303438853805793748566047),(1314,99153451909266092296145742547558168025866895845775618287027347472),(1276,3673275272931774952573517180120637791803299953872256667682954143036905536425558269969),(1056,6654075519310231792190684291037127381421797279311096762395628414165049372),(195,233493157385975628582674971181793103857650450309513224)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 295619581794910989 136308382841864647 70762094991390 198514412898419142) (.w4 187959032485449462 267897118621763438 65801658750930830 56930382174297762)) (.seq (.w4 103232719488747306 107597114877216298 149820822378056698 138843689201765454) (.w4 316448670054551682 184999555311927690 122093943838412734 391470792336284954))) (.seq (.seq (.w4 139122634447987894 186693971455841586 199781080330735486 311948777031800374) (.w4 183603909952081618 329123848648593126 141831638051924830 185037716017056589)) (.seq (.w4 185003253371181881 114076279254486894 56648559293304230 63970920192740578) (.w4 233133361154164510 60172000269245126 186134796686263930 107316593504883894)))) (.seq (.seq (.seq (.w4 390626942897432574 183603909952081618 56087365029044630 109989729543457934) (.w4 199923299682555198 233170942186004215 86486775312226889 233135998127904638)) (.seq (.w4 157700571503071102 112523949379358874 145315530785100898 388509111881245834) (.w4 218889094787175594 187817895776554474 114073380351052938 56648559293304230))) (.seq (.seq (.w4 64107878109875426 58342412919178810 186553221034609062 199787857789128574) (.w4 218889339389154866 185002875426508266 102530578235067614 282955213643777586)) (.seq (.w4 117595107289401570 258893067393500806 201613811628179850 242706684411188842) (.seq (.w4 141801530142560410 137998800484895870 311955636008324990 329120717706039126) (.w4 388510271282948958 113050822703256674 108019503559674958 107318027992106562)))))) (.seq (.seq (.seq (.seq (.w4 152527622577919534 210166351128110265 235101976806364190 163045310163518982) (.w4 14007887879936714 142496833681695930 137717974134755178 184580667113935194)) (.seq (.w4 238201070481248034 132370048207621050 106189340627110402 56648533479589658) (.w4 72130146839758402 68612448601180158 193307752992936390 152494894931711346))) (.seq (.seq (.w4 135322464525813378 107316546259717246 133495613129695906 134198798293471266) (.w4 329123848648595710 348786115752176478 264384707134034922 56092833500430338)) (.seq (.w4 271134063536311086 380214271419421042 186551786500857890 138137119863279442) (.w4 110274692097578542 148841492507856138 157844332711055686 186127641326849802)))) (.seq (.seq (.seq (.w4 181204951876803931 29917786905186926 119139079370899710 233283448766271354) (.w4 75791628113876942 138137119863279442 117452304003700274 379221910462726538)) (.seq (.w4 186129870403998086 348790749907331634 228215172616623082 113935417254150146) (.w4 56085583826329738 107878568498237230 379644170421997422 380214271357162746))) (.seq (.seq (.w4 278875578861953058 117445857231707482 157848692102859838 186553221130162310) (.w4 138137119863279442 133493641797244462 237251414512833634 136733820823481105)) (.seq (.w4 134334896870720338 391472909666819610 139122634608683574 138137119863279442) (.seq (.w4 183601521947773854 141512134386881706 122519953089440014 55521443842691694) (.w4 141937856904234554 110834279027379514 233283448840982370 141101171353261374))))))) (.seq (.seq (.seq (.seq (.seq (.w4 186693971408783466 295623168253037546 142641028701031326 186130931423711162) (.w4 113933961370046403 107598115604596266 188940497005775866 289438591615569294)) (.seq (.w4 141656613763878194 141233434780838426 139546912856805334 135465933729106922) (.w4 142678231894003410 380351297983680973 379785001427637418 184442094374949422))) (.seq (.seq (.w4 56087125466884666 32440955462028282 79704162242402 391465045576851594) (.w4 186129574035787002 107316593459532982 183596127522066262 380378373451356414)) (.seq (.w4 363736650883207625 333768808589623314 154604698658996846 233281365707787530) (.w4 200062555337461586 4161224437209342 114913870900695594 191336113721646334)))) (.seq (.seq (.seq (.w4 186128685040735794 380349605766170730 183599292859748110 233311645197472950) (.w4 32444885518717485 20908852417209310 77898867945046018 320818223744093498)) (.seq (.w4 114632378683038974 191336843916807246 75798744780838862 186693971455840014) (.w4 138137119863279442 133493641797244470 4157358980274430 302518665267056598))) (.seq (.seq (.w4 390626943001759778 275885655857244962 56085583580305750 289432410896796658) (.w4 316452483986558014 391472931123167626 163615840801459450 139546912856805334)) (.seq (.w4 133495608892132330 302518665267057762 390626943001759778 105592654997170978) (.seq (.w4 103234188350265890 160092876708054594 242705163885025874 186132567650144802) (.w4 311956499296751442 329123848648593442 237251655156837214 243128995552762613)))))) (.seq (.seq (.seq (.seq (.w4 237216406095073518 145315530785098878 388509111881245834 266322370006815914) (.w4 55950201862294694 159924893083179398 314066367673477394 34974346051002306)) (.seq (.w4 5981530086244358 165864492457597434 181767957511083510 36103304099729282) (.w4 75932219592081530 145351582640444470 79877172650780393 142360142053445974))) (.seq (.seq (.w4 156116493935252650 242430359032112574 211447713569214 137996541163798702) (.w4 142357071256817814 187959148562158074 75929758367811946 358671149269290111)) (.seq (.w4 56087323065781578 145317485077268022 142357071134531478 137998800382658670) (.seq (.w4 194996233390068790 186129887588454906 197494316339629834 156150045423638882) (.w4 97322432275753142 358817302669497218 28781376880182198 40322911813828614))))) (.seq (.seq (.seq (.w4 140671167808734438 182893921827229522 136590175722607698 228668914432149894) (.w4 40322611144894429 204988917096842762 198094051777782098 228637698773423602)) (.seq (.w4 145597194587148238 190633212380516858 358670835736680803 36103274030370490) (.w4 159959444989584207 11197360170673874 70375219201006 198094051442229422))) (.seq (.seq (.w4 316172130021087738 13871325175554874 228632158003069050 137998800489091106) (.w4 139687512902145018 149397785430659114 366696290237650090 159953518124538098)) (.seq (.w4 19633900014475710 53550620788457994 204985498299336166 182049488268889786) (.seq (.w4 202877257900430414 366696290315245182 159953518124538098 19633900014475710) (.w4 53550620788457994 390653429825209830 0 0))))))))
def a4 : List (Nat × Nat) := [(1314,1109271653573441549325883932736),(1981,348489357620554463435600733835293166288992),(1083,348489357762531330358856991267088103465056),(2760,8301764478987538071616),(2259,2865952045376028602741222535138454674688155665),(1032,11802330664176636624845389096846721458748132248156878557216799),(1624,2636084661623714380963656088912964751639892190977035853853),(2775,6526623942702220079605113909335550688189442303699040457854688478529882179492584349725)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 138840919208040129 202879272282563662 75930493051672966 182893921827229522) (.w4 109991288636773458 205971017268529510 139687637422511910 54405984263574714)) (.seq (.w4 36103377169482982 156124005929390030 135182246999695174 349388101403089138) (.w4 94927992104354350 6123792287989766 176280844655198378 200344876470965122))) (.seq (.seq (.w4 358672489211568354 4292916714087246 208514509812728834 181766677600210978) (.w4 136590175722607670 186129887608509862 186132344387702819 114351804731462838)) (.seq (.w4 198095271437993758 136588350287583458 266885384226802406 187958345281907270) (.w4 197532081076635182 190631923786781866 73089111044198182 56368651952922050)))) (.seq (.seq (.seq (.w4 212586559662655026 79879693888329210 98166685371664762 52003912886954147) (.w4 30751839318508810 44132371807274190 149397136832534210 74954633363522562)) (.seq (.w4 162767168173576378 73089111138046458 56368651952922050 197809123385345586) (.w4 54396659775411706 76624413656294 209066133934115938 85362052259979302))) (.seq (.seq (.w4 197955457367609134 316176450778502646 182894059274447010 136590175722607698) (.w4 149397128269862310 145316054580791378 274624060591510034 28754014802478770)) (.seq (.w4 342907755863541182 159108611845325658 222726286221709090 369513291758114438) (.seq (.w4 136591322519243130 84655478385349114 229760205456607774 208508874735029602) (.w4 186692541231730730 45811630908148859 30751839180101002 36102595439953102)))))) (.seq (.seq (.seq (.seq (.w4 204985498517573582 267898102027719190 108723182464470158 111113950070376502) (.w4 328839504638711518 186551975509035090 162767348556698810 145352321332351482)) (.seq (.w4 127440714210158241 366697889049283666 159955012557023506 11189229797579394) (.w4 6122082891137542 175716133876072618 366134621307081322 4292916745276138))) (.seq (.seq (.w4 137998804780263378 136590175722607662 194997345789091734 113901848889725434) (.w4 111542222738361854 162908631476805530 14145786225168482 6545889007310218)) (.seq (.w4 20055708419031062 156149564061327398 268042103695018362 197671847745754618) (.seq (.w4 365997521766257546 145597194632369450 182048285812002602 98166685348730278) (.w4 107458774234632378 149397278571697358 249433184047272466 492604837534202))))) (.seq (.seq (.seq (.w4 135179210143368002 136308361582674778 222723369649115586 229895118924753478) (.w4 112390161025799662 183175426827946362 98168742618009386 205971017241396950)) (.seq (.w4 139687637422511910 46233670557471930 22871403120625094 112383649758249834) (.w4 133355025988256998 183034680752148154 111116591546700282 150663744175019814))) (.seq (.seq (.w4 380806139363271810 14144820031072845 147567987595218690 108441067394506778) (.w4 55947255614211642 54401067593567354 183033315012454662 111115242928803734)) (.seq (.w4 84658566681661626 145599294889461298 159950760587366274 197949507877704874) (.seq (.w4 96058164777162230 291259339655162118 384013410430421370 111118532793141302) (.w4 98176018231662374 160938285370249402 186553238219198506 46233670796940458))))))) (.seq (.seq (.seq (.seq (.seq (.w4 22871403120625094 369511040983434090 366134831617345034 113797879474760354) (.w4 205972705136674870 74945708629759782 186833360457371834 138280301158143190)) (.seq (.w4 186693971421630498 160937580859823178 388510778116345898 145350925664326826) (.w4 364164283585208657 358952284885291350 231875610060850610 212680369177694))) (.seq (.seq (.w4 137994337890010610 183034685086307322 135323379419123586 204985498439322690) (.w4 247602462827287034 364160091697388994 75509830942132614 51274744526476586)) (.seq (.w4 212680374691470 36099863737599254 156149564371832782 328837739396147846) (.w4 140671167808734438 183034680788717394 161923447618080642 110412689356559530)))) (.seq (.seq (.seq (.w4 54405073705863266 19607731691656898 382454715169310142 36099863822271318) (.w4 142367117207998806 366413704147315334 186557576097637174 317298051402634122)) (.seq (.w4 197812585200686502 75511480165933850 359066553604706346 43277694685873674) (.w4 138840936169543362 98170778450733702 197957312703176910 186558654337324534))) (.seq (.seq (.w4 161923447618080642 75509032035226794 51722046290761002 175712375777723890) (.w4 183034685250405498 347271317264893158 45810058950149214 156149564053980426)) (.seq (.w4 328837739396147846 140671167808734438 183034680788717394 140390586145902634) (.seq (.w4 142360189379612422 295519221607500782 186131584020457433 51721625340186450) (.w4 43288449260650670 156152416017908566 383024631631778242 98316317675038994)))))) (.seq (.seq (.seq (.seq (.w4 145597194632373046 186129672860143402 19644641602734407 45810054607340038) (.w4 54396424573617426 175716309921105126 211916793957782414 298295363695741989)) (.seq (.w4 163469996762016418 208085141926909830 98172578249775998 198094051514454202) (.w4 175716125232272954 186838033371046682 190640041333951470 162767348556698806))) (.seq (.seq (.w4 186130269891399466 43287752723630178 380917649593012674 328834372182935942) (.w4 161923447611002634 108721653297515586 208508874735029410 364163948523622442)) (.seq (.w4 186129376547508126 381339935067384407 186129771623681722 43287752739629166) (.seq (.w4 380916369692758466 328834372182935942 145597143109928458 388510747970310650) (.w4 159923007744054442 221360485247690 382455836155774970 142357290195160258))))) (.seq (.seq (.seq (.w4 175997604468692182 113092551395448126 110979874203570794 186557576097638566) (.w4 63688624846212162 55805886715202402 186129771687778014 360223299081408386)) (.seq (.w4 383727198350255235 328837739396138906 205971017231444566 145313761315985190) (.w4 160937580863231158 360223281691299882 286058528363359010 5981345435157486))) (.seq (.seq (.w4 181767957490244090 345132236418122754 367817428113097070 308433221590778106) (.w4 4301223070341566 137997245604106190 194996233390068790 133070660520186362)) (.seq (.w4 51721904556838666 31883318233466354 156153124588421374 85788658464663818) (.seq (.w4 182892577458555886 135463197819475026 197670743792485606 204995265311872502) (.w4 279548434 0 0 0))))))))
def a5 : List (Nat × Nat) := [(2548,42207147116704342046445346829703045149),(1592,22107777130754472755883836730198273617115544076318),(2775,181107366974402311874425056384747905078762735494316062),(1904,71617067173173524114279311029262409758),(1951,43850312659368006358119731339570403747602443264145),(2728,125132013540254747425038366),(2253,42207167550142630490932164311895908362),(1505,2676323559196146401693509077475085982049345541),(1032,39881403925792490480511058581173895232),(2032,280416599022928202407400058323476005658629),(2587,1551057614343755642571177585541775034613622662277296807965),(2132,3885808420726375639999101559610264188163061855498089865814247433955717523240202264605)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 190632988998967633 286022920974962730 317301826647425418 139686168599013486) (.w4 161924431181582378 364199253148636330 142360850705752897 247638788758114094)) (.seq (.w4 366416083399153142 364161251492440230 179514877786526902 136590175722607610) (.w4 149396904883458554 228775222595523754 367819137426196538 8631298522032250))) (.seq (.seq (.w4 24981336061313042 206536488399209214 270571276765303186 123501116834913702) (.w4 159949858522071890 384010996632193074 156152974576258134 208087933607807362)) (.seq (.w4 142362014822112706 98176319105082138 149403957257373778 145597194629223606) (.w4 110272763667877674 163188689190850246 68195998944957610 54540280107045398)))) (.seq (.seq (.seq (.w4 382746553909448322 382176521674497986 110272033532750442 195001473283722494) (.w4 316172808645841402 163189178769672290 135465512771851562 107604334878430715)) (.seq (.w4 55804108604640934 130537991267878466 126491878668708478 383446281501085293) (.w4 150662477273705110 75515311264437754 186553358457186414 110272789391675266))) (.seq (.seq (.w4 364199115737730758 39484955380098645 33566159408529586 284500963922747966) (.w4 142364699129873410 179937017133992042 149396977976808502 28183888006022266)) (.seq (.w4 222322566434630 205689550825655930 197525337666815542 279444159555769622) (.seq (.w4 107455690483637854 110273412196799566 63689462444396230 55805886715202402) (.w4 186129771687778014 360223299081408386 159948548826767111 8802284559597570)))))) (.seq (.seq (.seq (.seq (.w4 308435889090003890 13862773865912766 40322495412375502 137999363166242022) (.w4 161924431181583414 84658579384241214 208508874735029602 364163948523622442)) (.seq (.w4 149396977945088034 279481324094297258 22873821492351317 114912290534393402) (.w4 370075064770957762 198094051623248974 363317689853348946 186552100183018218))) (.seq (.seq (.w4 162768396565811026 163189178742280698 208508874735029410 364163948523622442) (.w4 388511516849016866 123364557430433790 55524751114309242 102113386586113594)) (.seq (.w4 110982975090396346 229759788839669262 382325041868772990 135468360269892286) (.seq (.w4 61577631293967422 131945074078583650 145599294889461298 145322570128625538) (.w4 360229457876029918 203576787670310663 182051017433482170 24841577597408923))))) (.seq (.seq (.seq (.w4 203582147954933918 134483352665264578 382599421323182942 202603324768063890) (.w4 187533401217771766 197532081076768602 113086027340124110 111119439283825314)) (.seq (.w4 279438880961792742 55804671233690786 364164614288905950 145316436844154566) (.w4 182048152576922806 145597843128783958 388510778146361874 156117494921106602))) (.seq (.seq (.w4 224693239508838578 85086761942847938 18366841455185086 212809239823154) (.w4 214696672780420894 107454852679140838 163189462148514938 132649143962638018)) (.seq (.w4 186693958528600186 182893921827229522 134197363542660178 200455073524028014) (.seq (.w4 56368527435963470 214696977723360810 107455389548480170 82373593478796458) (.w4 117315883002564258 127308248900109958 19643542030850290 70375203602750))))))) (.seq (.seq (.seq (.seq (.seq (.w4 119705323422679214 142366915229188490 181768283841960290 183314746984174646) (.w4 176279079591939814 161928185013015150 30762098852467882 40332743089521870)) (.seq (.w4 317162875773978122 186130269839890114 85051574267350758 214701332820331698) (.w4 58337520806730082 206290141922658414 205831082885318957 372607330230143438))) (.seq (.seq (.w4 137292321333250670 95642537561491010 366696291255518854 159955012557015278) (.w4 11189229797579394 70375203603130 13870732179472558 98311430023349250)) (.seq (.w4 181768163596511186 139687547262800950 295623189668892714 194996856194405262) (.w4 186130239795831630 230989057042098978 98316231852493906 142356392792101414)))) (.seq (.seq (.seq (.w4 137998800489093474 166005461845610370 363636165783131558 53556968723514161) (.w4 205692694700163922 156152446046769602 85790951874962886 183034685041477290)) (.seq (.w4 163196213926106198 160937752784211274 204985382449251558 360223281901539834) (.w4 142356392792074667 137999362989042090 161924431184597470 149396496910847038))) (.seq (.seq (.w4 186137184758730786 110981449233049598 288729140155190182 80435342515972498) (.w4 226242910738256322 211447719077582 36099589064294574 39479865710415822)) (.seq (.w4 119702213963491422 179937090216862542 162767348576489346 166005242942002266) (.seq (.w4 388510778146361378 104190631642862762 190630888816577398 85791235509788162) (.w4 186129672809416362 384682477289803650 113895019889101738 230038931795019322)))))) (.seq (.seq (.seq (.seq (.w4 384746806238844222 155024012057060597 138417933432459798 96204370515264138) (.w4 236091902087735714 323770060226627558 55522659350808566 131945413398169138)) (.seq (.w4 186549639009865358 186129771623683258 58619468252778246 131698104886693786) (.w4 132092030829538013 55522650767297694 131666919197318558 384712115803330178))) (.seq (.seq (.w4 140395323466779562 134198789477306242 161924431184597902 75509032030508202) (.w4 84375226604553858 71714281318484822 102537639107299234 162908146131078814)) (.seq (.w4 358959693622083982 145597194587150018 161924431184596710 58619468252778250) (.seq (.w4 160936270848265970 348089948798129322 348153650447191566 55526567777470437) (.w4 202602238302694118 98308342168496822 163189178729703386 75507451714675510))))) (.seq (.seq (.seq (.w4 139691661797297218 186130295615197662 145317051283613694 156148941459727183) (.w4 159075013512201218 282110659935150090 283385831361415850 211882893671337222)) (.seq (.w4 84937434656739278 375841182864443162 186553358423370186 166004035910964410) (.w4 60731222034814374 54399980650303674 375880327270831810 84798019882526077))) (.seq (.seq (.w4 205832921131325318 139693414368618930 194996856157442090 60731222034813434) (.w4 186131584100536506 162907712495593903 190640398038014374 183315021900229038)) (.seq (.w4 159950008885643346 186129591245285830 376408230490188207 140397101583245530) (.seq (.w4 60731222034812970 139687637427235270 183322065687980463 344034072659667403) (.w4 39162390 0 0 0))))))))
def a6 : List (Nat × Nat) := [(1032,4868335440160216123109258134356032),(1624,42539961376461432739284972069868101728),(1465,42539859917371390313898129662239924320),(2733,348489357620566847973891427512068730830944),(935,1109271653573446052925444194368),(2259,4868335440160216123086166779494431),(2667,21925033674225114193342359107260481991393906589726),(2674,181106910467009978676058530141910052489039761177141278),(298,1240279328791434866678280020617126326032304003529107254086177053089798)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 15130699499898025 70392366697482 19492758483308642 149403897254969746) (.w4 187677600542039818 208647499127263574 375006486063418514 82544725312080238)) (.seq (.w4 74240728113677890 111114482655889458 182049484016781226 166005251383824258) (.w4 150661334654191698 142360949609925694 202597805860394154 159105373604058759))) (.seq (.seq (.w4 73262355987238762 136309899049114254 362188839157301650 149397609234368570) (.w4 205840368894805562 137999362993362566 136591318224147502 376266556529906286)) (.seq (.w4 206255133577776190 260727684245819898 98166251558211270 139686400476645458) (.w4 109399696666334390 69035764671776306 111543489812434446 202744122684149658)))) (.seq (.seq (.seq (.w4 260727684245821054 375422230305115846 150661768445888190 179938571976778574) (.w4 162767348576489346 145358497691669674 135184278401915549 43277716140916826)) (.seq (.w4 221595068948748566 186554419374002002 272682987703572642 109568397657051086) (.w4 145598959742289466 249428777423803562 29343768470299394 30188464316819778))) (.seq (.seq (.w4 13869405177971594 134478885804379986 197532188242550342 186129591240562230) (.w4 193839028460916630 52003539182355390 30058081841119234 387525439601575118)) (.seq (.w4 54403360887614082 179938365850193746 109990562829243426 344883470911605654) (.seq (.w4 225392803492989950 115195341520572074 200064367736325706 186551984132528290) (.w4 232121828734472066 264946505998084734 130403807930552006 104358555082360378)))))) (.seq (.seq (.seq (.seq (.w4 225397858800962614 139686168581969078 107177702851940394 775651946961387) (.w4 358814991855453390 139686838775513946 344918079820203530 33988118501594501)) (.seq (.w4 347416410617611718 156152587729961834 344880185535441394 179514877786001558) (.w4 138139387644941302 181377098234398966 31877902253490989 159952280859911850))) (.seq (.seq (.w4 385139984910455126 181344383459722882 179937090251461802 107175860308218962) (.w4 131208058875743134 107034740449939122 111255984856703214 119843505552166586)) (.seq (.w4 107177277612429186 181382561377880990 70757488330209 43277716443178974) (.w4 54399323649676366 371618967990206827 135179330403505546 218778184586432374)))) (.seq (.seq (.seq (.w4 156150036553341226 13868898273526122 264520453853089106 63826222742579722) (.w4 149396226282948154 181352067253081406 139687542926152890 107177698512277546)) (.seq (.w4 233414982108122854 163436943665074706 22873873019381238 107876197637490234) (.w4 188944843508352634 159959706969516582 119849029089568834 186129771623683254))) (.seq (.seq (.w4 362367041637125974 264527080969540133 29906813011690122 75932640286150606) (.w4 379220544809143490 362475240526909590 133078352993785806 104640180334432798)) (.seq (.w4 139687654592944618 138139525066592298 361596916333745714 278874689958776518) (.seq (.w4 226524621923882958 217515816337217582 74945708392646342 200061610532081850) (.w4 186551975497373230 160937580859823290 360223281901539370 231865031424249891))))))) (.seq (.seq (.seq (.seq (.seq (.w4 287598674672813566 204985141820720650 183034685044626602 297599398794403823) (.w4 106752861793357498 200064367735801402 273534989127426315 133075479409142122)) (.seq (.w4 113936078799835678 110832479381556858 225397858800962614 145597194632500406) (.w4 200062555380846974 379754010863012838 53410891766663090 31596071010376338))) (.seq (.seq (.w4 22033601136764026 127165393956704598 139687444141902902 119559891702845482) (.w4 165968332920135662 8947797933757846 379780797387051458 134476506393808846)) (.seq (.w4 388088183358955758 107177277612429186 287600452723216138 194433905364537174) (.w4 22447756318418918 159952500014383358 363740176926050402 287601105822228214)))) (.seq (.seq (.seq (.w4 138139525050601346 231838605658885094 70383807568526 16537516245582650) (.w4 8941595797291858 388369980486003226 181767953160153654 138138107746391122)) (.seq (.w4 239224226078199562 4161452019225197 142360528587522686 135602887235539394) (.w4 44269239644399678 179938357221589914 135463103295197058 287602037592624190))) (.seq (.seq (.w4 212307566361810090 156157939234308186 379217847424581886 75930179350237334) (.w4 31602865692413710 362474390202552770 287602037571391174 157558888957550858)) (.seq (.w4 162767340143190690 139687448475537234 186137184742740446 326726422654199806) (.seq (.w4 162910920737751682 19916006209956510 29063186846515222 159108495879897894) (.w4 97747067020052702 83676999184748362 103232908440570066 197671847745753706)))))) (.seq (.seq (.seq (.seq (.w4 389779279589871018 183175426876968246 133492782747553666 186131584049811242) (.w4 359095951507102087 162911612133643538 204988436147934390 19603728711226538)) (.seq (.w4 234545340099265982 184971402871772042 238485706370255434 13869800187040054) (.w4 107316894163469162 165864505484709838 114632378725501126 114913870885357214))) (.seq (.seq (.w4 139404642078364990 136591777799539018 97326460819935574 186694564039952742) (.w4 139686400530524982 161924736010230150 162767816702364042 388516829747029130)) (.seq (.w4 212586280726730651 55805543096585938 139686400530519774 204985382511776954) (.seq (.w4 160938285370511866 212630153863435434 349381706085892425 54259272446093270) (.w4 347272688422557358 24560265860159214 139406759360528390 156156637871802706))))) (.seq (.seq (.seq (.w4 75509113685876330 159949128660095126 56086081765971866 176276287683366082) (.w4 165860833159484302 142362014822110782 328977235910006494 186695294326612962)) (.seq (.w4 182893943300362066 145597194629223506 136589806325272446 162767816884554122) (.w4 388510778155664506 159074124637869226 22588579626294882 38210479569052338))) (.seq (.seq (.w4 492604831760566 223843325279928638 366555291840086890 13868258343325542) (.w4 149403536514948498 85219343181613774 390347340344265002 142357672522090050)) (.seq (.w4 188383298072548986 228631784421920158 179797959114828618 107316593466609538) (.seq (.w4 183314862892715730 194996856194408658 85187183607353850 388939952686435190) (.w4 374718292942096778 241618455637721730 0 0))))))))
def a7 : List (Nat × Nat) := [(1156,8855450554363628027968),(1666,2920862595587706015467427107840005),(2549,2576175539432377658258844903677964),(1298,42207552918412163363676695114103128095),(1354,180359078347947332090020482586124631004932579770564639),(2771,633898146418065588248974319755),(1716,2570136469576734099810367265449928173344632746216029816903271645037221160951485641042216678899717)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 352039164910289 223843325279535118 183174400215155562 80436540658880386) (.w4 138706825815722082 390060969459129746 97326267604861050 194995065164469434)) (.seq (.w4 190638791540412922 329117238726430418 162773898425078238 122905307416432514) (.w4 228630006553052746 75929655287551958 58373495497231338 71710721991186997))) (.seq (.seq (.w4 359656354497103662 388932814465863062 385702827431502786 75507451720173474) (.w4 142366919629671490 323209936431548026 166005242830853418 204985382467867738)) (.seq (.w4 139545662978069686 161924431154318314 388510748206500234 182787780466644138) (.w4 366411753994523965 197812653847284070 98309304222946814 273670233185495207)))) (.seq (.seq (.seq (.w4 155026460256438818 22595567445673538 195841070823975302 233977030147905342) (.w4 28640274597348122 70383788556806 13862979768621754 181762738969454282)) (.seq (.w4 136589995374482514 176135966837508490 142356100616885138 110974959671284218) (.w4 149396213361355610 206252569749689430 366134170305893674 186693971452693822))) (.seq (.seq (.w4 107316593466609538 85925178182405842 186137184757032074 237746380444608510) (.w4 389352815077821190 85226223864847994 105908518488966946 123076636617410202)) (.seq (.w4 223001748020333974 107316593441844038 110270444331142866 165864505362552318) (.seq (.w4 382741395745969655 33145329033381986 31887574568731010 204984424532870266) (.w4 159954200925769878 130401557473202042 55802545181625750 191338901236288706)))))) (.seq (.seq (.seq (.seq (.w4 197812903178478726 181768163757856318 145597194629092430 161922554229231486) (.w4 117448799265556874 114178230035223070 389916963390424650 183067563020720322)) (.seq (.w4 292394039906995137 388793060493040010 117450375563121746 186693855470357566) (.w4 133492782753189762 388510748206500234 182787780466644138 291541450306423977))) (.seq (.seq (.w4 139550121387038914 291716251190365162 60737132082834249 74945708560553050) (.w4 329117238766670010 133492782753189762 186137184757027346 85932165145405438)) (.seq (.w4 107318028060008502 238345479048629970 119417616496793794 133492782747552138) (.w4 326301445183407727 328552630801078718 182049483971432898 195529583545880618)))) (.seq (.seq (.seq (.w4 293085821679117258 328563514371932554 139687500015406930 21884806327111510) (.w4 165974710991261646 134334355985212122 380213910605337026 163188483124439838)) (.seq (.w4 330667494177449082 139546710987181906 157555745012780010 310260137579054702) (.w4 145597194733295878 9788712744883370 38069870738743986 12877671344832754))) (.seq (.seq (.w4 194428842310696974 166000883306136510 179836347492276670 175579639647247589) (.w4 159918515041932278 32440955438310322 147564968187073578 75507975449546902)) (.seq (.w4 191335972039233294 4157234336964342 310260137492681086 294920004820994974) (.seq (.w4 133499551614703154 145597898963225578 186137184737235422 388552014074287290) (.w4 84798019780544853 190775337142916406 261568547526905642 56087061129663722))))))) (.seq (.seq (.seq (.seq (.seq (.w4 70019801826529154 152210563954181698 153757052678116446 148239743023255798) (.w4 140390324127737890 386685506321223954 160969647096537650 114498195357894433)) (.seq (.w4 208371461758848750 110413471038898450 51439962499911430 70375187218842) (.w4 345590272177538558 44122433351123850 137997400275751186 152775223103001706))) (.seq (.seq (.w4 134619691967910142 388510494576805998 83916689493660842 134477249363512666) (.w4 9649655788537386 51439962313133922 70375187218842 53552261565187722)) (.seq (.w4 31887587741344278 261561968618178058 191055351831531794 190775337141212318) (.w4 152775223103001914 140389813026361598 152632423974637298 64257656576355106)))) (.seq (.seq (.seq (.w4 775652080387583 330955119545749770 355999632196835146 140391466587719398) (.w4 153056633569086694 328130676054329063 38491971783950414 176279087928869959)) (.seq (.w4 352597523505578 337289251444031490 357689010367825198 105634602662700938) (.w4 151230306100643558 244963956058558582 137293700081455318 131382549349075438))) (.seq (.seq (.w4 251996806083054414 116181938523541170 123498896290548078 56648533526252842) (.w4 114211940038411842 202035590274813098 259596656218676638 53977115400676114)) (.seq (.w4 186549858029733666 191056747650684090 191197699929740394 194996448151146258) (.seq (.w4 186137184749687030 64286132163389438 361351483628523721 153337636197181474) (.w4 140389778683007222 34703431365005586 79806935276366 307028157418771486)))))) (.seq (.seq (.seq (.seq (.w4 194992763248257618 306291593063498982 327576174553924794 110420192777277230) (.w4 44122433157795590 132649152399610122 153337636187606942 36103450119181734)) (.seq (.w4 152774857908359422 43286124886987946 85367283364733526 110420192777277230) (.w4 44122433158188806 135745518877345278 140389778722066694 152770674748752898))) (.seq (.seq (.w4 61156770596230314 183456923229947610 53411050785705770 372606698892108022) (.w4 224832370465905666 188385256519835266 103942896706719382 128145518624310842)) (.seq (.w4 56367500921081002 183879359125464842 191197699932099678 140526513250045706) (.seq (.w4 148278096152955626 152776494429704114 11200051959664402 6122082891138086) (.w4 85357452184584362 309270701771394862 135745832279681170 36105116621672710))))) (.seq (.seq (.seq (.w4 261600468799127674 75933172704365 14013892029389966 318563430273853330) (.w4 274799384491789242 151230306270383994 319267001923085406 251994645540440450)) (.seq (.w4 57361257603860370 55523831915285802 55804134320049014 114493415151310458) (.w4 266771381764820142 315888743813815702 259598279570950242 316872102282857194))) (.seq (.seq (.w4 64250977762476154 191056747650682774 185990262536737898 153337636237153582) (.w4 152776494468370674 360223281901539582 2755643560791818 362051816909383931)) (.seq (.w4 367540565910424242 152213389856156010 327006996738149082 113931259679811842) (.seq (.w4 123501116824684310 55804125729065606 200483719797345154 183455527462047586) (.w4 153337636237153582 44125263593674150 75932545886916882 11273577238770))))))))
def a8 : List (Nat × Nat) := [(1407,46408029512595000352134452540576933128230512066656),(1300,42540184507731616644471295977392038022),(2072,329433378736893707305598755924235546411146),(1601,40214035490343772361532869645482213514),(2760,1013398983043252288),(992,11115389408884222456719559246504046),(2568,345760118797987142246191697020330902511647),(1143,10507229047509429140868989153042466),(273,46953171068338035664932054104611112833416165441547),(383,23204014888340269509368426206603533866900350296081),(2708,11115270551527771442824739296509966),(456,39881403930753620292311376233637609503),(2622,253182710115625187379020171654007382695940),(2624,12756621791402967595850047566466221291860644079401444196220957)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 369411715702794497 16968709314128745 29912667240726606 45107737277410155) (.w4 180636577324925490 308285784191599766 375991249293746618 176279088072430538)) (.seq (.w4 183744724778161038 194856994841630006 365288254895359206 8939422635855194) (.w4 152209313931527050 55813613366356194 208373093903702322 183737002401409282))) (.seq (.seq (.w4 185849464920937782 135464512086938926 64251351514942526 153756936678868198) (.w4 388510494567633142 381585788854277290 55804125744139430 188383246441188234)) (.seq (.w4 259179193020945578 55813613326895038 96768669391201730 183456927516666114) (.w4 110271956210488622 152631766916992710 388510498935080058 79000188890322090)))) (.seq (.seq (.seq (.w4 81981985783090806 153477823881611854 134053155641430218 265079224892330178) (.w4 5982737221360798 2322437277286402 148267367376953942 185849516460543826)) (.seq (.w4 44127153419390738 141370938083050618 83925880561537270 61717071635221850) (.w4 185708946474076522 136591554450101342 120826804037126483 114071202550580778))) (.seq (.seq (.w4 56087061129664818 4303645347744082 183457146833276850 133071463631885614) (.w4 44125860551266574 388510507524100370 248307387381781674 183456923208451786)) (.seq (.w4 54546274768490282 103942102216151306 146861435314309006 382458262819639010) (.seq (.w4 70551322827934 327575921150861786 141375422028906618 85359900253690946) (.w4 40332562682808710 135747129490080998 152776494429049094 360223281901539582)))))) (.seq (.seq (.seq (.seq (.w4 53410750126984970 391045401401164470 148271571817923234 96339000650433402) (.w4 134479315258772158 366981309727316758 102953512384009994 56648550748326254)) (.seq (.w4 113933355866064450 273532948778912942 183737002334030214 190775264126768438) (.w4 136590394778652434 152632806279941182 360229457944450218 103942763562707183))) (.seq (.seq (.w4 381189207397043370 266386703083579146 56091600730007105 94931664328270590) (.w4 78196334077038 257772643494990054 183737002276225274 4296627474206982)) (.seq (.w4 195001206958531158 353186467550503679 102112957302376422 123501116824951690) (.w4 64671064250059398 113789744753215050 75508615586843790 327571119382925430)))) (.seq (.seq (.seq (.w4 136729074914630722 141371908716043666 369368538464987374 64251351493709510) (.w4 191197699929740470 152775201644547858 360223281901539582 130123487134191370)) (.seq (.w4 113796620995862274 188384908813606302 75507374143903298 183879359294671186) (.w4 135465667432748126 44121333770556622 133071966159180050 107457386704212238))) (.seq (.seq (.w4 186137184749291298 130121606219016190 113788306216126002 254950485040506770) (.w4 257764848136683918 200488018968385134 103938408279251210 304909514486384526)) (.seq (.w4 61159877168399930 84379892022448330 365429061154834818 44122433250594502) (.seq (.w4 183457009193518590 153337636237153582 135464503500542194 141370938224086874) (.w4 388510498851720174 328095918257542314 75769698523758 137572215893338298))))))) (.seq (.seq (.seq (.seq (.seq (.w4 137441528392782026 191056747665235586 153339328449418402 309270701535985786) (.w4 35434805331695014 308005086367128173 13018623547473934 152208549628412258)) (.seq (.w4 6966576573517330 224832619734040826 139408194156433526 188381266434918506) (.w4 200488749457149582 128145518366105102 56086025944370346 138003838663198274))) (.seq (.seq (.w4 190775264126768230 135465783361998610 186129990668583034 259593297429598106) (.w4 235806261105829643 43277716119820847 315189471547424942 4298439919862154)) (.seq (.w4 151231848080024150 327822414586254506 347949889583120654 328102467811348006) (.w4 306316537159548930 357689010367830142 131101096048004986 211319505771892382)))) (.seq (.seq (.seq (.w4 116181938523541170 56648812667276726 114071219729925698 266492599863807138) (.w4 152210516631688994 186693971322808914 185849452034331750 187679159648851246)) (.seq (.w4 132649371303744702 151231848241634514 315186129990129062 135751304134856898) (.w4 351636787296014598 107457386704210666 152775214446481242 360223281901539570))) (.seq (.seq (.w4 130537767905432767 186131077397812802 211324908886724003 55804602483673734) (.w4 122799817526545570 75511364214786750 327571110792990838 351636787296012674)) (.seq (.w4 141372454296423146 138277861691299030 190775264126764834 152775201644547858) (.seq (.w4 360223281901539582 82549139418746634 103798512656386718 188381356745631534) (.w4 190775337142785118 32444653395709714 54013691391709458 216394718229104933)))))) (.seq (.seq (.seq (.seq (.w4 185849516428429982 131841522452862266 22034915453773461 71762511335074) (.w4 361485899181396198 153337636187606934 153053373830075806 153756936677426074)) (.seq (.w4 361525103445086454 151225358587465957 300691439940610254 61716702515629190) (.w4 130114941222587558 103654863180465706 188383246441188234 183457146660392786))) (.seq (.seq (.w4 152775223103001902 110270139361333458 186137184749293254 92402073851111422) (.w4 318991298395343442 347555709304635590 134055423600431326 229055908157920482)) (.seq (.w4 152209515958438566 61854798624006498 56372225437402906 69738318261725410) (.seq (.w4 56085592170368442 368110143187001070 110271883360278306 186693971619156238) (.w4 183879359125458770 191197553903080542 153057960816480018 151504896209129226))))) (.seq (.seq (.seq (.w4 152775235899033378 75931154300604534 360223281901539570 311247683852085283) (.w4 194856994765873642 326975099002885542 94790175270704410 103797069547374138)) (.seq (.w4 186131077281945154 367574062356171838 2752097212506461 309271886978286042) (.w4 211177243580497926 140247872962494890 94788392986811294 278591561259747262))) (.seq (.seq (.w4 95923814815312102 152214321865624638 86347055599265606 75938906718538142) (.w4 183879359125458770 190775341438014558 194855710662790930 5000314885182886)) (.seq (.w4 40323251207472026 388510361495212306 141346655713563818 137997632417113906) (.seq (.w4 152775223103001702 388507797398556926 345556751317144746 160937962941646322) (.w4 71938683766270 11007108917258 0 0))))))))
def a9 : List (Nat × Nat) := [(2778,1538906600585597044492424604805220873237807108),(2711,42041500878046018332807333206438322310),(1675,705093644974555992681977914579197127393291),(2708,187856638040266664285927685430067719184395),(1908,42373645605336017547174581313654309021),(872,348491518001440637723674953208282173456508),(456,594279228535182595927172448287),(936,345768759895613611078121013898594197389356),(2469,1238014094921082739887724503193),(1566,1416267480233946123696119583455387859003129885),(2568,5152326318556059384710136079056927),(2562,3855389365085002191213448791725201134066589534199938377793109114665935009645355876383)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 40325432939980809 152776485838062830 186130007859987978 61863302581495819) (.w4 278593339322861338 183879135951918882 75509032030639198 308261290897772274)) (.seq (.w4 16677905901101830 136729105181118666 153337636109756426 32440143578600870) (.w4 152775235899035858 125472153792779434 352292560116642 150947358034691934))) (.seq (.seq (.w4 225252281042669782 262406999227041574 56371946462708338 125891871760523618) (.w4 61434037634665698 278591569795816430 368391605013780078 299425365423237342)) (.seq (.w4 153619029521541726 134618686874265610 183879135789913270 153057853477164126) (.w4 151504896209129226 152775235899033378 361486543193444102 360223281901539570)))) (.seq (.seq (.seq (.w4 326446078422067235 22457067849851970 361488553437234178 135745518877344666) (.w4 44408628434768134 64251286971158782 360223281901539574 148269897111349283)) (.seq (.w4 97606093422929734 151226432297176906 120833044513365210 56367092877428670) (.w4 113789740512642610 208369984279091506 137996386610651922 183456927623877734))) (.seq (.seq (.w4 153337636237153582 186129952024760566 226982306535772058 336015368745717989) (.w4 55804933197997990 200486275380874118 183456923326423826 135747129519969434)) (.seq (.w4 132650763011428614 259881514610165858 56367092923174578 266775689617018030) (.seq (.w4 153624879370935702 191197476591834422 309278552851550106 148269248413901822) (.w4 226943823636932402 153056229944135434 186130007887908626 315891015771792399)))))) (.seq (.seq (.seq (.seq (.w4 34843516272218006 308571145986318406 259876387312575518 82546224273103854) (.w4 114210174807377482 266494214640045226 324754707474093858 353049427868059746)) (.seq (.w4 226943514569540222 361488527489047762 64251287007854734 183879135744560906) (.w4 135747142409458782 152776494429049094 360223281901539582 74247179289528099))) (.seq (.seq (.w4 352197276206173066 183453933909905282 228735444508153134 188385930821832514) (.w4 103936771965785666 139692705400555074 148277971451709818 183456927617060690)) (.seq (.w4 98169077621134638 153757052556611506 153619557854941430 352486476971480234) (.w4 150950003897074518 85642865646309606 248339658620866350 56086077483716482)))) (.seq (.seq (.seq (.w4 200488203743200818 188381356662392730 153337636236760158 98168566575207838) (.w4 44123043124544514 153619630869385490 150380293646388998 374577430769931434)) (.seq (.w4 53832104371234354 31459512499119634 254950605286999418 252697061698641786) (.w4 56367110064245986 185707378967905850 36102161675654238 74944059077627826))) (.seq (.seq (.w4 153056710888853750 57250584957359274 32722383368432265 39900690758435542) (.w4 53270713732764126 212109142197390 255369566380294146 85643376747152590)) (.seq (.w4 250725581536561530 137997795339870214 194714994632889654 36102161630041506) (.seq (.w4 153757052556611506 152631766913976402 186137184749424894 9227742872840190) (.w4 152212208874761066 277893362807672558 94789831716051858 103797069547374138))))))) (.seq (.seq (.seq (.seq (.seq (.w4 183738539990652482 153337636236760158 98168566575207838 44123043124544514) (.w4 152775214456443154 39899080401784707 54542943175902482 139263664218378506)) (.seq (.w4 44125882092688486 328101437097578742 922965088993282 286763239082492306) (.w4 183742229505055250 194855732121244986 148271614792893670 141375469421535810))) (.seq (.seq (.w4 178108731373821895 308570961427501962 150947357999176558 85642887193366730) (.w4 126320724231522682 130115353808014190 55523067400752566 113647224853956170)) (.seq (.w4 134478142710811822 266492599869185102 186552065693128482 183879135744562362) (.w4 135747142409458782 36102161684435206 153757052556611506 153053979379042386)))) (.seq (.seq (.seq (.w4 288445543378522358 360223281901539570 258751599877719731 104077084235730086) (.w4 188380519227001738 190775264129258666 353182892861918982 279305226004927714)) (.seq (.w4 130114950017126046 64671064273391030 113789744753215050 104081731586301006) (.w4 133069135759477438 186556343481207870 74948547433534774 388510494556754098))) (.seq (.seq (.w4 153447850624095402 22026737645724022 151233574654640134 95635403576911674) (.w4 93664902592008006 97471497560857710 185708723093180226 153337636232303778)) (.seq (.w4 151506193426879902 109990575688058378 103795600704867414 56086150467357862) (.seq (.w4 190775414466087818 318392581948904618 11897001553110546 133349236240221682) (.w4 327004088917233866 365154196382747630 49329410968588210 113936194637866826)))))) (.seq (.seq (.seq (.seq (.w4 200483724047746838 188381356661345366 190775264133451602 194856994858012434) (.w4 151508568442607014 186129999269922314 151225066322962571 9370206988768426)) (.seq (.w4 16677476463608350 30760639813845130 194714479130903758 311277800056362402) (.w4 75052448554985 289856637937454798 4434925535825054 354874183274013214))) (.seq (.seq (.w4 82263692738498482 191196072089036306 183879887276414374 153619493577756874) (.w4 153338155892674834 186129539736473362 774951712751743 309278243506553094)) (.seq (.w4 53559798265381722 17521824022856114 351078879842477882 30189159999673286) (.seq (.w4 365143548971124090 135746974856581238 74948663407743238 151508568442605746) (.w4 153056710981256714 301256094251324586 108582251707311182 141372995444869178))))) (.seq (.seq (.seq (.w4 353886117476238890 152210761291467650 188380519320983106 153339315562157238) (.w4 150380293520298230 110414239852073170 68330973555106167 82087226491603666)) (.seq (.w4 364866102621833622 105908578732018618 113647224853170474 107454870062566562) (.w4 68332695933226930 301395690200307322 186692966600215618 185567989949206354))) (.seq (.seq (.w4 74947374879020194 186129952025415858 2473701708310667 307311204591407306) (.w4 138280305527817094 273526759766560690 82545429686984410 103797069547374138)) (.seq (.w4 137998856249611842 185849516458448182 194996469609600302 150380293520298230) (.seq (.w4 133070660487942418 152631767042566282 111158424570768162 153483669292917117) (.w4 205756550 0 0 0))))))))
def a10 : List (Nat × Nat) := [(456,72543851139505224409415711),(2049,628946083808112728305484496960),(2436,345768759895613611077641367021433043501100),(2211,23020189712264633470450173974008783902438597083165),(1772,188585778638934244026425277114534456832954133041430532),(485,4503172833389131417117706169794590),(2594,2832537684720649370747765870249084480899317790),(789,628946083808171292143070543936),(1569,15217251807640736404497026937176327044665589370315238157860870)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 128423579080136837 150947358008213930 86625829130797970 97469856908254222) (.w4 135747129475404986 194997736640680198 22029520912057574 62457940693029118)) (.seq (.w4 62421721122285381 268741513564983498 137998800449640598 153337636237022310) (.w4 150380293520298230 133070660487942418 183459448765092082 183879887423477050))) (.seq (.seq (.w4 107737779387172798 259313098051463395 86631932244599562 281089854635445478) (.w4 62421390413865538 353183830236661782 187538443523393510 152216117375342558)) (.seq (.w4 96764700762378442 74387453077688070 61857671723552262 71708643092532850) (.w4 55522650777519918 55804134320049014 114211965862087846 202036444973305002)))) (.seq (.seq (.seq (.w4 111118606003805598 365147697870474950 186552233335394514 183456927623877818) (.w4 152776494464963886 64251252676563198 360223281901539570 256392713685606407)) (.seq (.w4 71290742721021989 327852104448413814 152219072244416626 254387625165921398) (.w4 71709227162085286 55804125754230574 187676608357011378 315891410894525650))) (.seq (.seq (.w4 183738484202474550 185567977057621302 153337636236760226 132647369987265958) (.w4 186129917626354414 259874308645358575 131382446397655646 120826275644907550)) (.seq (.w4 113647242034087466 254953916688829614 107459431306567070 183879359128080654) (.seq (.w4 74947383504213086 152632810574516122 64251252875398242 107500113324086442) (.w4 113931027993661077 55804125792374386 126599489053199242 132649371473089770)))))) (.seq (.seq (.seq (.seq (.w4 96764167191891006 261709290331248998 102953512418086542 56648533492567402) (.w4 114211940038411842 254953916688567466 107464318925217174 140530430221159522)) (.seq (.w4 64251252676567046 183456927617062070 388510494674982190 152174371345994922) (.w4 148274892147067598 75930179349326438 153337636230205198 288480835162149110))) (.seq (.seq (.w4 111573838019889765 327435204853705577 8942781369226654 141371230434921455) (.w4 148270223330711730 185849516458708818 186129917665283858 2192175221090539)) (.seq (.w4 29063173961613322 309271148213240606 308567860499513466 135327987924281118) (.w4 152209099072022762 113088368128887906 185849460581539846 194714994632889510)))) (.seq (.seq (.seq (.w4 107316997239543202 150381362953653970 82547194872275050 84797504324438662) (.w4 103936346752355494 186131150353536578 288488523184416766 86907321232465353)) (.seq (.w4 191056820668270702 122513931505306602 322223003501301094 308571622712349798) (.w4 95774722647889318 9509694565093186 327426409044312070 152216129919189846))) (.seq (.seq (.w4 113088368128892146 151230211871148130 151513082684179354 191056747650686982) (.w4 153337636232303778 152776494468371870 138560749661916138 64255573483916342)) (.seq (.w4 103795600704868594 120686135091203238 188383246441317946 183462309213312302) (.seq (.w4 222440214328355618 4725441494847410 148278834607628886 117453871680262374) (.w4 130115284874629390 103936338157177130 291966037914094470 137998856275168310))))))) (.seq (.seq (.seq (.seq (.seq (.w4 185849516458447974 194996469609600302 133492782747554038 388510528998803234) (.w4 250275349986743466 70019801826531574 128180861726430310 55804542377467093)) (.seq (.w4 273109237370003086 61856696991418478 97323883817929070 185708946474078018) (.w4 133495342591186014 183879887423608430 213678603416964906 179371112184350190))) (.seq (.seq (.w4 141370938377184850 135746914724808814 8938336022761734 351953798895698778) (.w4 176977934920263405 38782105330459222 82553783459325690 351924073389950514)) (.seq (.w4 49329462486958938 137997795408548070 153337636237153374 202173475928872358) (.w4 40325424491075362 186129853240250642 67206263305702971 243267293702721278)))) (.seq (.seq (.seq (.w4 129833273161227290 366981524611734950 121811519803557998 68195003484806682) (.w4 116182539797204486 105908728940269170 55523458214725274 55804134320049014)) (.seq (.w4 114071219784584350 110271406576307362 137998800430894998 107316593508947046) (.w4 191197476668772050 291966278480762478 388510494576940138 128178628507669674))) (.seq (.seq (.w4 151926842405880497 354826589373118 151655855809827010 134756439367294066) (.w4 364306193504997102 364025762397103902 183879221640758922 40324565469171474)) (.seq (.w4 31880410640355574 85930594096317270 152631766898247778 364063691145292578) (.seq (.w4 351910620766893 28078015864569870 327435204858151394 30053404622525854) (.w4 70963614745399 320398734328534082 194997736786559458 125612891243643154)))))) (.seq (.seq (.seq (.seq (.w4 244954322206917934 191194813633204438 204286525642871054 121812451660078554) (.w4 131666459619305414 176425164061738982 179370223412515730 260437705197814582)) (.seq (.w4 141382461450691138 153616473953871978 183737002437186742 194855732121244974) (.w4 266490692803171750 64673005637538910 63966938771687414 116181216909003118))) (.seq (.seq (.w4 126315376922398110 152208566572746314 339390581566542098 75508284758238658) (.w4 291401584708226770 204424674369145130 208368017038445546 128147154823094378)) (.seq (.w4 186137184666980594 117457113461401598 279297516677435286 340095613407790642) (.seq (.w4 110410864055098782 191197708428840506 152631766898248682 291966278480368810) (.w4 135471688970479614 305753252497493563 37507719653564978 324057668349657094))))) (.seq (.seq (.seq (.w4 360367777132642370 5002131695277470 99861435571340534 55524626499839886) (.w4 95916079490991682 324052755004335034 75930187939254350 191056747650682638)) (.seq (.w4 135747142402643050 107316593473294598 151508040263732946 324087445519143030) (.w4 271133994770439905 94516053293337866 224835059259481034 105908647331044346))) (.seq (.seq (.w4 55522753844808326 114071202550056514 324058050838072482 191056747650682690) (.w4 139547054595052638 208368021354908650 151197137227813994 120826877077561426)) (.seq (.w4 114067749396873822 314622969812681082 137997245604112146 191197476591834422) (.seq (.w4 133492782747554038 152207866527813906 351954954236929018 141378995583256317) (.w4 176424150702034734 164342634 0 0))))))))
def a11 : List (Nat × Nat) := [(1821,163818857361146726084534431),(456,8855450578552883839040),(792,1094414559713287560784730472602),(763,1538921578825398018414574541593503811493945373),(2289,272252979721443639687431222372665590538257),(1852,1094414559713287560784394821786),(2074,76775091566763696426909760),(910,628941549635173243624347926559),(2302,190087381309152154722187673222499517618640626383388703),(2500,190087381309152154722187673218570102867516260700717087),(1253,152701338726545105144284805470591154216938129658534432801101184793629908871150519196083031949705311533429738399023118)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 300694558240084169 63967076208151966 351924073390212674 148276833286291710) (.w4 183457146660392786 139545899197601082 208368021354908650 32440143663404138)) (.seq (.w4 153760368356295926 86913646772196522 92261155883552498 215684313520740014) (.w4 268321667459128794 183738484200382166 135324917053068598 14007861074692770))) (.seq (.seq (.w4 13445114092789658 21471789201294854 97183872140509762 275219857540583170) (.w4 185990262543814926 194714994632889658 32440143574799778 75510354895504630)) (.seq (.w4 198625103830912834 284644424403980022 253119901217787310 117455233211902782) (.w4 150947839230676886 186550463798905250 202455135601497274 133495342488427934)))) (.seq (.seq (.seq (.w4 71707723960878666 130115576906581950 68191056280356446 120830055199476598) (.w4 141371475098015030 183734678966050306 56367316275106910 291401584723168426)) (.seq (.w4 204424674369145130 208368017038445546 186129986415039594 386544520744181463) (.w4 54115250093762326 2041293008995654 21040913786798102 277750078291779342))) (.seq (.seq (.w4 270290660701446722 61863019141992650 55804134344165146 204431580730559658) (.w4 5006070101641314 183736925073248466 135747142404871262 152776494468370694)) (.seq (.w4 64250737310633854 202034344771522802 183884521776944930 134762202197240610) (.seq (.w4 225535946173224459 358398929883040342 178360498979279966 54259805954055142) (.w4 182185990996301690 52285143015298998 774062913160126 11189770676273166)))))) (.seq (.seq (.seq (.seq (.w4 10484945040638286 356421921963317478 357688022806105018 244962087772689930) (.w4 299709370010243342 186552065627721538 135746914727040186 194997736679870726)) (.seq (.w4 266491126552531190 69737240163980910 113787962404834242 56368909655672414) (.w4 68190158641630378 55525107656498170 137578997454802078 103233217938525954))) (.seq (.seq (.w4 252698345976171702 89442863696512570 279155430321752910 327147777100680046) (.w4 139545130412083282 208368021354910814 64252498419192938 360223281901539570)) (.seq (.w4 244957294634895287 96759177235997634 137151411918670914 364728887152151374) (.w4 85923232627891966 266492131648671530 113928708556658286 57353999037828534)))) (.seq (.seq (.seq (.w4 102952953855412430 114210200611524102 114493097204844434 327147759919766522) (.w4 139545130412083282 152631766898250846 183879887423607978 388516829751746666)) (.seq (.w4 194721029240425051 9230238307161506 185004073777177174 188100341202233226) (.w4 86913944146746906 221454542018645746 183737002437054582 135747142402643050))) (.seq (.seq (.w4 152776494429049094 186129917665677182 221491444305303854 256216125996994033) (.w4 96196296164579894 62850157060098894 58907183965871642 186553221034609062)) (.seq (.w4 191197699930133690 52813966350684030 49900560180119062 42441524692190754) (.seq (.w4 195836221489615070 21040913877767610 308575479715405622 72835964768813678) (.w4 283520315314340742 151229189494869058 151510827826349302 102953327534344794))))))) (.seq (.seq (.seq (.seq (.seq (.w4 61857671740198302 94789986319795806 103232921312888766 114491649784088138) (.w4 327147764269255854 128146072389886566 208369984218797682 191056747665367146)) (.seq (.w4 191197699929740394 194997736641335058 133492782747554038 186137184749291298) (.w4 270712558811719678 56085609340800686 119277587703073134 140530550468578026))) (.seq (.seq (.w4 95641884519730495 82550325919944974 151224134272879886 138562175766825862) (.w4 183456923279496426 135747129519969434 150382531197997318 55523452972537002)) (.seq (.w4 136447913722583046 137435829056115882 32025352917133199 322645380310047866) (.w4 308567220542970554 135746914898608750 141375331982577926 97605642352263310)))) (.seq (.seq (.seq (.w4 151225070826988487 150382217614009286 183879127274296490 352769274829575482) (.w4 278170285229385515 59464821027703738 113647224853170474 110271406576307362)) (.seq (.w4 322223124925190414 75932464271922754 183737002389604434 153337636237153386) (.w4 151507181257036022 185847927391456574 186129853270922334 13722118012573251))) (.seq (.seq (.w4 21748548514943054 137711905450304338 323347487046963422 121812550668326026) (.w4 151228171586444794 86912187313890374 135746970561613554 148271202623754502)) (.seq (.w4 82548895808036246 63966938762642994 91412140569595110 183741967351875146) (.seq (.w4 299141012622739166 200486374090285842 150378158957073514 291967841771393234) (.w4 185848511325081298 388510498964837470 255194174167389354 117455263324244378)))))) (.seq (.seq (.seq (.seq (.w4 152218359134882878 62984340346577862 135746914727039154 151508164816867590) (.w4 148272611364769086 113787962345195818 299140999737056250 133495329633149714)) (.seq (.w4 152635924473126098 183882438505731242 63027067003802938 228776988648611533) (.w4 98448113130479294 132365877747060490 103233075922537326 114491649784088138))) (.seq (.seq (.w4 202454349586435246 315891651560808758 190775277011539522 119279310005933370) (.w4 64250737482603730 185708714547810546 200526729676401442 70796094282185)) (.seq (.w4 20338712422983570 121390273461035970 150947838976003962 252698161198992214) (.w4 97604371188491046 140530640756084562 191200010521611330 183879887423870574)))) (.seq (.seq (.seq (.w4 259593937397285006 183456987717635794 186129642786854046 300546218757363311) (.w4 216806742909190702 153624711701139322 153337636237153590 151222935916842906)) (.seq (.w4 121816020764893535 284647631760101246 130959958906441134 353183374970132746) (.w4 341792877081726710 140389228874769318 202033309782581598 270290660701446722))) (.seq (.seq (.w4 186552130267578510 194856874627241146 107316593473295782 185851775551475922) (.w4 75513803715974302 183459448733896402 183879887423870266 245628281109680330)) (.seq (.w4 276909209835080970 202453881577611130 68189583233065050 116182539797204658) (.seq (.w4 130113558243247838 69738318239174070 56086408168146934 56367092906788394) (.w4 113933355770906162 114071219784584350 194088098 0))))))))
def a12 : List (Nat × Nat) := [(1920,990424876883704880027269210254),(1410,14905924073644836954258),(2074,9371959412616751284288),(847,348491517758017052904498964947352933417094),(1424,8301962660460886556736),(2203,205712980196603322175179879588044317192782463710126881758961205312),(1480,62918690063771037827180970809080828377441888000175472373931826257313777954901941977415744)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 113092212196054817 119281139664881762 133498417745566930 191056747582000106) (.w4 185849452034331806 388510494674982190 94754790357013674 216250965629800054)) (.seq (.w4 137434325724236446 95923732215073486 118579823180716242 186690093015305154) (.w4 104362678204698450 40884593870081858 6835867810988602 270571946820436830))) (.seq (.seq (.w4 364866222909364502 109854098872405878 59324079119994478 94648866516043338) (.w4 100704353880448110 113792858658244994 259592000304778258 291964534556786778)) (.seq (.w4 186693971410488014 199782695309610834 135605094920948710 146861886365304954) (.w4 104360204305762410 347808654001769550 70705930110390 31878701163292994)))) (.seq (.seq (.seq (.w4 53410750129078526 29635804994797882 140248667531448534 373033463972698190) (.w4 113790243118845082 55804134346001426 82404318507501098 96624036225945322)) (.seq (.w4 186551704865279250 199782536397524818 146861899244833766 136589114838026346) (.w4 148269231192473854 53410749810578602 151655207398867258 286756581861166994))) (.seq (.seq (.w4 223536932108832886 56367187398827746 183737002587262590 141370903786884150) (.w4 186129853238805330 185707271338895007 219147558294682 7962923061551530)) (.seq (.w4 78606493599728370 99716734741577926 320817704028932826 57071463231065250) (.seq (.w4 135605094907057246 141373094263064698 136588045425510510 330955489176486115) (.w4 92545835869087986 102249249309134314 56930721474747646 216245730037533534)))))) (.seq (.seq (.seq (.seq (.w4 107175813035791542 74947301792878350 109990575615578190 3170761853701198) (.w4 152632123387875530 263577987910145194 151615578929834697 200489990696536546)) (.seq (.w4 263533929893007582 225958287544487490 109431886544836818 59463717069982658) (.w4 183737002270721586 135746983490819178 75791619377533190 110833956900507490))) (.seq (.seq (.w4 221732825727437802 150382651323125518 141375331941810266 388510494566713454) (.w4 151894863464305834 113511465504152526 108723182351226850 183879221576403486)) (.seq (.w4 153758976831853662 8940212899745870 347873567074619570 55804229015642257) (.seq (.w4 183879135744566942 28474773202474298 26529744578617790 16970122308682494) (.w4 139265863196551454 84375197458704030 29913483116349826 29629856262455386))))) (.seq (.seq (.seq (.w4 31877314189005070 135745519073956070 153055293627633926 76354225771843858) (.w4 75932189332148402 388510494567501902 29664654401672362 309270899098460865)) (.seq (.w4 179240992053338790 44263600298595278 71938597258162 4152745917360510) (.w4 6834549274618607 267753391581107230 134345479942766842 137997271393180778))) (.seq (.seq (.w4 5982694164468838 373728402503958842 135745832296972926 153619648047808630) (.w4 8805680491893930 31037231447876182 5982539763623630 372180973351010306)) (.seq (.w4 29629864861302902 135745518863191094 107315605617185030 135605094921605374) (.seq (.w4 75932189332148402 388510494567501902 216208871985714346 183735396152314630) (.w4 188943370261694826 183879363435369654 111539103491526442 191055828655483202))))))) (.seq (.seq (.seq (.seq (.seq (.w4 153761540914484386 97326962212180086 255971982918619366 330944553950446133) (.w4 134762211020220014 201753342348662291 191056837889818850 190775337141212318)) (.seq (.w4 151609703169987898 129412370765253094 85641834807496898 29915239844610274) (.w4 255935316639416574 3167540659031102 137994303621628554 138139520792859958))) (.seq (.seq (.w4 76354225771843858 146861886365307058 55806380618618026 224832044008803318) (.w4 188943370261694402 64534205122024762 199782471994770986 186553152260346974)) (.seq (.w4 370637649685683307 372181638773549806 71762495210418 4152745917360510) (.w4 137433204871562259 284785256442173606 107876996488039050 284823588938913018)))) (.seq (.seq (.seq (.w4 346997715738895073 153618333911945418 373728402480628754 32440118114058878) (.w4 69883024417034450 55524231369655866 141371711338124538 74945042639687858)) (.seq (.w4 183737002437054222 185849452034331958 153337636237153446 107177694217310450) (.w4 148271636376652778 76396264947002146 216390487656172685 56367883163864234))) (.seq (.seq (.w4 64107878060459594 13866957244794642 85366196738926914 185849516416110374) (.w4 186129853197782870 85114378472066858 150942229740070133 335733502714908886)) (.seq (.w4 113372222429400810 113653336740929394 55523831875832846 354731422901143090) (.seq (.w4 110834128696575674 152210563767010510 55528808940410026 41738825130643670) (.w4 138420003599883374 267896422666275634 216251794584964246 55804997656972450)))))) (.seq (.seq (.seq (.seq (.w4 141378729141403738 186552185912764258 109990515553536998 153619583522507854) (.w4 225921888823873790 109427299519768086 77701354719166 22733741111050998)) (.seq (.w4 267898415527825674 84657071936313346 60590106547127858 13863061493977166) (.w4 99435229904700794 85080426681795790 183737002406381066 138139679705077046))) (.seq (.seq (.w4 153760376904947246 109990515588796534 216351301481860174 225008223558372026) (.w4 224971845447654609 367013848346069290 11612056443093289 17111147842149483)) (.seq (.w4 29907689212019170 241013032848370175 29203048171904106 135752378149176094) (.seq (.w4 378268097015907210 29069886995497425 323914667415113994 96338734324191446) (.w4 128603486358278034 128567713878187989 209772209389901846 335735611576094434))))) (.seq (.seq (.seq (.w4 60590106720543814 13863061493977166 29913611976124926 366977646239351038) (.w4 124486163392958666 63967780578462574 69738764932157042 55804134320048426)) (.seq (.w4 258467869951855790 135462428980481734 183737002437186742 190775337142785130) (.w4 138138502855595322 153055293598799406 186137184745230610 109990575672199290))) (.seq (.seq (.w4 288593847502088190 153478867594580182 267902293860485802 113647787643707250) (.w4 55522659367455758 84656178452694578 85366196798558438 185849516416110374)) (.seq (.w4 283801399536062738 98167668848658118 278066261057147058 108582440521375357) (.seq (.w4 84936768639534862 74278378076047714 40467459114996793 53276619310573246) (.w4 33989243789444238 40638046723833858 0 0))))))))
def a13 : List (Nat × Nat) := [(762,1013423172299063360),(2074,66196326445245007234703523),(1844,49511044360298682073122438893198878592448221905040),(2592,21925033691920129823663594078673215633692371451976),(2640,212357300988679685222823113786122597294109),(558,15643667733605501919368),(1424,28580714371492759051375648538315923461),(278,539804426603625218083686473889),(220,208178523890072949857972733335576947636031422512743604059252195359),(2688,15712882206444478400695546547703981806441948454924),(1412,14905924060450428985490),(260,808883974990181884474064167557695318822204539130532303906994835922961),(2023,1712061938412355977048420754365305065902192951071965176119244637749386),(542,628946083807910055876892360768),(2520,11300125744704341066411197847066529650699327205847539510739002),(706,12656108462643774905784150061060036038106660060373531685879866),(210,405595754514590838727542784730869413499413177560088714),(1598,1059753145750410501776827826340),(1818,5909996952015966732663216618572837602426306572),(604,42207857201615168189705686277734006815),(1975,1557183854514975667266651306903436438672578382991354036254),(527,20554808995159072524279359432877955480885089910856),(288,31583850552725473680740044171227235868304572758927172029944293580074745754006280837767185)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 43278283076600961 278031523280913258 135745518877214218 148271636376654086) (.w4 110839433011203938 74243339529292518 138137115578402502 303192220244448438)) (.seq (.w4 385410129420556134 633930748205582 3167506294971498 71152826485515) (.w4 330948887547544890 151654528592184038 151225371263175458 31490973074394926))) (.seq (.seq (.w4 31458846913007201 146861555662657558 150947358002446738 135184166511513462) (.w4 151229494438857090 278170216340459750 126314165928139002 84938619813826002)) (.seq (.w4 59464820908035698 56649989473241386 113649638625052226 113789740512644278) (.w4 140389705766737718 98166663854759646 110833368527603398 186551769312725910)))) (.seq (.seq (.seq (.w4 185708723093181626 191197699931968666 199781080372941062 148271636334054374) (.w4 76361080574913314 53417209493032746 151930802665882358 97743506614715014)) (.seq (.w4 216247765975371970 85790874574464326 146860490415212218 13863061504069554) (.w4 275213105569795170 185849683919835406 153758976774444198 63547144431538294))) (.seq (.seq (.w4 183457692001832094 224832044008802666 107876996433907466 191197974810531066) (.w4 268985472904270954 261809531740556998 774410552280526 330944815919202322)) (.seq (.w4 105626399275159766 247065599298437210 151234206149710018 85359900301007206) (.seq (.w4 73258177171099438 98175236818012506 31037205458650822 128003363584810638) (.w4 84797233754605626 105767690795419194 188941772582094486 186551709159986994)))))) (.seq (.seq (.seq (.seq (.w4 191056747650684090 185849452034331806 199781080372942138 153760376905075686) (.w4 360223281901539446 53410513639016570 14995945082651922 134479306683646586)) (.seq (.w4 11900888622764226 63686842470442022 216388138293331506 59042011564022826) (.w4 185566589785280242 109987698016720034 280879760942500942 249424632606950417))) (.seq (.seq (.w4 22318456407403178 325596542375366382 30189696690226962 86351019854988106) (.w4 191056747650680462 153337636237153386 44266464935612246 135463214931185506)) (.seq (.w4 153760394035659674 211151354559008690 227931408555123270 20900554304984930) (.w4 151223103679954946 153616628624598054 138138524314046290 153053369491721190)))) (.seq (.seq (.seq (.w4 186129952025412506 92256256389325863 185001346469666086 13726386051583730) (.w4 153480199173642934 36386110648429086 34270710181734230 21321748813905934)) (.seq (.w4 14994987128259174 227927006002090178 135181323381710258 247068614454875362) (.w4 127018510526257430 183456927619814582 199781080373597498 32444125100967146))) (.seq (.seq (.w4 109426289980673942 63966938777849270 56649980937832002 103232955669351598) (.w4 22029525189070006 137996292248768714 258467869897591746 107315605630684214)) (.seq (.w4 360223281901539582 28077135396112115 225960654082212438 371195398283002706) (.seq (.w4 151223103458447590 276764374960510878 109425284946925530 55804134332238786) (.w4 133075183053376682 137997241268642854 183456927623877734 148270214742086958))))))) (.seq (.seq (.seq (.seq (.seq (.w4 85080435284314234 186137184750342398 110841765145807926 46232914841799658) (.w4 14990159583970810 151930725075846034 267902740549144842 73958235379539826)) (.seq (.w4 141373321857404062 60451031235233330 347976328412335854 69175394044813930) (.w4 191056833549503186 107177273354949786 153760376946230506 150381388691606582))) (.seq (.seq (.w4 222831561023886506 55524630779729882 282250989313394250 241683409406725974) (.w4 493837507036446 52989298650972166 301815647760745786 214840459851537758)) (.seq (.w4 120545449348767166 91130777249057954 191197699931837750 107177694231465746) (.w4 104360204274959594 151508598495841358 17530520062629034 249605282406670246)))) (.seq (.seq (.seq (.w4 249634625384416134 221170434026447021 41729492314948938 297033162030941418) (.w4 70375206100278 285099935598839226 180223667491905489 294352459316011250)) (.seq (.w4 249598049680300762 249634625384416134 11056648131510581 178253342638676842) (.w4 240033161705755590 135185974870745682 109427299293010198 141371492185081394))) (.seq (.seq (.w4 31737224940554014 191055351930360038 153337636237153582 44266464935612246) (.w4 54399628550934738 186129999270056206 246504625130871735 150943612737234166)) (.seq (.w4 66221212514458470 113372222530324310 113789796309213042 79026769129180178) (.seq (.w4 259590393960138806 69181935248412594 185568045783780050 104360204270504934) (.w4 153757366173109326 151223752081343090 76352684043738038 153056706685373418)))))) (.seq (.seq (.seq (.seq (.w4 310020495616846626 127864133605857557 247488576253529126 31736808328727070) (.w4 30752462196773094 54402656514671218 191197708477337870 153760376905076978)) (.seq (.w4 85080435314200694 360223281842950322 46521115666524962 70392385963150) (.w4 54085757586178238 47077349181685782 284642027755602498 102108035019509982))) (.seq (.seq (.w4 153760364098299542 5807649534185682 72976869523783706 44266619581045462) (.w4 22451733377123206 20308760516431794 260862430258471470 915616165993758)) (.seq (.w4 141375430728028238 347554536828081151 113787962404835070 73011066136364946) (.w4 72976869523788797 153481174007354890 150947839171298830 216388168406337938)))) (.seq (.seq (.seq (.w4 96627669774966742 186693971409571090 185567977057619794 148271159670805666) (.w4 104360204261459178 105906933601734342 56367114406661558 114210200620567722)) (.seq (.w4 31739797676165010 55805307052167398 134479362517437602 186129952013877886) (.w4 19069936132856535 231443424647774806 278168150420815962 141371492325331146))) (.seq (.seq (.w4 276767071961026286 120831614366060774 59464481589234654 113789740458247746) (.w4 150385623556103346 109989531971167270 190775496054869842 107315605617185010)) (.seq (.w4 151505257052835958 388510528999197042 240706227275764906 151649327385478446) (.seq (.w4 96061511401672898 245805679244673414 371618843595053066 342909525528086266) (.w4 85783813647042190 185849516416107418 138138524314047802 85819307195042790))))))))
def a14 : List (Nat × Nat) := [(706,90511388943958061422499751423174570937508576321758178961084596241),(604,628946083807973106271675547712),(1995,92570630100617962016174338595489662321131956707224339862920749087),(1619,13805002615164630303319576643583048893143260066830559128302117390826651712),(2079,12756542090409961798005522692074752570790700181608836553572382),(455,190087290065669510647811669722415662743721839718293649),(647,1833380874959048144444406287159226201961753894369056966810107914969136),(2025,34804840107828014799284864149650554050732412387342),(2313,628946083808171264655279849536),(609,18038972338076563984339343355573807642232490956923165520905567588004657190325685098378495124209194726078791647263)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 108580911520614789 186553916745649310 183457412948497510 153056710981256714) (.w4 230706546769859754 183879135757798046 286587176598312098 178113971234079218)) (.seq (.w4 70705930119302 31745003305640110 81811047127515994 73259577317198618) (.w4 241861477837642022 22458094208489830 150381406037151666 185566589739010438))) (.seq (.seq (.w4 138138524314047650 82406423005565046 183739166978541326 106751517457192030) (.w4 190773348600186938 107876996488044174 183879625416054010 153616628722767158)) (.seq (.w4 85820363761455378 276767183694536365 138139525046666934 250446996134661214) (.w4 334998050710949330 250443342134444510 138703647667847170 134480818436770746)))) (.seq (.seq (.seq (.w4 138138524314046290 30755764881135150 72589485108695242 246787792222364917) (.w4 153480452440524630 133351839076391754 72558621500840894 282253141035785954)) (.seq (.w4 250306250993372254 230741996318039254 185849516460544230 63547500840293542) (.w4 108582200007526038 108158488633216158 74101545416854154 275217980419413978))) (.seq (.seq (.w4 188943370261696054 385836516628567354 208926495938385206 199782476266280118) (.w4 151504578550764638 153617586463245518 240000241864347902 241868006111117314)) (.seq (.w4 43284416298157434 85784114115445610 135745518877214218 44266464964448518) (.seq (.w4 186130020744237266 323485385702541703 4163114295034198 222017702302515594) (.w4 135747142360309338 105765573394895110 183738484221609514 110273420802331754)))))) (.seq (.seq (.seq (.seq (.w4 186129952022266778 46092638033059419 211121303258138 373342985044690426) (.w4 14707073998455465 86632331621761258 185000354014888682 139826455041478870)) (.seq (.w4 146868320107430086 153481199848461538 137997421974717966 44266155740958482) (.w4 107736250411584350 32443433611105894 229053228114710706 273387186093103350))) (.seq (.seq (.w4 94929568561827730 191197644024776250 152210520849716386 218639139295532630) (.w4 208926495933927110 199782476266280118 85782864359265374 148276880531327098)) (.seq (.w4 151508577091391762 360223281901537650 323485385702542471 4163114295034198) (.w4 151223103505236362 95919640043658842 185990262494400742 148271159635545874)))) (.seq (.seq (.seq (.w4 69879060066403562 191197644024776250 32443442259496810 113649582942130354) (.w4 183738484221609514 107177196058514538 76360023919496254 151508598608432106)) (.seq (.w4 360223281901537650 303219002681368155 333346244062814790 135746914645116298) (.w4 16537327074346218 298584002758485251 311417382035456606 349521975387685161))) (.seq (.seq (.w4 39628763491149058 311381708029231930 151223103428035030 137430430369524074) (.w4 113087161195372122 140389009865250886 129972782159825286 188941772582096030)) (.seq (.w4 151505257284966194 186552065634142578 183879359125458770 152634485666288734) (.seq (.w4 107315605674594134 186137184750342398 41738824039901182 85643389634416834) (.w4 134335897832197982 214280327286953986 108582440531338574 55522659311880178))))))) (.seq (.seq (.seq (.seq (.seq (.w4 94648862209675186 291967734426969954 107177290464954278 97324141533793346) (.w4 354769704007699106 94931342424743453 354734605493667386 191056833563265742)) (.seq (.w4 191197553903080554 153760394035664430 53417209744168106 46655282723887642) (.w4 97746869465845982 71993824760505098 55804134346001570 82545064638350890))) (.seq (.seq (.w4 216391630262831398 136447599913274038 185849516416111786 135322365857304406) (.w4 49332658004626498 17104971611538255 31888773039195358 71689492563466)) (.seq (.w4 343056730299934378 73959253187169842 110841400116453170 191055351786834838) (.w4 138138524314047802 137433526906850278 54405864742129866 281023260110950670)))) (.seq (.seq (.seq (.w4 49330149998143145 151933456772409015 100841500837747874 245804622755729102) (.w4 61012697165141902 81009665707102 141371505215612590 56090479815886906)) (.seq (.w4 107877224103218334 280988771556329002 29770593769816918 186551709411116410) (.w4 183879359125458770 153337636237153374 135322365857304406 153616628615023682))) (.seq (.seq (.w4 264491751703908626 106893809692383194 141372527191197406 280142104738859006) (.w4 191056747625390206 75509032082150494 151508598609348106 187116171005208418)) (.seq (.w4 107174520162950238 52820675149631270 72020520142194 211177260574113814) (.seq (.w4 138840498078941610 264517099357677486 288307301303525006 120549434903039542) (.w4 141375413462698966 86203414638822970 55524231375948182 208930567663852870)))))) (.seq (.seq (.seq (.seq (.w4 255513160153505918 137998800438625938 183456927623877734 191197699932099746) (.w4 199781080373595922 75509032030505958 151505257124791818 186130020744243042)) (.seq (.w4 58906375459146402 109818202529801322 260723092836912306 253547133419489190) (.w4 16818753938624338 492583376595722 22026767744959978 347275256565106171))) (.seq (.seq (.w4 51581434127655342 222301290480074758 54396029243164154 219375880696825066) (.w4 71568326501804685 283517755586577962 95213191011569842 110832874703622066)) (.seq (.w4 185990262494400354 107175813035790098 75509032030507282 151223752270614738) (.seq (.w4 186129999269929086 276341110192512075 141377054270494294 75509032004293802) (.w4 177962556484525743 49189249258171146 32441311788860938 219340601864127863))))) (.seq (.seq (.seq (.w4 4153398927623542 150385932700032686 128009398070877838 118152018494819686) (.w4 105767690795419194 188941772582094606 151223752177555250 186693971424256126)) (.seq (.w4 183879359125458770 135747142409458782 107177694217310470 153616628647530246) (.w4 153062844192589034 70975811134755090 71989143102228322 55804134326602914))) (.seq (.seq (.w4 216391630101743922 185568058622413206 110412689325626530 96477354428401762) (.w4 71716872329267199 61574525960652330 72094654307306562 253681854983112266)) (.seq (.w4 185849516460939270 264488667871120450 55524188411074522 288308486668754082) (.seq (.w4 153484532671776466 113086031613857630 183457146660394166 49330794021328174) (.w4 59187911540805494 199781028790995638 113407930824724210 0))))))))
def a15 : List (Nat × Nat) := [(2212,10668951053221222648367494979641373),(542,76775644996080017686986816),(2520,2832537682227981792798675358324881208189386824),(1801,188590712232922475417962837069739451294610719620825196),(2079,2832537684720649373223645948770302136261607482),(511,306291020504694050241567115032722378653712),(805,147767068869593392428770424076150741123108343618356778677328084193654989958665402998737898649327052685099862237257742)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 71987910344903829 44266628095221886 153760377135501522 135746987755769686) (.w4 288307301409787031 56367251823988074 183736925059484842 354734661398631734)) (.seq (.w4 255514620441465086 136448265667937938 113401428243453486 294777450472867829) (.w4 71987910446616754 151505566289693774 292665112563492706 113404911479623954))) (.seq (.seq (.w4 364444410072338645 134482171408097190 259174997659948942 120550018995263450) (.w4 108582440504462294 107879457437059058 188946853673502250 139265454992201522)) (.seq (.w4 136446801084095582 183879359125460150 135747142409458782 107177694217310470) (.w4 54397343602118406 153062844192589034 153764637458632514 240000400778137870)))) (.seq (.seq (.seq (.w4 387802151330060370 255513525071970774 151512837628560762 137997795339872098) (.w4 186130020744236886 136452654291324678 353182892998758226 186559221099205858)) (.seq (.w4 96761307600196922 188106431674359935 292669416238556658 130114949947657886) (.w4 55522912760434102 114211940038411850 183738484277578914 199782699604317290))) (.seq (.seq (.w4 96761084206189634 134617007780437471 150386804674079498 382744702975938422) (.w4 183737002393929098 138138524314047582 104360908637802246 72256503483430)) (.seq (.w4 633763239232082 250024252093694562 114069454558926810 110836465236645174) (.seq (.w4 22030109220602758 358111184142668030 258467869897591430 185987861549485122) (.w4 269024332613620898 152640631820193994 186137184707086458 175857952451045374)))))) (.seq (.seq (.seq (.seq (.w4 139271321994076766 137997215659262986 211710615005499222 252840865975702406) (.w4 288304878839601930 49900835029849786 34270710176351746 633342352622738)) (.seq (.w4 21040909511753734 31736808408028814 358113095529470914 94789930427813226) (.w4 113789740458247746 138559242107296946 191056747650684086 190775341438014558))) (.seq (.seq (.w4 107175813035790098 44264892948089922 269024332544020754 354736499614617854) (.w4 388509111588557042 198619469080106154 133071579682381322 315611730373873398)) (.seq (.w4 188097820331415630 186553221265690210 140387949010425018 110414802439835334) (.w4 63263530453870531 186129436541000994 259452215208546054 123221732422683474)))) (.seq (.seq (.seq (.w4 259280603411323222 286759597017335590 186135758874809570 75509792287560886) (.w4 110414802439835334 211320193031378807 201758118163581778 129972790821063822)) (.seq (.w4 87330925197594034 102388492080187378 188948219279248382 151504578489423666) (.w4 96764683459304926 110410864195079878 191056747695900794 152635641005282410))) (.seq (.seq (.w4 153055293598799406 76396264947002146 28218113425605421 23715222424592022) (.w4 151649280126419690 131099901848784318 261142444966615854 55804108549982506)) (.seq (.w4 84515453798252798 364872824297556326 186551704822286714 140529652913476762) (.seq (.w4 135605094882021050 75791619347517618 244851706917360810 179375428813915557) (.w4 19075373558993926 499897704580030 195555090278585370 303219187299723662))))))) (.seq (.seq (.seq (.seq (.seq (.w4 12878517453915538 3167291420255510 30752462231644706 153619493430694090) (.w4 113611869841199282 138417899031037482 50175519724349338 98308797340126958)) (.seq (.w4 107175813021503274 111257032682443006 75789424675721486 244853725531148210) (.w4 6974470740187593 14988570451837838 86205489181954270 261142436376678038))) (.seq (.seq (.w4 94788392823884070 137998800541649538 132649371472827546 151504032936955982) (.w4 95634102024344746 69883024266533743 188943370261695114 97604366834798118)) (.seq (.w4 183879135789781222 150383841193956514 195285008837481642 346143923764925838) (.w4 221989949178577090 150952224188074902 5847351013736658 303218989820084718)))) (.seq (.seq (.seq (.w4 137994621354453566 8942665394885734 373728402485346474 148271258280854402) (.w4 138137987456766162 28747147219636486 17381477122506758 380493349910812714)) (.seq (.w4 38782994358408218 96054850054984706 70706257531094 30189155480709502) (.w4 334041959997312834 244817484547293302 75791726783565902 137997245603186798))) (.seq (.seq (.w4 199781080373595922 111257273212275686 244853725603500150 85365776049709201) (.w4 137998804939515802 191197489483420774 113787962400245402 251993954023704942)) (.seq (.w4 254208603497367082 101827573673560626 51721904304131994 23714646918758770) (.seq (.w4 92819365156552902 183455798114058630 150382651323126002 493708672008995) (.w4 27099712530356322 54677787998225710 150947358218981642 151645504969573966)))))) (.seq (.seq (.seq (.seq (.w4 225956969111818130 134480831282217858 371205976901750962 282537055609491686) (.w4 324612818710763722 185566589785804530 153056234274493602 153619493391503034)) (.seq (.w4 123500485433821482 63966938762642994 102952953855413478 56650878597402066) (.w4 113647216406105262 199782476266280118 258606648969991262 107314664990513966))) (.seq (.seq (.w4 360223281901539570 95638937259052838 11014511418084054 334051834255441922) (.w4 86378065126163330 131248499184699421 98450161815457430 201898718273116363)) (.seq (.w4 223285834460235814 152634395385596750 153445595561661998 101828054674377298) (.seq (.w4 130960513207966434 225954374740411830 371206483578265274 4152720474710018) (.w4 151651191506665866 135745518823606562 111257032680214790 56367251826345918))))) (.seq (.seq (.seq (.w4 132367406792641706 65797045802698314 141371492206840694 153053532703499274) (.w4 208926603230383938 183738484132873770 94792297083245674 244820753102472754)) (.seq (.w4 152632136241056742 186137184745230606 353606939257710590 190355357956249194) (.w4 150381010732390602 353642412575756530 2329940644663373 54685767860949258))) (.seq (.seq (.w4 140252296861387606 33285985936412298 372180290360908054 8948236064729398) (.w4 135460255600149378 216386519154370370 59043570428741922 136454901434221182)) (.seq (.w4 135746979195850578 132649753680482566 82547225015290970 55805753558239166) (.seq (.w4 114069454504004770 56650878595697518 103232955675118766 113647216406105270) (.w4 199782476266280118 258606648969991262 302357294 0))))))))
def a16 : List (Nat × Nat) := [(1783,76472860057816299017101469),(2079,380176406383888565871980012898061441998359188733165725),(1911,42041399421427926940062401973757673536),(2544,25513206802914963685192776967954022167507218605026262415286418),(472,50243713281249030366802378223630772822763094786182),(724,40926863154717188806191808639520128677000264548400),(1501,25513206802914963685192776967791720797391902160318824721891474),(542,9372026977056522305600),(356,12655863223692812130789813455742553999219849684671392393601038),(1755,57676100514307609536763803027694147018586390529929764740435696158704727752721),(1739,23295492565564741361512118149884230367045074288712),(352,654745648210012747245774711628872438538396),(659,3126666585288147296820933244199029357531211991014276595776),(613,586443022321983985883985822580943309664321439238787176492274578300945),(1586,3126666582184128874746608984853891241189405820752237944862),(1524,209827042645564921183899616096287710474755331046337274536035614750),(2512,209827042645564921183899616096287710474755331489059132305064853534),(2306,12806832475303897589555673213882585070972932724784390432424000)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 107314664990516233 360223281901539570 178390128971785227 182190178428453342) (.w4 296331945398180946 33848497716659210 633342358126922 19492754188861442)) (.seq (.w4 151647287395820734 135182611819341726 249186544541699622 191055351799548630) (.w4 107175813035790098 76353482746564282 124485780983319174 138559542704541362))) (.seq (.seq (.w4 186551009052792626 107318431748265062 22026737658696798 186137184749686986) (.w4 28049549993519102 31595839076634514 183879135756101942 127477174286749814)) (.seq (.w4 180221391306560461 300271216203990422 379359151873401062 222834206636966514) (.w4 259031472987377530 46514850269169334 28640433246635038 20195831727063062)))) (.seq (.seq (.seq (.w4 16543078023496250 134342421763398570 30752461928601810 151513812697426646) (.w4 251996848908207490 109427015805765698 55522753844808642 113647224853957494)) (.seq (.w4 258608607440211126 137998804780260142 183456927623877734 138138502855593746) (.w4 153055293598799406 186130016444811386 303191206820653054 22871373231358062))) (.seq (.seq (.w4 75791726783572514 153337631833917550 151223752078328682 54684121733107982) (.w4 108442862747985086 137433037201279642 274790369285836994 85638858426224530)) (.seq (.w4 131242297273290542 255660533323734914 136596643904818514 94933111868036406) (.seq (.w4 107876996488038338 148267882610758906 112946522502792398 137997322973676930) (.w4 208926495933928618 199782476266280118 107174992677770334 71346197276595)))))) (.seq (.seq (.seq (.seq (.w4 233839114602615006 245235492343718902 135746906145365282 43281302445953286) (.w4 151227054790611214 47639650590826743 337278814650435010 108442918490539170)) (.seq (.w4 100280088508571894 259733914665945754 183879135756097782 132650917661185186) (.w4 151223752078328682 152210572345020686 63235378031562946 60448982728509270))) (.seq (.seq (.w4 86630326007959306 138139666780596130 102389918073688318 115759897798706770) (.w4 208926495945199026 108017742617973862 56087795447433866 191197974812756986)) (.seq (.w4 152634451219387498 314484560095127459 12878117995348442 233835339332259706) (.w4 347422071388314554 137997696773456266 138138524358480998 43281302445951974)))) (.seq (.seq (.seq (.w4 186129943433380466 16686645126991602 33988711475905054 228487662384775182) (.w4 14144326103400738 233870618036601706 386964439430012917 46100364579242526)) (.seq (.w4 70383795110938 46656025773409734 146862878514021906 101967224589982198) (.w4 97612342484336730 153337636232958182 124203090560224094 153616289380369258))) (.seq (.seq (.w4 138138133391805578 107174992677768350 131952306838635122 186978706191354214) (.w4 76354320251557178 82412698052399358 186550897526507050 107318431748265062)) (.seq (.w4 152635542223000670 388511508337202394 324437761467552938 245241234838982102) (.seq (.w4 107177277721220626 56368759381495706 107876996488039422 357021920465196282) (.w4 356980963489681621 324470281667019066 13726009143929214 191055622485121850))))))) (.seq (.seq (.seq (.seq (.seq (.w4 153337636232303770 132649371399556950 89581380718759002 208926495933926414) (.w4 108017742617973862 188943370261696054 183879363435369654 254207508348211410)) (.seq (.w4 191061042611685914 55524407465807770 128006344320161586 186553306909050426) (.w4 236202593124422970 239331501506108774 492583497303402 201897429940640002))) (.seq (.seq (.w4 153475899948470138 31595838878977034 138138524314046290 43281302445950734) (.w4 208926495933926538 199782476266280118 107174992677770334 151504411015709298)) (.seq (.w4 258992582952292274 141371225952290486 183736985296508074 188943370261694402) (.w4 183879363435369654 259033508570759559 274790365096643310 357546254321916262)))) (.seq (.seq (.seq (.w4 69880069382014338 84657389677258662 113647233448740918 55524231300581670) (.w4 187820554265108626 138702530877131830 137998800454621998 183456927623877734)) (.seq (.w4 138139679706911898 132649371442288174 360223281901539570 244851320349854810) (.w4 152215133811180633 111257655421638190 141373119962615566 225926394244565102))) (.seq (.seq (.w4 55523080299161910 251431510944975734 346112657319464462 373733028154900794) (.w4 261138536374278466 55525562815811182 130681133853382822 134341472578240766)) (.seq (.w4 136448587790621746 183879135744562358 153337636237153374 132648353578553174) (.seq (.w4 135603935275322458 75932189332148402 117767773546156110 113508737992035989) (.w4 113649488492433062 94648853631141426 97604375312669818 140389692771995878)))))) (.seq (.seq (.seq (.seq (.w4 303219037004533267 34973324121150422 42865176117182466 138559242096677954) (.w4 153337636230205266 8937528445701974 186129943430366034 139271291888370883)) (.seq (.w4 124627652506623414 270851909921609310 98308797408026498 185990253904465706) (.w4 146863707403389926 141375421998237802 74947301730093166 240845293859704950))) (.seq (.seq (.w4 31596071142491630 132090398627135606 198800191410473322 105767690928326202) (.w4 107877254122113522 42860941259114026 3167291538211666 150382320711962826)) (.seq (.w4 135602857171159146 183879135744562358 153337636237153374 153055289390075734) (.seq (.w4 186129853201583802 152176003200782230 123786769874132090 186133336377332962) (.w4 28608763325648790 26116749293585902 217092212234322346 150941405203205886))))) (.seq (.seq (.seq (.w4 183879208762149278 136730664150832222 135462836939719126 151927070318299167) (.w4 146859571448447790 99439623323320874 3175082699067254 201892554941075186)) (.seq (.w4 131241880541790678 214565092244131478 371199259681426158 151230258943689554) (.w4 126600971067657986 65802466139639650 102953271753771074 105908728942365038))) (.seq (.seq (.w4 55522753844808326 55804134320049014 114071219784584350 110271415107390626) (.w4 186552065791037334 183456927617060690 140529652926451974 186137184749293242)) (.seq (.w4 107314664994318334 97604371138124591 91698231557853414 140529498243926598) (.seq (.w4 232288854713601687 151926331294417650 14003408131001058 153056229938632206) (.w4 243107630 0 0 0))))))))
def a17 : List (Nat × Nat) := [(905,2905918372589912543163571101278421276487938968166225797162),(1739,8855450551065093144640),(836,8965456460430142062139663574433850),(933,3126666585288147296822927086192706731340621751397295325248),(1854,11197921707413664539681567519037750678539955383555566032797962334026744667494179045042331692903643982169393904821732284440590)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 273951330154257657 135320901153525494 86206318036847682 151504870501711990) (.w4 136447514160335226 96486339545732258 114493097204844366 56649980947533490)) (.seq (.w4 117730957119524014 186551009052792626 183457412948497510 280282180592667270) (.w4 244816136006469730 186137184749291642 253827461806401534 54677938032936098))) (.seq (.seq (.w4 151652119402582282 139408842495567990 151508512762306234 85359917484679170) (.w4 294781273080663794 136446801084090366 185849516416111802 132649753729897774)) (.seq (.w4 71708269418187866 113787962404834242 114069454554597086 251993958318935558) (.w4 280282176297441074 244817518985939042 183879135789779066 153620567129658926)))) (.seq (.seq (.seq (.w4 59227154818208938 178395364490151333 19633899716942350 5840792598021562) (.w4 14007986630492186 150380619920510866 255660533456375442 137997275689717074)) (.seq (.w4 151223348344197382 255690512195457294 4160202089502737 183456923291033602) (.w4 216846965418823602 51021117003469065 140249023933124238 283665511031707242))) (.seq (.seq (.w4 216810234809091994 20900730397730446 20195831727063062 16545242687013434) (.w4 137997589368869074 140532478999729258 30048774595350278 151226745553752334)) (.seq (.w4 41738824206881962 331933590529312274 70865953442301806 225538226860788398) (.seq (.w4 131099584127242434 183454316217575322 140532479006938414 152632110474923706) (.w4 22873941547091150 135042235161841586 5848489395916115 14288959050819210)))))) (.seq (.seq (.seq (.seq (.w4 135461922307776146 6544342614218770 20055094238708306 151504411135246890) (.w4 22877643791600978 278733819192348394 151234205930947414 137998804749584018)) (.seq (.w4 111257032694109494 109426629261987590 84936824536632618 114069454554597086) (.w4 132367462647270254 74381843613812298 251993966952253262 113647216406105362))) (.seq (.seq (.w4 199782476266280118 113787962378097758 107315605558861598 388510494568028974) (.w4 246749808901952682 201895935093318558 270574042860035566 183456927618897422)) (.seq (.w4 57354815215703194 140389190211668174 252562207217258230 228916210214052090) (.w4 493188966984394 29485227538973498 151928796885618902 205268742831147746)))) (.seq (.seq (.seq (.w4 139265484971901398 151227055042659202 126604162115112706 96767243352743390) (.w4 117731103099916182 74381770727692082 130114949869014706 94789986306690486)) (.seq (.w4 103232642133460982 113647224853956170 113789740512644278 135322464525819678) (.w4 76354135543061294 183737002437054718 135747142402643050 186137184749293830))) (.seq (.seq (.w4 107315605674594134 262264486860138494 150941632719291122 97181634577502430) (.w4 256081650546182930 94647702601796770 134334059388405298 253965421346228522)) (.seq (.w4 152210512358479878 185849516458446674 150382144608472918 146861886365304914) (.seq (.w4 110834936223959146 303218989796465715 150941633029547058 151507430365003894) (.w4 216111048621890362 108723182349520026 8937734939018802 253964991800869770))))))) (.seq (.seq (.seq (.seq (.seq (.w4 137998800440593486 191197489483420774 139544490450555142 153619493431086802) (.w4 141373094263066382 186127641326585966 150913523340741018 320813739741610614)) (.seq (.w4 96055073190252758 222015082386230054 253967173652647586 137998800438626714) (.w4 191197476591834214 199781080373595922 74947301864837238 75791619348434866))) (.seq (.seq (.w4 262264486954112170 151645333045969662 215542377680408770 122238478186908826) (.w4 55804108585766046 283799728770060014 136589376819242870 138139516498023606)) (.seq (.w4 135604643936799718 75791619348434866 283838009876614222 135745931081228465) (.w4 5809444842049798 26529705898089758 245238597621321922 113513028639330142)))) (.seq (.seq (.seq (.w4 108723182349522946 137431061521566054 183738484130258818 146863707424100222) (.w4 269164550448021594 185706386680122690 151226453554697378 150380323574193202)) (.seq (.w4 148271632009726034 186129539694006546 183879359132406970 151644916785651587) (.w4 355440693742735590 139263569512435906 216110657760069994 261140121372920986))) (.seq (.seq (.w4 64530872263445906 208930567508790266 119423973258761830 151222527997315466) (.w4 137998804780260402 183879195923518566 185990262538703966 199781080408855854)) (.seq (.w4 153759779934637030 150382144651726966 146861886365304914 151194998381283434) (.seq (.w4 122241407317380770 187820554140846374 141378557496462390 74945029754654898) (.w4 183879135744562358 138139516497892446 133493766264919598 186130016444813586)))))) (.seq (.seq (.seq (.seq (.w4 244399915208973363 28078243487089138 493455241053210 221028562627657730) (.w4 49335385244897026 343052255706547078 141374906740314342 216106611789204138)) (.seq (.w4 117592775240255766 191055351784868250 135747142404871322 139544490450555142) (.w4 153619493431086802 29592555652977834 326697777550272374 261986552055670666))) (.seq (.seq (.w4 133493766264919210 122656266656745054 356144457643166118 186133752986801770) (.w4 116180748753375102 335421044855868830 188102879713367658 141373459367534246)) (.seq (.w4 152633879997650014 114069454560629930 11508775091768174 26960800597606565) (.w4 151647291690778650 134480831343044482 286475407655901246 150386959257765806)))) (.seq (.seq (.seq (.w4 3170615745257186 152207943821492626 191197489476603730 139544490507964246) (.w4 148271602016915154 94788513130941334 122656266703144498 56649980937832002)) (.seq (.w4 103232955675118766 151226913177275574 11516282815195938 151930802524854921) (.w4 97887078771269606 282540981463486186 183455527367542454 79307526893015302))) (.seq (.seq (.w4 11611729700520894 54115159880171538 30751998078943254 153757211552321738) (.w4 54152942853624078 14144214236863165 28640081078194098 343054523562001182)) (.seq (.w4 49328994356757322 151223369698840386 107175808734791958 153619493431086802) (.seq (.w4 97041017348365362 102953215915002918 356563050386884170 55805895256377710) (.w4 76254370 0 0 0))))))))
def a18 : List (Nat × Nat) := [(1540,19988143371666780797654312482295463928079018176523827954450474),(623,2523134079770500537330414295077119880124623613234117247825832441635262748491913240761619074062299193381322800),(1087,1080987612070084672),(1804,2832537684886802872696760432883280221846634568),(2533,1826713291195983538657065409170224867521459554158100122518207092375690),(1861,6133033001014423078986081928286714904574042128),(1961,50241973606701965571655270997449357896367085813776),(581,7300656082615758601552666704645470048813988628214611602795753492481793484524618317888)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 152633081110139133 185708727432713530 186137184778261814 188104076767766526) (.w4 141373459367534706 152633879997650222 11509032845251754 136447634306963461)) (.seq (.w4 13862769652564783 353462796997427202 151650804863411390 358390833994469598) (.w4 135746953503640118 139545435356860678 151223099108167410 239995410026139858))) (.seq (.seq (.w4 32163199751095814 313638129318036010 198512213809898686 218358493211594966) (.w4 69179367040164650 250028946429905618 86768366120933642 21893632428280374)) (.seq (.w4 28644694081732698 186552185832804082 183456927617060690 138139679706911898) (.w4 152633880027794406 110833956936159506 94788513091225898 57353999037828134)))) (.seq (.seq (.seq (.w4 122656266671032030 56649980937832002 103233217662356654 135043300312288438) (.w4 20618057096267983 28077792513295162 217088080587329758 60451366320806202)) (.seq (.w4 185566692898314430 151507091061413026 60486069654721706 26389715778733389) (.w4 29348449984644398 67209488770206730 101830197879836894 268885132774675978))) (.seq (.seq (.w4 282959946710323054 136447634327410694 185849516458841270 135042278093294566) (.w4 49334169900876634 19882278838669066 139260631900422158 3167098419872542)) (.seq (.w4 134618515161554658 343054523562002102 30189696667812682 151506403811856194) (.seq (.w4 102951553712859030 84938336358305182 59464928286279450 56649989498406702) (.w4 114211965808215618 110834223192018090 191056747650681750 191197549606278302)))))) (.seq (.seq (.seq (.seq (.w4 148271636358433766 107317005884395790 360229457876029682 93804420301236119) (.w4 93842396333281510 17381614889804373 71247358666906 12033452550848518)) (.seq (.w4 137431078695403774 151504896208341610 224832451955206286 138843689285916246) (.w4 94929568552128690 56092361037908330 55524231504923806 356564802803146142))) (.seq (.seq (.w4 191056747650684086 185849452034331806 138138524314047802 153759779904493102) (.w4 153059768997974134 388511516841282538 352098529814526 26951256947884254)) (.seq (.w4 146860000942293186 14989979199897823 65091915287036818 246370398734586122) (.w4 150947838953459454 100275681667915050 355718225918495138 111397847454523542)))) (.seq (.seq (.seq (.w4 198518153774567178 230742026381889750 185990262494400742 64531263142432530) (.w4 115760052421461586 148267040684182154 122237103699985006 183456923345552938)) (.seq (.w4 141374880959368166 188943370261698678 183879363435369654 186129999226802418) (.w4 210158323948922878 224271507738665554 21884776104660754 293657881494853863))) (.seq (.seq (.w4 221309702626279978 246365657078374574 14148706889043038 31736808491647370) (.w4 21891532122686842 151508220537798746 357127971829125322 122232220242085942)) (.seq (.w4 275213861510122654 266776862088563706 109992078978127098 356562659613545666) (.seq (.w4 137998800454622258 183456927623877734 135747142404871322 107177694217310470) (.w4 153056092492860394 388510361496129778 223534067558061226 59746304386342626))))))) (.seq (.seq (.seq (.seq (.seq (.w4 284927028810025266 140389718539438998 99861521224535306 224835200934680154) (.w4 28642975900835554 59324079123531322 188941772582095142 74945029739714354)) (.seq (.w4 107177694217180342 130078448009154430 258473092631826038 201191301869309846) (.w4 28643530091732706 59324079115535930 188941772582095142 152209417135265586))) (.seq (.seq (.w4 183737002437055658 185849516458447978 107177694266725542 59781832431832786) (.w4 282961471450716985 113789993930923158 82825714904140818 86486135290923306)) (.seq (.w4 133495200857526054 127405140105038910 109289254771294678 103232642187200458) (.w4 293370539422975538 191197489434007986 117449507938962406 186129853125823382)))) (.seq (.seq (.seq (.w4 151504410991823823 122936320041490430 59885611676665386 634210002345698) (.w4 151223343921306730 137997335830923570 107177269059720294 110272106480603006)) (.seq (.w4 141373120019107082 74947301730093166 82864876501534370 267057873372780977) (.w4 224836661275465814 129972782105693750 105767690798960050 188941772582094486))) (.seq (.seq (.w4 74945029761210162 191056747650684086 185990262536737898 139544490507965754) (.w4 117448799270145746 216357395969937218 216423236769745594 232571686782568257)) (.seq (.w4 218925076791240634 186557777977089446 191197476591834298 216105778607232558) (.seq (.w4 121955195094771594 121811841726615282 107175855952038310 186127078663327442) (.w4 55241137265354047 70392416115346 216669638981124670 227225281409778282)))))) (.seq (.seq (.seq (.seq (.w4 96339438791370046 326732947858197322 121952751083918954 29907221059537318) (.w4 31742907277188834 108864546990395602 91411079667713870 102952490062384646)) (.seq (.w4 57352478675635614 59465357785112722 103232659329976110 113928699830666826) (.w4 113789740512644278 186693971379690674 185567989942390610 138139679711499426))) (.seq (.seq (.w4 153759779934637030 117448799270146166 253969488659156802 186129986341900542) (.w4 105592023636978466 267056108141223650 129972782388025430 105767690798960050)) (.seq (.w4 55524231508723350 121955409714814366 117447257374138270 186555291214220350) (.w4 183879359125458770 107177694266725470 153056092492860394 360223281901539570)))) (.seq (.seq (.seq (.w4 204283279934790707 116183055269694854 102952953855413662 20868051122980426) (.w4 26536105417441282 86769267924337066 146865631458168198 55804387812512874)) (.seq (.w4 134760768636390562 23995748229877127 153474851717710422 30470115066970854) (.w4 151652119234028534 64390048862637438 216951092578295922 4159386041389278))) (.seq (.seq (.w4 151508108930515566 150386804747736290 336021600626741170 95781870511130534) (.w4 137998804780257510 190775264128472166 133492778508686650 110835460106947650)) (.seq (.w4 84938843144521718 56369107258509022 126315694793362602 291401584688432714) (.seq (.w4 185847325906241834 28755642664947954 216806957676955070 141375430605603286) (.w4 139546900058150910 304597705297038230 314910728223790086 48727502))))))))
def a19 : List (Nat × Nat) := [(203,1059749518972951664486373474468),(666,601687352722145383565190815955396042752058),(2024,23386847562825173400699105113286242905602462580832),(588,2821372337204815353806146529434071239223935048),(1537,1059753147078630128175048638628),(1804,9371959385128960589888),(2330,43939225509945155781400683209814622348104853618746),(1535,505242120344100100530529027774311407132187853484270237882581682080434704591845117456332202010),(371,8135570792996937047323491679399783274625730078429445615667334730451685582442686709774)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 14567487575492045 29343785650159998 134475174808322878 134623630578487506) (.w4 185708946431481018 191197699931968618 153055293598798086 253963102089973510)) (.seq (.w4 30048959277895922 186137184750338954 180365748465936382 39346726035462010) (.w4 12455665004119482 97746289645519046 85923881122078178 191055351831662378))) (.seq (.seq (.w4 190775337141212318 107175813035791674 269201311085953422 216806987765187165) (.w4 151504410893550366 216846965409386306 46655914080929101 108438258543035758)) (.seq (.w4 240452049729294174 267475614702438354 138986475579838686 216251395184462554) (.w4 136588354637602274 188103876033452050 135179330576650102 343056731259736242)))) (.seq (.seq (.seq (.w4 327992910693598038 68189321276756170 61857671741901678 109427299233630574) (.w4 103233466773736386 114491649784088138 113086044480801966 191055368934853710)) (.seq (.w4 191197549605885034 139544494716687918 135323787447963346 152637556460162114) (.w4 388516829747024142 26959232697011763 146864196939087898 115619663011842538))) (.seq (.seq (.w4 134336078064062658 105630711537274254 185990253904467130 75509736409077038) (.w4 141374176645156702 77456579466410 12877937599382258 6975484314456258)) (.seq (.w4 4156237933248910 211855726648123 47925721182437794 47077495189604770) (.seq (.w4 151650289487906094 267903440610595082 188102235349785402 135181323381704654) (.w4 152210456341194670 135323310737264466 191059281809182990 105766956312365918)))))) (.seq (.seq (.seq (.seq (.w4 94931166182575118 138843770831439810 141371474924213846 82410692302674038) (.w4 201617599797724058 188943370261694826 201752856939795770 107175671229385870)) (.seq (.w4 113653993809973522 186551442987353642 183457412948497510 110411834669469950) (.w4 388516829747026994 36521401885169331 265360712846344382 267898290895781914))) (.seq (.seq (.w4 122093870835112994 135745518832524570 75509113638162302 151504033018875602) (.w4 239432876684545970 9507810179481614 51158933863204294 54255725773137582)) (.seq (.w4 96202248902349066 139265485017651766 30047958663891898 32446229633893754) (.w4 141381954781643374 150384163331053142 84796469390545098 56092782097927310)))) (.seq (.seq (.seq (.w4 105767690792930706 107877799587809266 127866384225732138 183737002437054734) (.w4 185849452034331806 138138524314047802 133492782717408814 110412689369010430)) (.seq (.w4 388510494733437026 102073766816715946 201609306286267418 113093500634604398) (.w4 115760314466242158 64530322502913182 284929421106023262 183879135789782186))) (.seq (.seq (.w4 107177694266725470 75509032028802942 90538085709712650 98624803789934394) (.w4 97885167397177153 232856335706296074 198654725272706082 185990189522687134)) (.seq (.w4 139547316588451118 54824099151056630 775682053965346 140104764529508354) (.seq (.w4 151652557207574542 353183843211478822 21887327604904130 141380271143982370) (.w4 278740334888816362 124485098100819790 116182539797203706 105908728942370962))))))) (.seq (.seq (.seq (.seq (.seq (.w4 56649989481760758 114211965808215618 110838659893234858 137998804780256150) (.w4 107175813071049834 75509032028802942 31739256523526038 284927690197897490)) (.seq (.w4 151511566429524222 107320085258509790 360223281901539570 279297512406031839) (.w4 269026085118608938 127864292490813346 186555291186301026 183456927623877734))) (.seq (.seq (.w4 133492782803653946 186137184749293822 288308816449742846 84936961960126378) (.w4 104366921584412226 330138599170184294 32020843144483037 215121874757688322)) (.seq (.w4 65799391081208054 94929568466143782 56649989448206698 108160064855148090) (.w4 208930567508790266 186552185913025702 183879195916701522 185990262538703966)))) (.seq (.seq (.seq (.w4 138138524314047802 141375396363572782 185743980494262350 113513028664495757) (.w4 113649252269231790 84515453821847106 186136231204424426 133493766264919222)) (.seq (.w4 85959056806449050 61998113031789917 123078663841973802 151225070604720714) (.w4 85924860202655922 183737002365750166 138138524314047582 150381642101099494))) (.seq (.seq (.w4 146861886365304914 236760122831210602 264520114595105558 132093035864465026) (.w4 84796220176666166 55524231362446906 137434639371932922 183738484170101918)) (.seq (.w4 191197476591834422 140530455999092270 186129853208923226 75965372250392658) (.seq (.w4 132085180216970893 56087353221912886 107878753124293886 82830387952027178) (.w4 186127641260526654 183456927617062070 139544490507965754 119137679195311826)))))) (.seq (.seq (.seq (.seq (.w4 264101733315807339 62845553004972738 310403318938672806 186553221034609062) (.w4 185990262538703966 122654673217719610 134905006580074607 190355620084259970)) (.seq (.w4 131240347242138306 135462837071456066 186553607527014402 185567977057621094) (.w4 119138572603692198 152632398466844382 148271589132534618 21322362093016234))) (.seq (.seq (.w4 29062748779642894 56791465785757890 31597483854072546 214560041362335258) (.w4 86914871816951998 138139516497891058 151507301510482918 354592747061445466)) (.seq (.w4 186129853240118586 331932070030250195 293375053448416266 190354335944744642) (.w4 86767300921854658 214565092225257102 151512704581176046 153615889983540990)))) (.seq (.seq (.seq (.w4 183456927617060690 133492778508686650 134479194975178650 59463562444478046) (.w4 109426358659778494 61856078248218038 84945977111153630 152633442141409510)) (.seq (.w4 270013359669089450 354591686262987186 132365688779114318 122655862986182150) (.w4 103233466762333122 114491649784088138 258608607440211118 185567985604824118))) (.seq (.seq (.w4 201469973140542626 119137679135022778 152634477022616626 107323328013085474) (.w4 122094012705185467 132085498103276402 122232220421917834 266769603642592414)) (.seq (.w4 75795583727113466 183879359125460150 199782699611133022 152633880027794406) (.seq (.w4 140537375264942882 153059768965860442 98031418602130410 135186550410255698) (.w4 62849096365579558 58558090 0 0))))))))
def a20 : List (Nat × Nat) := [(1411,154548383324125901987665012383070964052492790454391072294951580432967160706384872827302668787104761903219091845587006),(1804,1144038006853271616),(2345,23386869870376351576739962147240233654364402860176),(1357,1013395684508368960),(446,28133885102772054773340763233095655607374335600749430958967870876729793114669478469275695719994264417528405312684551795430685930993467039267485425074192)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 134623849451030265 183879135789782186 107177694266725470 119137679195311826) (.w4 63966938726992962 266208486524554654 188099770026755906 214564108758878626)) (.seq (.w4 288304878893598618 183879135789909754 107177694266332254 119137679188758398) (.w4 116180684345773122 152632398466846110 70446007548089514 125616371064309622))) (.seq (.seq (.w4 244957874223385314 256216126057682746 58907183971246858 186129436743764390) (.w4 183456927619814582 107177694266725678 110412689336766162 122656266656745570)) (.seq (.w4 121676510583033598 244955641048532958 96197133556062474 353606940491581858) (.seq (.w4 98447962862589906 186551284147490570 183879135744562362 133495604589171806) (.w4 75509298296065946 123500485435659870 84945977054529118 357301419756556530))))) (.seq (.seq (.seq (.w4 140389228874767337 208928123750655914 132365688779114318 130114949869014534) (.w4 56085862712019958 56367092906788394 114493415069255218 253260582882708654)) (.seq (.w4 191054509914528950 107176268283845682 183455974063150638 186559397243327594) (.w4 37904563117692074 182193936516711562 194716261687169978 160656750099632594))) (.seq (.seq (.w4 281551150211437019 138560964360998442 136447487154032498 164173559526622263) (.w4 149960572137050690 156861120000461807 186165939652858062 359234008887272757)) (.seq (.w4 31878228935508070 349769160456475574 257343082475098234 165131222319699186) (.seq (.w4 43140749766762862 257341776830862506 136447432430486731 138557374027827475) (.w4 16958959972156619 194860465218454482 165300971337094558 177682395599934054)))))) (.seq (.seq (.seq (.seq (.w4 81701391363412918 274371837447963806 100982246840143658 74811490689944350) (.w4 94929959466372978 197526772208438518 107496110265013490 127582083161721453)) (.seq (.w4 139123235784296678 164180955460307175 138561814929150230 52144487134434591) (.w4 38914837065302314 165588330345038683 8942635186983202 138561814929156066))) (.seq (.seq (.w4 34410846614881739 177545764243706938 194716261750472846 165723437130783526) (.w4 134336378667602214 326871911503568098 94930998628518894 139120714540975894)) (.seq (.w4 101546236326778350 138561814782741302 257340780523230762 116462717851962351) (.seq (.w4 236376465128623290 37934386020125935 116461966055376654 116499564309579382) (.w4 138560302979813849 164181049949589035 352935426558857794 164879020925718701))))) (.seq (.seq (.seq (.w4 352904274229956970 285917302475530882 225117466147753826 63126388105585251) (.w4 60028646979209578 160794696041403511 139122226436049142 184297452652797514)) (.seq (.w4 236376465148944994 164849554127654754 190206988539470586 164558273582802914) (.w4 139119971613745218 82403493903408714 60030171910702134 199640355847478418))) (.seq (.seq (.w4 80299061999011446 55804933238096950 58200584489600786 164562942402960530) (.w4 134335524074889282 84514556181153538 272823866827147598 60030163095456962)) (.seq (.w4 352904885189021482 140671258032278510 285911263557126982 199642262768521058) (.seq (.w4 257340780523228914 87892926120102895 247916454081373999 82124492799420206) (.w4 199501078485868898 56085772531730734 55381896104183350 56507830371420618))))))) (.seq (.seq (.seq (.seq (.seq (.w4 84552210286188014 308013594665222513 164597189331194418 237355404370413331) (.w4 44267886503462010 78325155208463258 332600389614900818 326161648415343226)) (.seq (.w4 199643980723196074 79647257105342 237364230352999014 332639000143529198) (.w4 63129858196440850 137433032938300862 117871922263435574 118714478881344542))) (.seq (.seq (.w4 94931518364125122 56085583533640042 192323651257435686 297876922220221782) (.w4 101546390794476094 285911263557520182 186412938863120226 74811490686277162)) (.seq (.w4 81455100722879634 139124872341164505 126034042774458210 236376937597045954) (.seq (.w4 164560807713772722 160757927730421826 139123235855599538 165971927858351030) (.w4 318705469225375142 237354747255919902 81420135393985006 100137804730141678))))) (.seq (.seq (.seq (.w4 74811490746830690 80722399673687186 31600472136976618 139263342040261750) (.w4 17383530199066106 84943400200507250 55664569413602602 112099112482049214)) (.seq (.w4 190071769891277930 236371891029611798 188380184163847950 199641816045262066) (.w4 107496110148756126 352906817851303677 37937070373931354 199501078648000294))) (.seq (.seq (.w4 55944863244683566 88173726575954062 197526789388830882 155276952433137194) (.w4 176565197174147254 306748512335233026 43277716455232934 164456267159245362)) (.seq (.w4 257343073891193110 342591552992253522 346401141733524478 150106923291579818) (.seq (.w4 307722520772022554 177829670175054630 365602135537947574 150238499356092381) (.w4 43428671488725602 257348012998071466 156958805919469294 43281835146553494)))))) (.seq (.seq (.seq (.seq (.w4 272546502184208702 160795456188780290 100982246844862222 74806203549420354) (.w4 192745868094934906 55944863254126866 197526755028043970 43319815574983922)) (.seq (.w4 371203588899540069 120123721991524162 111958804550323926 55944863290297386) (.w4 188381421260838382 257344254990426046 139402765177001510 111678347472964719))) (.seq (.seq (.w4 347976306978523798 192605134921729970 138561806229113782 114916005497703351) (.w4 156822625390500226 190208307094421606 17386712691189730 101546236153629622)) (.seq (.w4 138564782605142838 74811490746832114 257345711034666866 257341776844625234) (.seq (.w4 361348501868091966 153901462318944826 339779844014543202 22879387566015718) (.w4 257347978912007174 34419727586526418 150238375048189350 182048307175428706))))) (.seq (.seq (.seq (.w4 142924346289367070 257344254990426046 337137351578653867 165722762820915566) (.w4 138564782685229350 308396702766273778 257343116840992882 339819909610706322)) (.seq (.w4 177827745780400242 165123675973551110 111961372968166626 177829670174003174) (.seq (.w4 36245897153127651 164879020777214314 285912569442537442 332253879158247266) (.w4 196681964974056969 157001947718681598 154464450947912262 41590421210866914)))) (.seq (.seq (.w4 76072888222163606 116744085407731414 82686171419709146 197529310533977658) (.w4 101546390794477842 138564782801095478 199647120440497394 164181372072136411)) (.seq (.w4 363496617989575234 290557610805105229 290276070419174334 164566176563794490) (.seq (.w4 194996571621789662 177831529760096906 311524284067418078 84796675414626058) (.w4 310686331445511738 310546135185297266 138564782638176830 270374130))))))))
def a21 : List (Nat × Nat) := [(446,15185560866073798322514510345299929278934433279815128631851688625288912960),(2559,123701501165632),(1142,554659404806669826442052452410),(295,366701907410418134542189525590750925936159515675983930),(269,129363770408741611182047372),(580,1059748008922459266577161625740),(569,366701907410418134542189525590750925922648716659654714),(1351,2497981583820611368773040865129052884420526111),(214,25922522093344688100581578298764771340),(370,1544923141899199091237613166231070409944027483185208352780),(827,11953048547603523978851121174936933112179293771877241481592890),(906,621516932378291004067036266554),(1309,91056945439793800415541761051771101320),(1311,856075402700823694710032399550076355715160722766975387049629845815327),(2507,8519176590715650093018642929459362),(600,815636304548363394072345509644428546685827768901768097464137381175434),(452,2832499567445909065331333941241719875935920154),(586,70453627546443810735283589579543265320),(2363,95896508558680521204405382901450622214415287496820667942683533441656976310303),(814,76171182140358786830377122),(1936,97095014344251914460333556120809402301245359772875372643117834378),(2560,1277592810596467656758059982925),(1368,628946688824573509062037676194),(763,866192788877712661882932245345215715690341751718872680102500139532360),(2567,11249829238802683379307723143287649133762558501062501074206734),(1322,12756615661420712788439558359733930041068086649990209771667470),(1017,554659403625672847668015128580),(795,1806559108915163389654781543432840369739538447),(950,866192788877712672360437483367736144989245588328236656631285604220992),(2582,41875225637069025129032115555612065851),(2064,67707446875788349274849370),(1015,23204148713231393491663742666993095008592706764872),(2062,7013023625401454467443681427056780110271293997509552452206260032046170176)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 290317247313420345 83811384143580189 76072746652208938 56086476929435778) (.w4 192182909474116958 290280160215109338 310540324019834638 138561815024966802)) (.seq (.w4 53411269744367146 22880212098556354 310679111631832274 257344254990426046) (.w4 4020429898617790 143205950074982990 186129690070160318 82685093534696502))) (.seq (.seq (.w4 290558572748277306 192603498568291686 236371891170643834 100982246844862222) (.w4 188662831801901690 107494349477977234 272825649292976193 236376465147627070)) (.seq (.w4 115094173642724594 111643387537591365 371198455314616170 37937895129290094) (.w4 70021129027784486 154046425127291950 194295956026228846 143099207408846399)))) (.seq (.seq (.seq (.w4 186129690054821437 143065414445899710 313222276698184850 244541438388408602) (.w4 257348012961636906 315047126816232374 135180301329699406 192328474555261206)) (.seq (.w4 139265605389718870 59609118982611266 139120714540976430 138564782789301742) (.w4 110552645216048370 111684712685309002 188380639351868530 165125939620548578))) (.seq (.seq (.w4 150101532974327666 225118479753618530 74670753205785770 140107543454615654) (.w4 101546390794473174 188245867613850422 257344254990426046 115054616989600842)) (.seq (.w4 272541020731713534 80154906730370406 164597494298117350 95074261629210382) (.seq (.w4 297875139786376770 55944863278107894 257344590044534254 22311502721354827) (.w4 44402830313595782 177546283828970494 355019558517707706 154041761741481014)))))) (.seq (.seq (.seq (.seq (.w4 177829670112404358 205125986934760327 335316160897815118 109146129319798342) (.w4 138558503397697846 109707773488600614 56368785131774622 297875139854666950)) (.seq (.w4 56087451863943470 56507830371419702 257344590044534254 272541020681637670) (.w4 192743656402915138 110692480705175242 100982246992840426 199499618405255966))) (.seq (.seq (.w4 311807253466777542 56368785097428070 82692364882480326 197526772208438630) (.w4 299602781870036210 192740976251310513 40322559726397482 164175281833051366)) (.seq (.w4 140389873183035670 182151941479665522 35818955946791206 35967686111985678) (.seq (.w4 177686497331189154 3588808423015419 304072588517115090 154041761725354342) (.w4 177829670112396282 358537995682419642 182048972923405310 371198456412708418))))) (.seq (.seq (.seq (.w4 311808134022238018 151050717537180818 34415772946078810 177829669918147578) (.w4 26536697268116262 147995860827572522 48210383123321426 244540776963441938)) (.seq (.w4 177686497389519518 302938494138221299 182048972923405310 272400108172018418) (.w4 192742530901674614 41592834938969802 300688090020646734 139831836773912302))) (.seq (.seq (.w4 135607783687261786 101404442093621150 138564782687193886 70023031696201298) (.w4 140389628318780046 111684712580452030 115054616969283662 297874766146639082)) (.seq (.w4 55944863223188726 197526755028043970 299602781870036210 10493255819923865) (.seq (.w4 32299590735040946 245527588649378210 44122433393202598 153901453748545826) (.w4 140390221067915846 370530816742728350 77477626191745249 342633208619536678))))))) (.seq (.seq (.seq (.seq (.seq (.w4 196123679390114366 35959521626489810 177829670066001314 342661993717765046) (.w4 340523598174561909 342630116382544230 311811368243494914 55944863443128178)) (.seq (.w4 177829670070588910 358502959398327222 194992887762584530 177831207652495950) (.w4 371199293881264418 109146026340847362 192042176407740006 135609711997947138))) (.seq (.seq (.w4 285911263557652382 109707773488598882 112099692354151070 139124756160120386) (.w4 61715976639024662 188664631179019834 300652597558711850 190215071520859630)) (.seq (.w4 101546236202650698 95072401872587574 74811490668054082 61722479060258674) (.seq (.w4 188664631179019834 151055652528657962 46802776212440226 346148493329105114) (.w4 8943567178105138 154182447565964410 48208149740720210 13159300956095798))))) (.seq (.seq (.seq (.w4 492591946728602 303360809383691302 257348013139105186 46796046188714115) (.w4 48209099107009170 11048603695514934 8937803320729930 165019749673542082)) (.seq (.w4 244538122817048746 360225455083556594 220786103288665014 35967673223948237) (.w4 257344053151471014 139407218132358078 270431183479050714 135603063333266926))) (.seq (.seq (.w4 100137804698423198 75648682889777046 139130000447709818 46099319832678182) (.w4 37788696376182962 44402830329978810 201053653452133794 120094414333482574)) (.seq (.w4 63130914945830778 135608823114440982 199501525198900038 134618918800132750) (.seq (.w4 82692364825202546 61716951398156054 78885069524897126 138702822812354090) (.w4 299570685569994318 133913857036457230 199645604147045022 188666456617066430)))))) (.seq (.seq (.seq (.seq (.w4 345831126712913822 154182559205754358 303369068605804838 194711365441754570) (.w4 196158292662099090 302937716415342193 150101047635026370 177827574180286746)) (.seq (.w4 345901790628352954 279857635958138377 345868319903130030 160800897816794074) (.w4 273808887716586990 177551283217174094 70020836970930498 139120714540975834))) (.seq (.seq (.w4 140671258089559534 285911263557520198 231164225959038818 124347659202793150) (.w4 74808540208765502 188384981800519782 56367367874483442 321903825252191430)) (.seq (.w4 350088056515134066 194716265821442670 149960816959488922 43986003640654078) (.seq (.w4 116426430622015554 181763808677663870 109108081227538498 58201671083037826) (.w4 139263681184599322 118717695964939490 192602759707297558 65662905407315530))))) (.seq (.seq (.seq (.w4 236370894758284390 100137804698423054 138564782687330938 186412938927084786) (.w4 115054616969284654 163857042957608958 164597189331200022 361105064228622502)) (.seq (.w4 177263580608270617 203726609114539154 139126860714024814 339815283899728902) (.w4 34416305401307710 36245330182341626 361348282907466534 56227974707745370))) (.seq (.seq (.w4 361067453400685350 222578861256806370 197526772208436894 4011182802836626) (.w4 22869848582324398 308009944171480066 164175281801723994 3209631347446038)) (.seq (.w4 151364515238847929 493846246789414 194716261804344370 339846956125590454) (.seq (.w4 43418213410350649 147990251733844062 339815366615437914 177686505979452198) (.w4 6519480111662086 38110346 0 0))))))))
def a22 : List (Nat × Nat) := [(817,166235565324758115184877664),(785,143871470702081848198660252),(793,144476007398866557270081694),(399,37222562419876201041681450160644808708),(1016,554659404806561760941716340752),(951,192333435595262760151678401185874484711372902288130112),(786,470635596392997830004815283563570519757224857098145977718144727361723961149325343),(254,23203836456501933390243335183334784363305248219150),(2434,1739021061624014765450229945647430274110280352914129740111437583605774),(2547,2832499567444732764813970856036033781637423135),(796,192333435461429703413944239529594295756593848641978432),(2565,2832499567445909189139846381734332645071454239),(779,57450717129418375322639404538211153859584294153481542359467860014650156646431),(22,11249829238805241319409351447821334650249624529510149411569681),(2414,7012929251599623012495903926885520816462639840359123173479139334043205649),(290,4366609)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 45397986892907813 44122527618108526 164880227663024490 3167699758552118) (.w4 74669877215730834 222579686051488414 55944863242716830 135609660512604018)) (.seq (.w4 285917684533759902 143065749500006242 165968032479255698 327712668466356110) (.w4 225117466105292822 195003264276008047 149960795477840338 156687484120011822))) (.seq (.seq (.w4 318282895850804646 83811629239571390 311808073773557118 56086476931670690) (.w4 139127333212720322 143063005110801454 135607783552650354 310540324019834782)) (.seq (.w4 257344254990426046 177826877206931454 133920806323953590 94896339594189970) (.w4 272830992209743358 343755561018265610 140948717274867538 166150124932368462)))) (.seq (.seq (.seq (.w4 194716265850283434 146301088192992190 143627067326664778 310546367116809366) (.w4 135607783763418258 184163819082785051 60033358557676426 314625559649129490)) (.seq (.w4 41306463581962562 164456821223134266 44132204339598758 164597004647334146) (.w4 225115748224798886 134619653457646586 150106618215569695 180817915010291110))) (.seq (.seq (.w4 311809422547423797 135608423447726182 100137804698423198 60063969001411578) (.w4 207381467414207013 298442002473484938 313499066766000298 36100383540977558)) (.seq (.w4 147849733188162982 295625964230218310 290558035925599794 56086412667326322) (.seq (.w4 236374214741003258 311805758856826850 284223937342839954 107739974181787046) (.w4 74663090928948562 311954158566836470 101546390794472558 225119089562946358)))))) (.seq (.seq (.seq (.seq (.w4 283942128602649594 282815274994698602 257342863512114274 177826881481451518) (.w4 111961699398653350 56085836965676714 183600718919437306 360225455082381594)) (.seq (.w4 191301518906825278 156009934954896246 115204442824184254 59604055046559926) (.w4 56510441716124010 343616605875799610 165868650112033186 339253657949373438))) (.seq (.seq (.w4 162627105025106254 162063656840401042 236377697838502402 310540324019834638) (.w4 133878966011239570 335274311586354758 94226551098902882 236371530218277962)) (.seq (.w4 56368501648463398 55944863244684486 197526789388830882 12037257998698250) (.w4 160520707139504370 12314742980416798 4724105396027762 8800231376487546)))) (.seq (.seq (.seq (.w4 245522641028587938 297875139832123954 149961551389593442 147852584934646430) (.w4 91833604625500262 200908900132653210 218213512216742071 182327810735407750)) (.seq (.w4 156570539796534342 6971369966734410 8805694433075274 13018683691827334) (.w4 306737362595020802 308009939829463874 147849741749257338 135605146471305494))) (.seq (.seq (.w4 139123235900819670 55381896105894162 199645226295956974 74811490631354122) (.w4 15316195067110010 96619204234777049 91701190695685986 102252015212896082)) (.seq (.w4 186414360399648082 79872693093340710 47080518961765247 99714119167054050) (.seq (.w4 16121999539899098 345444269068193514 199360787742399038 200908891583878726) (.w4 56369214640294762 84796284578761926 77055482176276126 56649212084028970))))))) (.seq (.seq (.seq (.seq (.seq (.w4 134621500206941766 37647288922474250 182189392440132838 303360809349088410) (.w4 194856994880556898 177686836729679730 136593585866220190 216950666239381286)) (.seq (.w4 62283895683222290 154324873036762858 53693016158048542 199361865779972318) (.w4 102814866496362022 115054616982392270 56085708107221294 55381896104183350))) (.seq (.seq (.w4 197526789388830882 182189392461633066 303360809349088410 194856994880556898) (.w4 257344255138795378 92256542886958010 151790030634027726 137571820460638854)) (.seq (.w4 43417624696914466 56368501609926862 177118736892103878 41452750294029234) (.w4 138565315123019790 139124953802806198 177688932572012818 53701120988186103)))) (.seq (.seq (.seq (.w4 182190092647338278 303360809349088410 311812995879078102 177686497439057998) (.w4 285909305139467678 257347596521639778 17910485011212286 1769782104756002)) (.seq (.w4 2041035048157494 35541062680510658 165587248151989678 2885387100821182) (.w4 54537436774596742 205129474489393570 35960066974355570 199357081185621414))) (.seq (.seq (.w4 139123235900823082 126174953089868050 75655498986358338 257347974372729502) (.w4 53727002349217790 283095049434370645 135604673929615402 13026071090242206)) (.seq (.w4 177685780177289222 139123235788100534 346040737014681386 155454105773612017) (.seq (.w4 344742488663331410 158681889756096890 346144065328975106 213151794778277322) (.w4 137714602416607706 88038512686078846 82687258086672894 55944863221221738)))))) (.seq (.seq (.seq (.seq (.w4 77759152437659790 63408266543302218 115054616925378066 11050201518642350) (.w4 13027496949777754 177545764243439622 16116879937700090 164881430396076114)) (.seq (.w4 150101232338276194 297875139748897438 310541406442951922 160759379610508434) (.w4 271980038912943726 165165847252372910 64952015226475090 236372775737950666))) (.seq (.seq (.w4 199501078613528334 124344708622653002 82686785597017602 55523290702874170) (.w4 165298115140060710 70705969565806 302937712122995138 297875139832781606)) (.seq (.w4 154042607882014562 74811490700694770 64996528456540794 102248660856544133) (.w4 165165847232581038 80573876433916498 127583436221909710 134475995443435562)))) (.seq (.seq (.seq (.w4 236370594075185510 200768115440684814 102811636575966798 115054616982392270) (.w4 63408266542777914 72677426926170 308144737208574402 8796181234389946)) (.seq (.w4 139124039021175202 177827909077115154 311808486209556762 360225455082375246) (.w4 97182038270708167 6967186574479682 16119345133462682 326169963348690154))) (.seq (.seq (.w4 88041274305354978 13018859773165818 308152193259872674 164878548344836206) (.w4 177545764006465818 75655915505259454 135610046934747214 139123235900819670)) (.seq (.w4 115054616960639250 197526772208436954 257344590146508018 365007582071728126) (.seq (.w4 76073631396333066 1064406838353774 5700033874690686 5982359062773874) (.w4 79613926244390 306743306776282114 153901453748535386 947))))))))
def a23 : List (Nat × Nat) := [(2414,7012983178897828451520088855194380468014438700312260845396276427540922385),(2671,304927232520124449676032102880697958269004),(2118,2832521347511274806557561332410568359109263424),(1607,54960288934201832966343683832130109510885405730203427974970473477023216379025317966381087),(1284,345764107354118114182109620418778470023199),(765,470632429761285313659975708147270221744628534279127491304805736526682351579955230),(565,42706601690903236005011917149263429696),(557,577156116819902881056481227624298949738536),(114,11249908930072867438153812034687224736237835570623611681366028),(1759,6800137869170605643855138259352177262463082442065942152098307122588090516017861099532),(730,2832521345517392240621250541288601600047775808),(236,1963467765283732309271313454008535857728228689425790206659982830545176927116248217825203182958990251253800977)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 236373188011430469 297875139866464014 59609118942497070 199642155270735418) (.w4 257767810608503954 492626312371566 303360749254284254 194997732237317046)) (.seq (.w4 2040746195910778 35547195893813026 3308381325033722 150246513777509498) (.w4 135037665343641286 257342631367739506 359836524195286798 290979466870854105))) (.seq (.seq (.w4 297875139899367278 197526772208437550 19180193533466154 154323275259380362) (.w4 177404317936713822 41448773185770410 37647293167764022 297875139961750578)) (.seq (.w4 19954961535933586 19633212650226205 211314566693182 332496076489036194) (.w4 43418213243885246 283103828171359758 34410438644666978 205129474437611614)))) (.seq (.seq (.seq (.w4 74661845479919730 195002770490729118 79591188047271330 124350661389784610) (.w4 222580703745216002 197526772208436894 102809751168947754 285911718782109830)) (.seq (.w4 310546367119953762 1024198637984914 76076478693969662 201047640442734142) (.w4 54405520114161194 283102337825444314 82692364836608574 199642155270735418))) (.seq (.seq (.w4 291014973244382354 43418213410350649 74665754001609062 5983664975454878) (.w4 3307333405966374 150101576053234470 36243753833140814 222577353759331258)) (.seq (.w4 56085708124000226 56369609713584262 115061987212730302 310546367119953762) (.seq (.w4 199640265768508562 159388171543159067 298018282355757410 127026168226193698) (.w4 160514006720118786 56366517319831298 303370344502077710 225117466101091526)))))) (.seq (.seq (.seq (.seq (.w4 147849741736288466 166005302977697182 164286522535253414 226238632875723322) (.w4 290838218165258970 298443445690761414 351845880627522 63827347963053198)) (.seq (.w4 9079279713061734 283947119184514930 178108731415926010 195002791829639746) (.w4 163893317234267554 310541844496978490 199361865988381842 225115215582664262))) (.seq (.seq (.w4 97325596719423698 241435842170623095 331232123569636982 184304835902120578) (.w4 6828291626306202 502311509885534 37788017920511170 332351851735618914)) (.seq (.w4 338413635308691886 150101575907873810 194294040648684110 177545407655777686) (.w4 257347974638801854 200627425231448062 295625964261545514 194997216962057799)))) (.seq (.seq (.seq (.w4 311773749565526582 63404521349649990 79591188105601658 200667467269083722) (.w4 327712307714921017 165974685257766310 150101533133968318 336756495367606862)) (.seq (.w4 115344677577361781 137438483352463806 236377478979587954 257348013014323786) (.w4 177826826755970462 83784700699808366 137575067528402258 11329559172554158))) (.seq (.seq (.w4 182187266432237578 107879530474702394 350933155785285510 177827256252699194) (.w4 194857003338764910 183597738134411838 311805758856829182 257343524850181474)) (.seq (.w4 284224784579331775 60733257919304242 311954158508247114 164739352729036130) (.seq (.w4 257347974580738302 282363686101133310 95915203531050898 343756192283038034) (.w4 115198593088430446 61715117697859698 142217755355317918 74802063159920198))))))) (.seq (.seq (.seq (.seq (.seq (.w4 311672413199996398 194716265971262114 177830971293246890 161641560340369910) (.w4 152916231198806054 310539697137721614 79626372573502610 21190086611641033)) (.seq (.w4 95070275959981046 56369257623650314 139128419985859246 297881599439080646) (.w4 146160891777458122 199643340782899478 36105116621804958 164635530484580474))) (.seq (.seq (.w4 35822168418885577 308427256036139374 301150894237619134 372602563025637405) (.w4 56084973677248518 185426118518580946 297879220032705682 2612832746677886)) (.seq (.w4 194718168774542290 177821947567084966 79871507712869331 22870054599594210) (.w4 344455168325652678 381891370085454298 61713403676532538 37652739274508650)))) (.seq (.seq (.seq (.w4 35819410973066290 138559568473694638 40330028802184686 181907917562777598) (.w4 194716407770842066 311808271289484290 319791809273994386 177268639005647742)) (.seq (.w4 319730145358844850 34419410517034222 257342863325602462 139260936824325075) (.w4 222786428929118 35539576739794558 115060406635005506 44122433238533642))) (.seq (.seq (.w4 358538164272701714 179938434539001542 164597919488082898 311808035282425254) (.w4 164633769654423522 110130956660186857 345726547475108438 22878717553614650)) (.seq (.w4 5423137220395646 78883544761706046 55520941392208290 56233905927297830) (.seq (.w4 138559568551151142 297876922256262150 163893849766698954 164597193626816574) (.w4 257342863582370366 164633769588364462 146446094873731005 199643340869276230)))))) (.seq (.seq (.seq (.seq (.w4 277186583081423431 94932338886381926 135183878767053102 56088091764793418) (.w4 335598653793968822 283946513623223290 166004095947838866 177827238966928782)) (.seq (.w4 164878969251631214 183598923513144418 311808035282424390 159777257933049826) (.w4 229754012333713174 61717071578475110 56088650113943914 298022212246772210))) (.seq (.seq (.w4 319553330257929766 194716265820787306 299983053834617978 161641968361481970) (.w4 152916231198806054 311808271438782734 75085724289271898 360225455082375382)) (.seq (.w4 271417203833409294 159813291574895958 119844046827096398 161641955454555430) (.seq (.w4 130395870864544270 55524093861758522 158088407960323622 38914123987487410) (.w4 70706098405686 164601441324966338 236372810115779382 197527373588924170))))) (.seq (.seq (.seq (.w4 302937712122988218 162204093681968618 152916214033618486 311809985116442662) (.w4 129235230095116366 100137280797087082 159817681003159094 199081739472016642)) (.seq (.w4 162204171017325902 63408318181741042 84802190151459486 103373392498724474) (.w4 60591657054307882 158121383600884403 63127294269653854 147426627317208034))) (.seq (.seq (.w4 56930021341464342 63861325462571506 338122741421773197 101410038658569118) (.w4 162204621937774494 149252374906736734 45677168388678302 162342353145464083)) (.seq (.w4 45679496508805642 156014534596298518 177687180235706198 124486146086995722) (.seq (.w4 8796181121664586 135605533183123874 74811490699908030 191901417443890498) (.w4 198795016097700002 55522908469138662 11053998315865638 1815))))))))
def a24 : List (Nat × Nat) := [(10,1557183105037630163622898907724829110306369486576821665809),(141,57449916429104113174880874130635160393807474553081690094005396822120481792017),(540,11485422667860731876480610585591988488676386437082913782065718728207679492),(2067,6184659029281851468705787760240991006655947256689500559924550503451828241),(1170,72543814246076455114899552),(2328,37222562563477547055477240999721558033),(2392,37222562563482685949517865546124877841),(2271,18818773941493222077940666388787765488266275708945),(244,856070465283157127721322497867676269363598866060978129696468415086624),(565,628946083107127438608685400128),(1169,159215422982372094360775665903532898926152796160055277556244668445),(705,1557183105129977658394163975796674778526227276604623290440),(684,2372493184093630825548998831142411642804921498099228672029),(453,35271537483273720004358107375644510300806452784876997511363977584210188963656653737228663024406560802)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 138565336562730773 257342936526561422 199218864859189746 271837553364862743) (.w4 336302792048447886 11049840916369854 191901632296976386 188240619249014090)) (.seq (.w4 99293238212892834 341508760413995258 152915496734759486 161642432218731010) (.w4 147424802117718162 55523672962959462 145458299695203878 99327331629864478))) (.seq (.seq (.w4 162482617910371765 2885387095575206 152919134727906818 149257533227471362) (.w4 137572232789430130 95490594302231635 8936832806888294 194294062256432358)) (.seq (.w4 54536964477228430 135603651986919942 177545304546021626 147424802117718162) (.w4 55381896149534822 197526789388832210 158085049408360486 170649408011962842)))) (.seq (.seq (.seq (.w4 170227208562217718 169945737880212866 169664275788141314 169382813696070418) (.w4 169101347309032218 168819885216961314 168397685636535086 168116219249365818)) (.seq (.w4 173464192266998598 189368073911734946 101409647655458062 167134063269581458) (.w4 227371679712875018 335874777145737706 149261347179926278 89581118639902330))) (.seq (.seq (.w4 191760855922312746 177546086239638862 174449432000533326 174871670236058466) (.w4 175149107987420486 174308733193884534 302938498261128754 138143218770317562)) (.seq (.w4 293230785552650754 257342936526557042 166427163229229702 177827724419339830) (.seq (.w4 162452154920931826 342354203379705098 167412518946279870 307159836954662362) (.w4 152917386522730914 161642432218731010 293230785552650386 139125778433774918)))))) (.seq (.seq (.seq (.seq (.w4 199218353835809938 136313751648637991 6830529401267454 97330223146271002) (.w4 159807871164687206 332355704075517954 194153294570399110 198793366770750870)) (.seq (.w4 138561900767419198 42722776486843622 236370460768669554 152917382227758862) (.w4 177686497301303810 147432034691256818 64529845712652938 215118941072460814))) (.seq (.seq (.w4 197526763618240326 145458290991766674 55699143978063390 355015075436630461) (.w4 162210377349801154 152915720112383030 245377474262703250 188240619248883018)) (.seq (.w4 95635369185712290 199923699043471118 311806214135157262 55381896133544014) (.w4 199218353801991662 294638657498750098 221038436753146490 227783962209355274)))) (.seq (.seq (.seq (.w4 156012382777315106 355020706334057694 302937531739874498 199083599192855810) (.w4 177545291687464818 56087868535804858 55524093893084726 177831770307626534)) (.seq (.w4 44266606705185266 311808868432544666 136314321656978578 8806197242040658) (.w4 200062555525554594 145457621210173954 44269793620988154 17672688008266650))) (.seq (.seq (.w4 177831770405798138 154883519641855031 319408490814445262 138566479327732314) (.w4 95631211657369762 55666480606675866 56649362429773986 55381926149424682)) (.seq (.w4 135607783611893302 162204621997805398 177686497301303334 311805840473002482) (.seq (.w4 75650899208898638 136455050604549662 101405317405576934 55523673023908314) (.w4 162492015371422338 191905622183716094 188242715193054538 139123132741524030))))))) (.seq (.seq (.seq (.seq (.seq (.w4 9785368179705022 318840988322171546 145462521773621250 194434769551560954) (.w4 295624521136149934 8941707516383326 162204093681051042 199221768184341150)) (.seq (.w4 132786638605680919 158973629613933266 201329154029853186 118715977778530938) (.w4 84796108496506490 217378287407531578 136588187113292054 162065319028267582))) (.seq (.seq (.w4 194571413874738954 25835415973465858 177549599397183494 318840988322171546) (.w4 145462521773621250 194434769551560954 295624521136149934 8941707516383326)) (.seq (.w4 162204093681051042 257340780523229710 105203030295942686 55522650754455586) (.w4 154888974028179758 156008186721142390 157424323508511914 21326554970522666)))) (.seq (.seq (.seq (.w4 37797745872273602 303363901725151678 330532134093652222 338972174382077358) (.w4 295620930543494546 311808404481314534 236376465110141030 199923707690815246)) (.seq (.w4 145457140021137658 177686497315459598 74843239098159602 139129841315554773) (.w4 96626570203959634 302937561890491046 284224423887181366 162485869320539918))) (.seq (.seq (.w4 142219786922043250 162204621962022742 283098217813612062 195142580295766394) (.w4 139127311875641246 162208629181455506 82688207212450042 8796211185911354)) (.seq (.w4 307441741389669523 73467568661910 191619942598255882 329405040266645346) (.seq (.w4 3881123726035622 36244118982037258 59609118886273442 200064367735801402) (.w4 284224423887179814 152916231186878410 199218847702519566 30196474247948147)))))) (.seq (.seq (.seq (.seq (.w4 159813291574886662 119844046827096398 199218469730325798 78325138068836138) (.w4 915624993396063 162346566207088190 191760684300576218 293233328179582274)) (.seq (.w4 100700737471455014 199923699043473982 302938549642007054 55944863287150954) (.w4 125752259509029058 56650638013171242 284224423831471686 135605236663390354))) (.seq (.seq (.w4 145458299661783998 124523572485889170 136588337420896589 22880345520900431) (.w4 119840529132881106 36240004348710770 55944863244689826 142223905824118254)) (.seq (.w4 161642432209687042 257344577119393334 333628693870323255 78326680868950354) (.w4 56086412547131778 55381896105887286 191619933885109742 257345268652381514)))) (.seq (.seq (.seq (.w4 284224423782980158 135605236663390154 191514616956261310 137290242459505037) (.w4 23021091279412470 191760684257187138 344182476543956198 74669331575672274)) (.seq (.w4 311954154201483310 56931047993714546 56085583529707306 166005895553812006) (.w4 142223905672594438 257347974442059854 200062555333794366 145457140021137658))) (.seq (.seq (.w4 199218847702520334 341328149855799510 227794532123873170 145457144307457170) (.w4 48625593786668574 23714646916137334 26254493131669774 158970558712316102)) (.seq (.w4 100137289334458522 147426958027198366 85360943979366486 74530015587797214) (.seq (.w4 199216210559442066 247919497905671990 367264867608760066 354457816374646186) (.w4 100143027435406858 23015306232008502 294678361478463598 0))))))))
def a25 : List (Nat × Nat) := [(2317,8136018929733104983781605605377897085031036966064508706725894),(2341,567042734319126892912762298507),(595,1064700373542533120686063722638),(1360,11752107719562908055349903852545419693184449569774423345791005),(1060,628946083033146804781091192896),(2093,7853574392909311715167840936907188338057505902456588520201458302802420393392132238103203653424108822059985403627739753617023058529487811288491472947430605811102287254073163780)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 138137983241887925 177826779522732282 311806085297673146 139121303031711814) (.seq (.w4 56087868485208426 56649529943459382 189227323557611078 55381896128697882) (.w4 257342936492742126 119842139777734174 84093013819823335 23014782001680690))) (.seq (.w4 79874269468108098 152915419519191418 311808868436480514 139121303031711814) (.seq (.w4 197526772208437610 257344577119393334 340766389384449834 156007611089885030) (.w4 152915419426264294 161642427923763714 142223085400171166 188275820808046682)))) (.seq (.seq (.w4 340659383636922889 4152441262383802 189086590364225914 55381896128697882) (.seq (.w4 152917386520368622 162627100699988482 257340771933292526 190494270085205962) (.w4 58488213053083506 135183118680787098 60872620953506214 32309417638953614))) (.seq (.w4 335589767487623546 338265768226006218 139124820602458734 162204621997805326) (.seq (.w4 177686505891237926 311806196953583366 142216338176804934 190529454537771098) (.w4 53554907346052445 286756912471016394 304771989826109446 31877331352881114))))) (.seq (.seq (.seq (.w4 329823181087379234 138138009104353658 71429693593031170 191760675755200354) (.seq (.w4 82689087867132066 197526772208438906 200067584617807946 145456860847739838) (.w4 142223085400171166 129242449881008218 159812376685513786 156008831172683090))) (.seq (.w4 135609814951077194 162627117886803798 311806085297673150 138558353078290502) (.seq (.w4 221878502463578254 56087868574210622 145458299695203894 244361317363291678) (.w4 205406379412095158 303363828855931954 162205914904339822 82687614506963894)))) (.seq (.seq (.w4 200064367735801402 195316302998343718 334322068944388265 3875084871599002) (.seq (.w4 195282510188707914 236377560463773538 152917386522726158 177826779507134978) (.w4 74530015650714554 75228527624133778 200099337492959730 336859132026881501))) (.seq (.w4 43841246024369034 118294736158135554 207241855165471586 85366256946062722) (.seq (.w4 152915445123320026 177686497300779522 161642432221877682 71849011250136182) (.w4 56087795492916858 236376465169520674 180928376181329958 165999972763116038)))))) (.seq (.seq (.seq (.seq (.w4 32449565624996798 3452829571420538 166010190650086810 142216338114549302) (.seq (.w4 71426571137655454 149256236081809478 162064150762558398 199220015910425090) (.w4 257347974377182766 164419000775157758 264237583129576978 164320507530904326))) (.seq (.w4 32584506051079018 12033431070642610 131523188055412586 135464121193138998) (.seq (.w4 186273515510761666 312366866172805494 8796237084956066 48208540667552162) (.w4 286334648739889154 98309304025289274 56650354713894422 199640587739530822)))) (.seq (.seq (.w4 75650911913186482 33049118599881338 90431900113378685 343892883955194902) (.seq (.w4 102250078233367102 351214583469115950 23155472230063954 199501078558743102) (.w4 136590742671529514 360225455082375914 41731059890029203 12033431106420938))) (.seq (.w4 195875533506942402 12316924681982385 45253100466930006 132509359843247370) (.seq (.w4 123888309230702494 131525455798143494 139260451375876954 283095951131740502) (.w4 135607783555008734 199501078613528474 136591679012409202 257347974377179882))))) (.seq (.seq (.seq (.w4 190074367295858686 41593496496311574 2756314838929874 62277345894142306) (.seq (.w4 75654773167429138 140530520449156874 82405680120796706 78885713777855326) (.w4 55524703805311474 108018923736603418 115054616988028366 55944863274436970))) (.seq (.w4 23434194130241698 194716261812731914 245525793361166470 71839910139302) (.seq (.w4 308003999752200718 163893815535800162 98309304025288562 115200847868797562) (.w4 146161909696235082 257340926435333674 284503153240025086 194999643597243394)))) (.seq (.seq (.w4 10907363801072643 137610655655201450 102221152900944189 32022071569091118) (.seq (.w4 22316497804660554 149963647479522914 10732589664380926 158540989144048146) (.w4 267760658783864046 326871172769189610 75652088812871958 8796133858019082))) (.seq (.w4 21182394314850482 302937445889802614 63545310380621834 245525909369326430) (.seq (.w4 138557764587037358 244115115821045158 164175281922577902 310541844487016506) (.w4 8827 0 0 0)))))))
def a26 : List (Nat × Nat) := [(1387,181106819111997741000145394285850096909549405932355591),(565,76775644901507174291275840),(962,6435772554006990067278007327954367784384319871445839711526795337527360925598509907982),(977,25944152023788245094595144558115578050034845032460),(2456,577156116819902881056407440646904599904296),(2206,3673303069139884706681399568846055631302537070054216120724789186577333059739978039327)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 43).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 31 then (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff48461078200e3cf86b70cff151c2a1053e8a6b14c8298c5190971125c22ac3f907ca0f8c1ef437786b90b2a150029f853e0a7814ec23e043a0870102c1eb83b907120b8016e012d024c042006a00ad008c006400b0014 else (if page < 2 then 0x289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f else 0x291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f)) else (if page < 5 then (if page < 4 then 0x299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f else 0x2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf) else (if page < 6 then 0x2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f else 0x2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f else 0x2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf) else (if page < 10 then 0x2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f else 0x2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f)) else (if page < 13 then (if page < 12 then 0x2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f else 0x2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf) else (if page < 14 then 0x2e9e5d38ba6974c2e965d28ba497482e8e5d18ba297432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f else 0x2f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba89750)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x2fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc89790 else 0x3020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d1) else (if page < 18 then 0x30a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc091811 else 0x31226240c47988e311a6230c45988a31126220c439886310a6210c419881310061fcc3f187d30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc291851)) else (if page < 21 then (if page < 20 then 0x31a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c499892 else 0x32286448c889910321e6438c86990c32166428c849908320e6418c82990432066408c80990031fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d3) else (if page < 22 then 0x32a8654cca9195132a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b1915 else 0x332a664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab1955))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x33aa6750ce999d233a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996 else 0x342e6858d0a9a1434266848d089a10341e6838d069a0c34166828d049a08340e6818d029a0434066808d009a0033fe67f8cfe99fc33f667e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b8cf699eb33d467a4cf419e733cc6794cf199e233c26780cef99de33ba6770ced99da33b26760ceb99d6) else (if page < 26 then 0x34ae6958d2a9a5434a66948d289a50349e6938d269a4c34966928d249a48348e6918d229a4434866908d209a40347e68f8d1e9a3c347668e8d1c9a38346e68d8d1a9a34346668c8d189a30345e68b8d169a2c345668a8d149a28344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18 else 0x352e6a58d4a9a9435266a48d489a90351e6a38d469a8c35166a28d449a88350e6a18d429a8435066a08d409a8034fe69f8d3e9a7c34f669e8d3c9a7834ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a58)) else (if page < 29 then (if page < 28 then 0x35ae6b58d6a9ad435a66b48d689ad0359e6b38d669acc35966b28d649ac8358e6b18d629ac435866b08d609ac0357e6af8d5e9abc35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98 else 0x362e6c58d8a9b1436266c48d889b10361e6c38d869b0c36166c28d849b08360e6c18d829b0436066c08d809b0035fe6bf8d7e9afc35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb8d769aec35d66ba8d749ae835ce6b98d729ae435c66b88d709ae035be6b78d6e9adc35b66b68d6c9ad8) else (if page < 30 then 0x36b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4c36966d28da49b48368e6d18da29b4436866d08da09b40367e6cf8d9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c36366c68d8c9b18 else 0x37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad1b59))))) else (if page < 47 then (if page < 39 then (if page < 35 then (if page < 33 then (if page < 32 then 0x37b26f60deb9bd637aa6f50de99bd237a26f40de79bce379a6f30de59bca37926f20de39bc6378a6f10de19bc237826f00ddf9bbe377a6ef0ddd9bba37726ee0ddb9bb6376a6ed0dd99bb237626ec0dd79bae375a6eb0dd59baa37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a else 0x38327060e0b9c16382a7050e099c1238227040e079c0e381a7030e059c0a38127020e039c06380a7010e019c0238027000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda) else (if page < 34 then 0x38b47164e2c1c5738ac7154e2a1c5338a47144e281c4f389c7134e261c4b38947124e241c47388c7114e221c4338847104e201c3f387c70f4e1e1c3b387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a else 0x39367268e4c9c98392e7258e4a9c9439267248e489c90391e7238e469c8c39167228e449c88390e7218e429c8439067208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038de71b8e369c6c38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b)) else (if page < 37 then (if page < 36 then 0x39bc7374e6e1cdb39b47364e6c1cd739ac7354e6a1cd339a47344e681ccf399c7334e659cca39927320e639cc6398a7310e619cc239827300e5f9cbe397872ece5d1cb8396e72d8e5a9cb4396672c8e589cb0395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c else 0x3a427480e8f9d1e3a3a7470e8d9d1a3a327460e8b9d163a2a7450e899d123a227440e879d0e3a1a7430e859d0a3a127420e839d063a0a7410e819d023a027400e7f9cfe39fa73f0e7d9cfa39f273e0e7b1cf539e873cce791cf139e073bce771ced39d873ace749ce839ce7398e729ce439c67388e701cdf) else (if page < 38 then 0x3ac8758ceb11d613ac0757ceaf1d5d3ab8756cead1d593ab0755ceab1d553aa8754cea91d513aa0753cea71d4d3a987528ea41d463a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a3a7274e0e9b9d363a6a74d0e999d323a6274c0e979d2e3a5a74b0e959d2a3a5274a0e939d263a4a7490e919d22 else 0x3b52769ced31da53b487688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d943b267648ec89d903b1e7634ec61d8b3b147624ec41d873b0c7614ec21d833b047604ec01d7f3afc75f4ebe1d7b3af475e4ebc1d773aec75d4eba1d733ae475c4eb81d6f3adc75b4eb61d6b3ad0759ceb31d65))) else (if page < 43 then (if page < 41 then (if page < 40 then 0x3bdc77b4ef61deb3bd477a4ef39de63bca7790ef19de23bc27780eef9ddd3bb67768eec1dd73bac7754eea1dd33ba47744ee81dcf3b9c7734ee61dcb3b947724ee41dc73b8c7714ee21dc33b847704ee01dbf3b7c76f4ede1dbb3b7476e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa else 0x3c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c52789cf131e253c467888f109e203c3e7874f0d1e193c30785cf0b1e153c28784cf091e113c1e7838f069e0c3c167828f049e083c0e7818f029e043c067808f009e003bfe77f8efe1dfb3bf477e4efc1df73bec77d4efa1df33be477c4ef81def) else (if page < 42 then 0x3cea79d0f399e723ce279c0f379e6e3cda79b0f359e6a3cd279a0f339e663cca7990f319e623cc27980f2f9e5e3cba7970f2d9e5a3cb27960f2b9e563caa7950f299e523ca27940f279e4e3c9a7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e36 else 0x3d6a7ad0f599eb23d627ac0f579eae3d5a7ab0f559eaa3d527aa0f539ea63d4a7a90f519ea23d427a80f4f9e9e3d3a7a70f4d9e9a3d327a60f4b9e963d2a7a50f499e923d227a40f479e8e3d1a7a30f459e8a3d127a20f439e863d0a7a10f419e823d027a00f3f9e7e3cfa79f0f3d9e7a3cf279e0f3b9e76)) else (if page < 45 then (if page < 44 then 0x3df07bdcf7b1ef53de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dcc7b94f721ee33dc47b84f701edf3dbc7b70f6d9eda3db27b60f6b9ed63daa7b50f699ed23da27b40f679ece3d9a7b30f659eca3d927b20f639ec63d8a7b10f619ec23d827b00f5f9ebe3d7a7af0f5d9eba3d727ae0f5b9eb6 else 0x3e787cecf9c9f383e6e7cd8f9a9f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f273e4c7c94f921f233e447c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f173e2c7c54f8a1f133e247c44f881f0f3e1c7c34f861f0b3e147c24f841f073e0c7c14f821f033e047c04f7f9efe3dfa7bf0f7d9ef9) else (if page < 46 then 0x3f027e00fbf1f7c3ef67de8fbc9f783eee7dd8fba9f743ee47dc4fb81f6f3edc7db4fb61f6b3ed27da0fb39f663eca7d90fb19f623ec27d80faf9f5e3eb87d6cfad1f593eb07d5cfab1f553ea87d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f493e907d1cfa31f453e887d0cfa11f413e807cfcf9f1f3d else 0x3f8a7f10fe19fc23f827f00fdf9fbe3f787ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa03f3e7e78fce9f9c3f367e68fcc9f983f2e7e58fca9f943f267e48fc89f903f1e7e38fc69f8c3f167e28fc49f883f0c7e14fc19f82)))) else (if page < 55 then (if page < 51 then (if page < 49 then (if page < 48 then 0x401480250042007400c8015002200340028000fff9ffe3ffa7ff0ffd9ffa3ff27fe0ffb9ff63fea7fd0ff99ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff31fe43fc67f88ff09fe03fbe7f78fee1fdb3fb47f64fec1fd73fac7f54fe99fd23fa27f40fe79fce3f9a7f30fe59fca3f927f20fe39fc6 else 0x40a68149028a050409e8139026a04c40968129024a048408e8119022a04340848105020203f407c80f501e203b407480e501c2037406c80d501a2033406480c1017a02e405a80b1015a02a405280a1013a026404a8091011a0224042808100fa0194030805d00aa01440268049008a010401e8039006a00c) else (if page < 50 then 0x4132826104ba0954128824d0492091411e8239046a08c41168229044a087410c8215042208341048205040207f40fc81f503e207b40f481e103ba07640ea81d1039a07240e281c1037a06e40da81ad035206940d0819d033206540c8818d031206040be817902ea05c40b6816902ca05840ae815902aa054 else 0x41b6836906ca0d841ae835906aa0d441a68349068a0d0419e8339066a0cc41968329064a0c8418e8319062a0c44186830506020bf417c82f505e20bb417482e105ba0b6416a82d1059a0b2416282c1057a0ae415a82b1055a0aa415282a1053a0a6414a8291051a0a24142828104fa09e413a827104da09a)) else (if page < 53 then (if page < 52 then 0x4248848d09121214240847d08f211d4238846d08d21194230845d08aa11442268449088a110421e8439086210a4210841d08321054208840d08020ff41fc83f507e20fb41f483e507c20f741ec83d507a20f341e483c507820ef41dc83b5075a0ea41d283a1073a0e641ca8391071a0e241c2838106fa0dc else 0x42ce85990b2a16442c485850b0215f42bc85750ae215b42b485650ac215742ac85550aa215342a485450a8214f429c85350a6214b429485250a42147428c85150a221434284850109fa13e427a84f109da13a427284e109ba136426a84d1099a132426084bd097212d425884ad09521294250849d0932125) else (if page < 54 then 0x436286c10d7a1ae435a86b10d5a1aa4350869d0d321a4434286810cfa19e4338866d0cd2198432c86550ca2192432286410c7a18e431a86310c5a18a431286210c3a186430a86110c1a182430286010bf217d42f885e90bca17842ee85d90baa17442e685c90b8a17042de85b90b6a16c42d685a90b4a168 else 0x43f087dd0fb21f543e887cd0f921f143e087bd0f721ed43d887ad0f4a1e843ce87990f2a1e443c687890f0a1e043be87790ee21db43ae87590eaa1d443a687490e8a1d0439c87350e621cb439487250e421c7438c87150e221c3438487050e021bf437c86f50de21bb437286e10dba1b6436a86d10d9a1b2))) else (if page < 59 then (if page < 57 then (if page < 56 then 0x44868909120a240447e88f511e223b447488e511c2237446c88d511a2233446288c1116a22c445688a9114a228444c8895112222344448885110221f4438886d10ca217442a884d10922114420883d107220d4418882d10522094410881d10322054408880d1012201440087fd0ff21fd43f887ed0fd21f9 else 0x451e8a39146a28c45168a29144a288450c8a15142228345048a05140227f44f889ed13d227944f089d913aa27444e689c5138226f44dc89b5136226b44d289a1133a26644c8898d131226144c0897d12f225d44b8896d12d225644aa8951129a25244a28941127224d44988929124a248448e8919122a244) else (if page < 58 then 0x45c28b8116f22dd45b68b6116b22d545a28b41167a2ce45988b2d16422c745888b0d160a2c0457e8af915ea2bc45768ae515c22b6456a8acd15922b145608abd15722ad45588aad15522a945508a9d15322a545488a8d15122a145408a7d14f229d45388a6d14d229945308a5d14b229545288a4d1492290 else 0x46608cbd196a32946508c9d193232546488c8d191231e463a8c6d18ca318462e8c5518a231346248c45188230f461c8c35185a30a46128c21183a306460a8c11181a30246028c0117fa2fe45f88bed17d22f945f08bd917aa2f445e68bc9178a2f045dc8bb517622eb45d48ba517422e745cc8b9517222e3)) else (if page < 61 then (if page < 60 then 0x47508e9d1d323a547488e8d1d123a0473a8e6d1cd239947288e4d1c8a390471c8e311c52388470c8e111c1a38146fe8ded1bd237946f08ddd1baa37446de8db91b6236b46d28d951b1a36146c08d7d1af235c46b68d651ac235646aa8d511a9234d46988d2d1a4a348468e8d091a0a340467c8cf519d2337 else 0x563ab351527add64f32ae95762aabc5e16b9bd2a12a725892a515559aea34fb0bb655e82ba154d2a1b15f729535486b5517872c96540ea939242a766561ab0f934e26115872ab391e523c8478c8f151e223c347808ef51de23bb47748ee51dba3b6476a8ed11d923b147608ebd1d723ad47588ead1d523a9) else (if page < 62 then 0x505297013a527424ec4a0a1620ae475312b8c53afa67b4d12b7f13dda5a352f099d529f2558514eb8c12f7a97e5ab4acf54da2a3249f8af695bb26a04fac9dd5531a6c4541c9c15304ae2158a0aca159d25f85508ad2d537a535536abac52a3a9c14cbeba05625accc4f00a6cd5d8ab6d4e9297e55a72616 else 0xb33d6e4a8024fe699994ce29814d08b55969f28c24a4ab4416c4ad495186b11125f243b5620928d32f24475c6cb8916d9a52f))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9265 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-9265)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 27, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<3995) : wantedMask i=outRhs i := by
  by_cases he0_31 : i<1984
  · by_cases he0_15 : i<960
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
      · by_cases he7_11 : i<704
        · by_cases he7_9 : i<576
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
            · have h := outPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
        · by_cases he11_13 : i<832
          · by_cases he11_12 : i<768
            · have h := outPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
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
    · by_cases he15_23 : i<1472
      · by_cases he15_19 : i<1216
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
            · have h := outPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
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
            · have h := outPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
      · by_cases he23_27 : i<1728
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
        · by_cases he27_29 : i<1856
          · by_cases he27_28 : i<1792
            · have h := outPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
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
  · by_cases he31_47 : i<3008
    · by_cases he31_39 : i<2496
      · by_cases he31_35 : i<2240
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
            · have h := outPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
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
            · have h := outPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
    · by_cases he47_55 : i<3520
      · by_cases he47_51 : i<3264
        · by_cases he47_49 : i<3136
          · by_cases he47_48 : i<3072
            · have h := outPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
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
      · by_cases he55_59 : i<3776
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1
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
