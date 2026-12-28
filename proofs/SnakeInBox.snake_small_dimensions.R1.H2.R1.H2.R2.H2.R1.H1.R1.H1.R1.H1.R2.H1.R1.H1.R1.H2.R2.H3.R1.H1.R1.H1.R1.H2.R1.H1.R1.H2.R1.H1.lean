import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x34c0d203440d0033c0ce032c0c803140c002dc0b602d40a702980a2028409a02540930248091024008e023408b0228089021807101c006f01b406c019c062017c05d017005b0154054014c04b012804901200470118045011004300f403c00ec02c00ac024006c01a00640180058014 else 0x5c016f05b816c05ac16a0590162058415f0578157054414d053014b0514144050c142050414004fc13e04f413b04e413804dc13404c413004bc12e04b412c049c12504901230488121047c10d043010b042810904201060414103040810103a80dd03700da03640d8035c0d603540d4) else (if page < 3 then 0x84420e082c208081420208041ff07f81fc07ec1fa07e41f807dc1f607d41f407cc1f207c41f007bc1ee07b41ec07ac1ea07a41e507901e307881e0075c1d2073c1cb07281c907201c707181c407081bf06f81ab068c1a00664198065c19506501930648191063818c062c1830608176 else 0xb4c2d20b442d00b3c2ce0ad82b40acc2b10abc2ad0ab02ab0aa82a90aa02a70a982a40a882a10a8029f0a7829d0a5c2950a502920a4028209e026d09a8268099c2660994264098c2620984260097425c09682590960253094824e092023a08e423808d823208c0225088021d0864215)) else (if page < 6 then (if page < 5 then 0xec03af0eac3aa0ea439e0e743990e5038b0e283890e203870e183780dd83750dd03710dc036e0db436c0dac3690d943610d783510d3c34e0d0833e0cf43330cc83310ca43280c9c3260c943240c603160c503130c183050c0c3010c002fe0bf42fb0be82f70b7c2db0b5c2d60b542d4 else 0x113c44c11284481118445110c442110043e10ec43a10e443810dc43610d443410cc43210b442c10ac41e107041b1060416103440c102c40a10244080ff03fb0fe43f80fdc3f60fd43f40fc83f10fc03eb0f8c3e00f583d50f403cb0f243c80f1c3c60f143c10ee03b70ed83b30ec83b1) else (if page < 7 then 0x143050b1428509141c5061414504140c4f913c04ee13b44ec13ac4ea13a44e813904e213804de13344cc13284c913044c012f84bd12ec4ba12e44b812dc4b512d04b312c84b012bc4ae12b04ab12884a0126048e1234489122048311f847d11f047b11e447811d8474116c4541148451 else (if page < 8 then 0x17b45eb17a05e716d85b516d05b316c85b116b85ad16ac5aa16a45a8168059816505931644590163c58e1614581160057a15e457715d856d15b056b15a85521544550153c54e153454c1528546150053e14f053a14e0521148051e147451c146c518145c5161454513144850f143850d else 0x1aa86a81a9c6a41a7c69d1a686991a606961a546941a4c6921a446891a1c6861a146841a0c67c19dc67519cc66f199c6651990662197865c1968659195865519506531948651193864d193064b192063218c463018bc62e18ac62918a062618905f717d85f517d05f317c85f117bc5ee)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x1d3c7351ca87291ca07271c987251c907211c8071f1c7871b1c607161c547141c4c7121c4470c1c2c70a1c247081c047001bfc6f21bc46f01bbc6ee1bb46e81b986e51b906e01b6c6d71b546d41b486cd1b306cb1b286c51b0c6c11af86bb1ae46b61ad46b41acc6b21ac46ae1ab06ab else 0x1fb47ec1fac7ea1f947e31f847dc1f6c7d81f5c7d61f547d41f4c7d21f407cc1f2c7ca1f247c81f1c7c61f147c41f0c7be1ef07ba1eb47a61e787971e587951e507931e447901e3c78e1e2c78a1e247881e107831e087801dfc77e1df07791dc47641d8c7621d847601d7c75c1d5c752) else (if page < 12 then 0x225c894224488f223088b222888922208852210883220888121c487021bc860217c8502120847211884520e483820dc83620d483420ac82a20a4828209c8262094824208c8222084820207c81d206881720588142044810203880d202c80a20107fe1fe47f81fcc7f21fc47f01fbc7ee else (if page < 13 then 0x25b496b259095d257095b2568959255c9562554954254c951253c94e2534941250093d24e092f24b892d24b092b24a891e247091b2468919246091624509132448909242090023f88fa23e48f823d08f123b08eb23948e4238c8e223808db23688be22f48bc22ec8b922d88aa22a4899 else 0x2830a0a2824a0728189fc27e89f327c89ef27b89ed27b09eb279c9e2277c9dd276c9d927609d727589d527509d0273c9cd27149c026fc9be26f49b926e09b626d49b026b89ad26b09ab26a89a926a09a0267c99e267499c266c99a26609962654994264c97d25f097725cc97225c096f))) else (if page < 16 then (if page < 15 then 0x2a0ca812a00a7f29f8a7c29e4a7829dca7429cca7229c4a7029bca6e29b0a6b29a8a6929a0a672990a632988a602970a5b2968a58294ca4e2918a45290ca422904a4028f4a3c28eca3a28e0a3728d0a3328c8a3128c0a2f28b8a2b28a4a282894a222878a152848a112840a0f2838a0d else 0x507541c506d41a5065418505d4165055414504d411504140e502d40a5025408501d40650154044ff93fd4ff13fa4fe53f84fdd3f64fd53f44fcd3f24fc53f04fbcc673194c63317cc5d3164c4730d4c223034bf72f0cb932dc4b4f2a9ca8f2a38a8d2a30a8b2a28a892a1ca862a14a84) else (if page < 17 then 0x53394cd53314bd52f14bb52e94b952e14b752c94b152c14af529d4a6525d49652514925245490523d48d523148b5229489520d48051bd46e51b14695195464518d460517d45e5175456513544c512d44a50fd43d50ed43850d943550d143050bd42e50b542c50ad42a50a5428509d41e else (if page < 18 then 0x57515cc572d5c957095c056ed5af56ad5a756995a3568159b5661594564d58b5629582560556955a1562558155b5569556553954054e153454c552f54b552c54a5528548951b54695195459510540d50253f54fc53ed4fa53e54f853dd4f653d54ef53a94e453794d353494d153414cf else 0x5b616cb5b216c45b056bf5af96a95a6168e5a256855a1168159f967559c567059b166b59a9669597965a594564f593564c591d64158f163958d163158a961c5869612584560e581d605581160358015fe57f55fa57dd5f657d55f057bd5ee57b55ec57ad5ea57a55e8579d5e457755d9))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then 0x608181f6065817604d812602980860098005ff97fc5fed7f85fdd7f55fd17f35fad7e65f617c25efd7be5ea17955e3578c5e1d7835e0577a5de57785dc97685d797565d3d74d5d1d7415cf173b5cbd72e5ca57285c797195c4170f5bf56f85bd96f05bb56ec5ba96e95ba16e75b8d6e1 else 0x64e993964e193464c59306491911642d909642190463dd8e963818c263058be62dd8b362b18ab627d89962618926235885620587f61f187b61e587661d587161b586c61a9868618986161698546149850612d84a6125848610984160fd83d60e583460cd83260c182f60a18256091823) else (if page < 22 then 0x69e9a7169c1a6d697da5e6945a3f68e1a3668ada276899a236885a206879a1b6869a176859a14684da126835a0b67f59f167a19e667959dc67499cf67299c9671d9bc66e59b666d59b166b99a266859a0667999c666999366499876619983660597365ad96665699586519945650593e else 0x6ea1b9c6e6db9a6e21b856e11b806df1b7b6de5b776dd5b6e6dadb696d49b516d31b416cf9b3d6ce1b366cb5b296c9db256c8db186c45b0b6c15b046c0db016be9af76bd9af56bb5ae66b89ae06b7dade6b71ad06b35acb6af5aad6aadaa16a65a966a4da916a39a8d6a31a8669f9a7c)) else (if page < 25 then (if page < 24 then 0x73ddcf273b5ce2737dcde7375cdc735dcd57335ccc7325cc87305cb272bdcab7275c9b723dc8d722dc8471f9c7571d1c7171c1c6d718dc617179c58715dc557151c4f7111c4370f9c3070bdc28706dc0d7029c026fedbf96fd9bf06f8dbd66f31bca6f25bc46f09bc16ee5bb46ecdbb1 else 0x79b9e6d79a9e697981e5c7961e557951e527945e4778d9e2e78ade297871e177815dfe77f1dea7795dd07735dc97715dc276fddbe76e9db976d1db27691da17681d9f7679d9d763dd8d7631d8a7621d867615d827605d7b75e5d757585d4174f1d327499d257485d1c744dd0c7429d04) else (if page < 26 then 0x7d21f457cd9f337cb9f2c7cadf287c61f147c41f0e7c11eff7bf9efa7be5ef87bddef57bcdef27bbdeed7bb1eeb7ba5ee07b7dede7b75ed97b5ded57b51ed37b41ec87b1dec67b15ec37b09ec17b01ebf7af9ebd7ad1eb07aa9ea27a81e9e7a75e9b7a51e937a45e8f7a25e7b79c9e6f else (if page < 27 then 0x821e08681e607881ce07281c206681820598156051814204e8136045811204280ea03880a2026808e0218062017805a0118009ffd7fe5ff47fcdff27fa9fe47f85fd77f0dfbd7eedfb97ee1fb77ed5fb07ea1fa17e81f9e7e65f987e31f897e21f747d9df627d69f567d4df507d35f49 else 0x855614584ee13584d213384c212d84ae128849e124845a1158452113844a111843610083fe0fe83e20f583ce0eb83920e283760dc835e0d483420ce83220c7831a0c282fa0bd82e20b482c20ad82b20ab829e0a5828a0a08266098825e0968252093824a091824208f823a08c822e089)))) else (if page < 33 then (if page < 30 then (if page < 29 then 0x8ae62a18a6e2978a4e2918a4228c898e250891623e88f223488be22e889221e881e1fc87ca1f187c21ec879e1de87761dc87321c286f21ba86e21b486c61ae869e1a6864a190863218b862a188861e1868612181860217f85fa17385be164858e162858615e857615c856a1598562157 else 0x918245b915e454914e452914644f913a44c90fe43790ca43090ae42a90a64259092421906a418905e413904240590023f88fd63e88f9a3e08f7a3db8f623d48f2a39e8e723958e0a37f8dbe36a8d6e3408cae31f8c262fc8be22ee8ba62e88b9e2e68b922e28b822d58b4a2d18b2a2c6) else (if page < 31 then 0x934a4d1933a4cb932a4c7931a4c593024bf92fa4bc92ee4b692d64b492ce4b292c64b092be4ae92b64ac92ae4aa92a64a8929e4a6928e4a2928249f927a49b92624969246490923e48e923648a922648291fe47e91ee47a91e247791da47591d246e91b646c91ae46a919a465918e461 else (if page < 32 then 0x969259d9672596964e58e962e584960a57695c256a959a561957a55c956e5599562556955654e953654c950653d94ee53a94e653894d653194ba52d94ae529949a521947251a9462516944e511944250f942e508941e4fc93da4f193b24ea939e4e393864dd93724da93664d8935a4d5 else 0x9aee6ad9aae6a69a726919a266879a0667a99ae669997e65c9962656991e644990e63398c663098be62a988a621987e6189856613984a605980660097fa5fa97e25f797ce5f297aa5e5977e5de97725db97625d397425ce97365cb97125be96e65b696d65ad96b25ab96aa5a9969a5a5))) else (if page < 35 then (if page < 34 then 0x9f567c79f1a7c59f0e7c29efe7be9ef27b89ed67b39ea67a39e627949e467869e0e7819df677b9dde7769dbe76c9d9e7659d8a75f9d627569d5674e9d2e7479d127419cfa7379cd67329c8a7219c7e71e9c4670c9c1e7049c0e7029be66f39bca6ea9ba26e39b866dc9b5e6cf9b2a6bd else 0xa1de876a1d6873a1c686fa1ba86da1aa867a196864a18e862a186860a17a85ca16a856a15284da132845a10e840a0f683aa0e6838a0de836a0c6830a0be82ea0b682ca0ae82aa0a6827a09a825a092823a08a821a07681ba05a815a05280fa036809a0128009fde7f39faa7e79f6e7d7) else (if page < 36 then 0xa426908a41a8fba3e68f7a3d68efa3ba8eaa3a68e8a39a8e5a38a8e0a3728daa35a8d4a3468cea3228c5a3128c3a3028bda2ee8baa2d68b4a2ce8b2a2be8aea2b68aba2a68a8a2928a3a27e89ea27689ca252893a24a891a24288ea23688ba226888a21e885a20a87fa1fa87da1ee879 else (if page < 37 then 0xa5ae96aa5a6968a59a965a592962a586960a57e95ea57295ba56a959a562957a55a955a54a950a53e94ea53694ca52e94aa51a945a512943a50a940a4fe93ea4f693ba4ea938a4de936a4d2932a4c292ba4a6928a49a924a48a921a48291ea472919a462917a44e911a44290fa43290b else 0xa742970))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2370 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 2, refAt (2368+i.val)<10705 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2370) : refAt i<10705 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5651, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2370) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5651, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 107179163277403397 333522638401381306 133772127598609441 330240522903430038) (.w4 330848802032002274 138700134232433801 331092507166442458 160626703564612846)) (.seq (.w4 138847576348501254 24990999628031062 213024233951022 332215035420943530) (.w4 332777976733044494 333206155144797062 330804203191706879 68338210650261366))) (.seq (.seq (.w4 107181752960492798 332215035606672314 152604778582973318 324052750727452462) (.w4 174868685171006806 109433522891849730 131807356128661346 37229130885828454)) (.seq (.w4 133778106108421306 141380627620504470 13168930351419310 212298121151126) (.w4 134766249133417642 332778015339914478 233455874703691586 174308037417705477)))) (.seq (.seq (.seq (.w4 174871623074779402 247913108179199190 41877886727983026 331370421453262638) (.w4 25128765182775098 134062239756390238 5991318445302714 212298107650422)) (.seq (.w4 332215035606672554 278001880707570566 148975674812892326 170366331113380506) (.w4 65233829678353534 330665033211520202 147003581658630038 134757298442539086))) (.seq (.seq (.w4 330807651896069190 332215035608239806 211507833668694 134062432848651434) (.w4 331092507239326650 277999045845656814 239891221501386030 326867032347316294)) (.seq (.w4 137440235519934634 332777843748709602 175289467555191459 132082667546018306) (.seq (.w4 327295021540999683 18085899012476626 160097850300245250 146582266927588602) (.w4 37788198291181274 330807651896069790 332215035608239806 211507833668694)))))) (.seq (.seq (.seq (.seq (.w4 134062432848651434 331092507239326650 137538046107133166 133212600565565958) (.w4 37515935916558866 331369983430821698 68338141705603174 239891273073234674)) (.seq (.w4 332777843825905466 332215035608108790 23293207557907650 146728909751386486) (.w4 146864042444132418 134062239571054678 247919060928111546 165581376839001259))) (.seq (.seq (.w4 79167644071827822 149681948936177682 146864042443477066 123077155446952022) (.w4 65945497013127138 229025062788206666 73261501442493822 78745053623683646)) (.seq (.w4 104500778473294726 137575097801183514 259731981828165474 146582558877224766) (.seq (.w4 320534158909313102 131951370694365470 136868334978535262 36986340957815014) (.w4 119138984920552245 65374562745255906 107457081778964502 214559000849123826))))) (.seq (.seq (.seq (.w4 65374567040224574 137015420409416842 117033312720854534 63967157829308262) (.w4 107457099195551866 138278750874570590 199819614984929734 255375961645846373)) (.seq (.w4 14566757521624890 15977924860912570 112492232090789034 110554900082527802) (.w4 146301088181585814 117029789817212998 154044007994563622 104079012736601522))) (.seq (.seq (.w4 113084566966961998 148412214913600650 326872637291565190 138698738376153063) (.w4 215263587149745218 183596239257014070 138563850631449614 136586220113694554)) (.seq (.w4 138418599312559782 36914504400706438 252563307804299582 107457099195551866) (.seq (.w4 136871272911802206 252596173118177510 259738733572067133 326872637446492282) (.w4 330240763513867942 90574273108482950 137718008521361214 30192930857488198))))))) (.seq (.seq (.seq (.seq (.seq (.w4 327148481456964466 146301088186566550 107457099195551814 136871272911802206) (.w4 327187041946501350 14429812483234825 37373729649534034 138425398236745434)) (.seq (.w4 278562601449233286 247913271247178826 330244543262041018 112240154965877843) (.w4 282956343268543814 145596301226086286 163893025034408570 117033205232375902))) (.seq (.seq (.w4 152915840345116522 173468349801242538 261986960024470070 38922615266936002) (.w4 211121277043346 37648431369093122 134062239582982210 138138154951839666)) (.seq (.w4 131388523643348042 321803832838261742 213116744428754478 137853420270718578) (.w4 149538153665861550 90849229300111574 321800796304379978 137012018813281354)))) (.seq (.seq (.seq (.w4 329861054225252662 67206383412255461 74382011157646374 147004784397715270) (.w4 10911336622526118 332326460939510954 321799546394577382 14429778012213046)) (.seq (.w4 247919164185841498 193731979770235367 65797174642543134 146580368376792906) (.w4 149821564613008262 247913614924388566 125333483032052911 172902513554821278))) (.seq (.seq (.w4 208932637811740990 119137760742149306 103936634518964030 146438643073485722) (.w4 154182460557692990 330244543262041018 247913284196175710 201047318453981227)) (.seq (.w4 154041920640063442 119136833053071154 65515304492403358 145595704189717006) (.seq (.w4 137578933208156206 34692841030094694 136869292715219686 138275022557744954) (.w4 133489840692602014 146722879769746646 146582558877487170 131951370532884558)))))) (.seq (.seq (.seq (.seq (.w4 247913309938328746 14429777080984506 329827935553657058 107463150730945310) (.w4 326872637286193370 129558992315262111 313213369918885122 247913310145810086)) (.seq (.w4 332109817493922746 119137468770095385 90848825490736970 170790854401500371) (.w4 65798411608328382 42154058283026246 263400352090885158 146582580352061254))) (.seq (.seq (.w4 331649980910997582 321800293948001950 14429812500014154 247919163891715890) (.w4 217659109435942099 119141780919489846 154182391837951970 68471491875900398)) (.seq (.w4 37789873216460087 138698399109813542 147004784399423402 242289651588211606) (.seq (.w4 326872637270860486 330240956788707450 94651996730661766 165584284412873114) (.w4 111959985620718446 146441357704628262 146864042443477118 107457777634578518))))) (.seq (.seq (.seq (.w4 79026189295619330 120966673788766526 131950954074408766 148417656831938370) (.w4 14007556960489306 235813227452114090 71427722280372166 119700873927657290)) (.seq (.w4 223706784102945526 65515334593483034 107457081834149174 79026189295621678) (.w4 138424874012969390 136871736772993978 138284716413747598 163892999532904858))) (.seq (.seq (.w4 219645783808902 141234375304487310 244395701686280591 302234896680952522) (.w4 130397253821468518 136877341530196438 148548859206242138 147145526010384446)) (.seq (.w4 134062239571054726 330244543086268702 79026189399165934 313072533676427826) (.seq (.w4 329822833308148666 247913309990883138 269024916933354655 146864055499296570) (.w4 148412683088107738 247913310142669754 15139371151565983 158957962))))))))
def a0 : List (Nat × Nat) := [(178,82211125044759003972902926),(128,1287488471121819570867697426438),(2346,109961028313120),(262,435600978410912258835908257074686934327343),(2324,5172603779119710992908620264906782),(2361,1022600135046068853937628405812),(299,136624704096129659234836532),(1164,60451714976572652325830703),(2147,53340425426902138786718397411277389884),(2343,60452083920479470867718192),(1212,589319910414817561514076282909)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 117174024470597429 330250337021136706 327817797545693022 330244543066736542) (.w4 321803832838130662 133213953468834975 146728055087502030 134062239571054678)) (.seq (.w4 138847507452732346 34552338819160966 223706809892409042 104080571825721190) (.w4 136589711857224210 75512498003969854 131951370532882534 138277956134833126))) (.seq (.seq (.w4 136726906004111806 321803833016914482 243126568942084887 95634759143199094) (.w4 148973403886520386 326867345891722414 34555127475277478 33429360437172966)) (.seq (.w4 172580366455082854 146725821736749670 247913262730383422 279014645688732263) (.w4 93664211051815470 91129570330218870 74383398519508326 104640321960741766)))) (.seq (.seq (.seq (.w4 137571915019127706 133490566446652134 326867345884778562 14851986186374822) (.w4 136726948954835942 138701019174216874 135320938699529094 251155924303810286)) (.seq (.w4 65515304431717690 135181538085773678 146582563322269978 141234384002814074) (.w4 36947655893651254 138277853233876802 137854163121799614 138556987274500334))) (.seq (.seq (.w4 326867032497128486 33429236149325538 136871693641786134 136726906004111794) (.w4 138706615524463154 90679772526612330 214564001292160518 138556987274502934)) (.seq (.w4 136867660672213994 110553521303257522 14289040528314202 37369868652449582) (.seq (.w4 138138077640335758 321800358311699530 163889825369105302 72694325174245615) (.w4 65656033563969386 90848825514198854 316030597939139314 326869669447012194)))))) (.seq (.seq (.seq (.seq (.w4 137008411046776486 136726948954833318 33432719198463146 130403154078962226) (.w4 224550861030494050 33434376961461962 134062239571054438 14851986476568406)) (.seq (.w4 138418590429286194 137149161419902022 330245518042530198 224589412757218234) (.w4 89864526533431793 65374567172212798 251149486196590406 133774953480922210))) (.seq (.seq (.w4 14851986295039050 321800487032785894 15692666018538654 138425398090862382) (.w4 63690565148580742 247913056564350826 119281569202210579 112943829478607758)) (.seq (.w4 58900482691271810 220295371621822 37366952097284098 134478898578916194) (.seq (.w4 137858917677601886 166990830380191562 33427097077749982 146864055313305446) (.w4 134062239571054714 326867032347185074 107172063514005158 137439977950481478))))) (.seq (.seq (.seq (.w4 15692666018538654 138425398090862382 63970395152817030 183461317031563110) (.w4 149678890942925950 208934196833748798 155588860456150218 138277853029666418)) (.seq (.w4 15696411230015282 136726923069555122 146301088187748914 326872637378859078) (.w4 60416569747246758 58618549027145406 137157691147494602 14286133043859254))) (.seq (.seq (.w4 155589427590398374 138698386119402426 247919060928107058 104085072965835415) (.w4 72695115421911570 169385265992896326 133775512006231078 138143665388331926)) (.seq (.w4 64256741697856586 131524184588357482 104359628646031559 74522778625443662) (.seq (.w4 137015338762703222 133489840597304278 138704102788374726 138847610526180426) (.w4 328981271785347974 42155424017354002 104360449030426906 74522778625443662))))))) (.seq (.seq (.seq (.seq (.seq (.w4 10911336600111150 148412167700680402 131951370538261382 321800985272198314) (.w4 244393489778117607 152637943244719682 278313286079160150 49330398832952954)) (.seq (.w4 774762744317126 37929914900480014 138138150560269358 135469910805652554) (.w4 137293433682465066 134056540323386282 138839493044151226 117692887730426418))) (.seq (.seq (.w4 104078969817337994 72693135441987398 38073556021615394 148410952253247294) (.w4 154182009748131546 135610648294007882 321801015354789642 131524184486774562)) (.seq (.w4 107214347468604682 74100355832552353 208934810945522402 14848241088270138) (.w4 187114590414507822 146582558876960010 155313896663753802 138565877873447210)))) (.seq (.seq (.seq (.w4 187114722484788102 37369125597025354 137155058589828926 14566757401562934) (.w4 146301088158650162 320533712233893958 131951370523315938 155590011543037098)) (.seq (.w4 247913322782991290 14570510221546034 108582397630024742 131948961092275818) (.w4 321800985290679466 302234895657438966 8096586858833098 320533712109240718))) (.seq (.seq (.w4 326867032515350242 247913322782991530 31036804856779314 165302100913360710) (.w4 154044007994167458 65516069032758550 229052480716736322 147145526010515146)) (.seq (.w4 131951370538258554 321801015354795178 37334217125990194 42123152799375758) (.seq (.w4 72694767553153934 34555251809130862 108582569528856274 239469009004859186) (.w4 146722102402289510 138137936075624526 135610648294007882 138839493214802246)))))) (.seq (.seq (.seq (.seq (.w4 138664882246065030 73677361598628822 146722905397076766 131951370625552466) (.w4 109425644832531626 187150161370484382 146301088253415225 21153116816871494)) (.seq (.w4 315468893421897410 97887120436855666 242283793172988786 187114491593034434) (.w4 326867032514173858 247913267196137126 138560122781080483 248898480888945442))) (.seq (.seq (.w4 136730646992064318 270427519826988854 148975676157794966 71146401761923354) (.w4 65234091532422030 112521617013541766 107175035609091218 154182009748131962)) (.seq (.w4 330244543262035798 155590011543031566 247913322782991290 54967593923220018) (.seq (.w4 14434305025179650 64249934180581806 141093423331086186 247919060928106414) (.w4 155307952458769578 137820457462993222 253688511862740478 55102959381446662))))) (.seq (.seq (.seq (.w4 52434281713305114 83389876211488338 279999228217329526 239471676232763494) (.w4 14429773834424122 146441576453177790 141374898307797062 131951370523316142)) (.seq (.w4 135464834157716650 137433737379123518 247918906280447246 170081360209156323) (.w4 285064278767770902 633333751547258 54959683618799618 136172927087644378))) (.seq (.seq (.w4 261983442513757606 71925950259110 189929413327917002 64811204724726346) (.w4 65235259907182438 320533815397917898 138138154952101602 163892943698333350)) (.seq (.w4 155590011543031562 307870821471686466 146447177176255750 224128562941464646) (.seq (.w4 327574498463551134 285099673603874726 153197422569128285 140809371342143498) (.w4 11510938 0 0 0))))))))
def a1 : List (Nat × Nat) := [(2343,72845160117628247426728001),(665,8276193728570055043164962043330584),(1524,9756472917503129825457353646473328),(1164,900800747095466032),(2097,42207045726945894694096663209467936816),(1736,2832394747515362758878457129419175465991995440),(1329,124528694486221383017930899),(1701,162608713993344247309385758),(220,1918038330423033212315441775597318036770856972),(1768,4594297914041226584251071992510902933922324508),(761,9372022459716422082608),(1592,8818552583510724976688),(394,33707308908377513253386048009016341143075858644996),(2354,72240697126749536973619230),(2025,1272635609535038389208844713988),(87,17828820301351498809343041851247280895816845127809523882483718)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 156017502529716573 98033690607193762 162488824152788838 141098143464103338) (.w4 146582563144802862 330240952492300514 23292060811329582 141377505298420050)) (.seq (.w4 107175185955759306 138138154973073162 320539450296837194 34560920096185222) (.w4 104359628847776942 74663241236023270 67205103626160198 96802285880026186))) (.seq (.seq (.w4 64812566404209381 9926268697386814 152915664239006330 19919674061424038) (.w4 39479857063331254 51159896200642946 23292778024992786 141093423276560722)) (.seq (.w4 117308860658946610 14007556960358190 71517667533994 137440270083891110) (.w4 135469653084540174 326867032347316142 242247394648595334 138135822927465150)))) (.seq (.seq (.seq (.w4 328666208205481034 137861357192284866 281835468396106654 40322800142451810) (.w4 23292778024992786 152497764040384342 141093582087590122 117314091929113138)) (.seq (.w4 136733309809135682 330240943902491030 285063784846918702 117590365865056350) (.w4 141234203770293222 247919060928106418 54960979819864982 219488812546465110))) (.seq (.seq (.w4 141234384157746378 137434291589418838 247918906280447246 172479961858221259) (.w4 37375486289971026 203018055408491522 70722655992876158 239469009124788030)) (.seq (.w4 14848137895022394 224134562833957258 155308536566582246 134062239571054658) (.seq (.w4 247919060928111546 107211783551651494 14851990775074605 330248082023580078) (.w4 54962948002578827 51443913533235346 53841300119160274 320533867008429890)))))) (.seq (.seq (.seq (.seq (.w4 141234375568985826 107172020564463374 41598005964639990 247919060928107058) (.w4 65234997829468615 110700018437525642 146582558876959174 330244543262036090)) (.seq (.w4 137150767708710070 108685014234635142 71989426589599754 72553497665144766) (.w4 15978418849515326 68332163042185010 148552888009172150 148412163405582398))) (.seq (.seq (.w4 330244543262041018 247913271283351946 71989246236599479 146864033853938030) (.w4 72552200555138866 251011428731357019 74100355707505766 146723554121549630)) (.seq (.w4 146582558877487170 15274198760105034 136726948954836038 321803832837088426) (.w4 251011428731358311 74102773848805450 257762549257439110 34552004778465170)))) (.seq (.seq (.seq (.w4 73403527465475350 141374898307796622 68613719647784878 103941462085280870) (.w4 137152056257745058 138558043812209594 15274194403920910 109427629935103726)) (.seq (.w4 13866823876542918 136726948954835942 138138846617740470 1166284641477706) (.w4 175578651918270470 141093646614855734 169381764764894374 77762565447054))) (.seq (.seq (.w4 177127056444301278 319971878980226770 134478009589761482 108583200722059718) (.w4 147002567949094634 141234160819441370 163890083070152462 15274194646667094)) (.seq (.w4 327850073048289114 107175623927336038 330250607578775998 170405479910805306) (.seq (.w4 160375519844180277 72045985339978 278739291116347222 135604880161444074) (.w4 278767371405558950 138558920001922025 160375502742425450 212259482571702))))))) (.seq (.seq (.seq (.seq (.seq (.w4 261991761664745322 64811204971011826 320533733672423270 137012083246305202) (.w4 326867032368284838 138277956020145970 111685202200170306 15695500692095370)) (.seq (.w4 137158760850984750 285037105778992058 175262547811173878 71990538990064302) (.w4 146728592087125642 247913262719897678 133209564143850159 175298357961494370))) (.seq (.seq (.w4 175574249680211594 212307635865978294 146864046846181430 138275048440530086) (.w4 278738260117882902 57633678667222838 137439346461573286 111685202258495390)) (.seq (.w4 107175624042152330 330250607578775998 138138159246938674 321800358311699530) (.w4 331226818085364630 190075107105121086 160372036704994806 1060412590985190)))) (.seq (.seq (.seq (.w4 41873541111287890 138277956020145970 90851247852030050 104220811108358358) (.w4 137016451330541382 5842282986541178 68613719889215490 13866050964885138)) (.seq (.w4 15695500692098874 163898883638497070 326867032347316142 320539450296834950) (.w4 138706611050947687 278740600874403642 15270496504188006 247913271491497774))) (.seq (.seq (.w4 107172020589503658 69458943582315703 73821513551122570 104078596111009826) (.w4 65374567039961150 108582410492644498 138559426789579570 64811599939309414)) (.seq (.w4 146864055328769826 163892832026038394 136870478056066870 14429812461732238) (.seq (.w4 330663164957369274 248861025741513898 65374829004918482 236652966549983038) (.w4 131945881563112442 107172020564464178 138277857234718514 14289027928490394)))))) (.seq (.seq (.seq (.seq (.w4 64254229326668982 190488196951090171 93802676430767154 255096814567362250) (.w4 137011971744272090 14429812461601162 14007556960358190 64254229326668982)) (.seq (.w4 91415253410355942 137291432311592046 137715830777648054 133218141047821706) (.w4 138843573415516962 149397416002261314 223705654491943050 112803598850134298))) (.seq (.seq (.w4 98449049348671458 65515304492927506 72833877232518978 133493508644472850) (.w4 146721080259577906 147145517420843074 133775524748136570 137011971570606998)) (.seq (.w4 321799542136832394 108580932932013870 14007556960489306 138698386367128758) (.w4 138138846439220218 177510971731027018 137575131884757390 111960861814623834)))) (.seq (.seq (.seq (.w4 72694351094424782 138702608081553218 138137936075629562 13866823876551754) (.w4 136736290479868902 138559370912924054 14007556960489306 324090817202693302)) (.seq (.w4 138847593519583041 261987793377238858 60736766819239606 211121286481274) (.w4 37648431369093122 93805734351541174 255096814578241342 65375748127002906))) (.seq (.seq (.w4 74100553275475774 321806049050691654 131945705464205234 14007556960358190) (.w4 52147343405942562 137017834178023270 14429812461601162 138138846617740470)) (.seq (.w4 112070011035788362 110412504670215262 281831057542685850 60454746481565562) (.seq (.w4 49330343207568930 70375187088018 141371955991872566 107316361534312362) (.w4 64247099500733370 14007557076093966 109427629935103726 283551277845783546))))))))
def a2 : List (Nat × Nat) := [(1108,1851384825946942267137389384586989840856164649057210425350),(761,1076470271969861680),(98,1071966672342491165),(470,163212955542222677382135832),(113,1337041740875281745831068303388),(2139,699649460080151819212631360636446069342212),(2349,900800743941210142),(456,900800748236316720),(2302,8117468193179835047984),(1812,15237911405631721971760),(2014,16121056360611525524394075399962636898227635587417946185801759)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 14429812461608825 138138846617740470 54790720858563658 50456066911441370) (.w4 137439346511642626 192746014122380946 163613250929364842 149397416095978058)) (.seq (.w4 123361109593493642 90708487471696850 73115120273917774 133215022855292950) (.w4 148412171995779146 141234383984075670 321799542163312294 108580932932013870))) (.seq (.seq (.w4 52143666912366434 137017834178023270 14429812461601162 138138846617740470) (.w4 37333933658154058 64256445346815866 67209543503285262 108583046074929526)) (.seq (.w4 324051406404394066 107172020564463270 14289027642232666 324090817202693302) (.w4 65797960609236141 157276417491797834 34692845519701878 13866823876551754)))) (.seq (.seq (.seq (.w4 330663164957363174 34731049259050154 189370994391713305 84798530897514162) (.w4 242281637356969146 154038467487138770 104359628835721066 65517237246691302)) (.seq (.w4 74387242342483790 109429107424692298 148411755279486822 138138154945291158) (.w4 137012946526217290 14007557046862218 321796707487386602 330250607464746798))) (.seq (.seq (.w4 34736864473717638 290557447719296853 42996808136859566 37370040178638850) (.w4 72694351091800882 141234375567806170 163892832026038102 14006650721865526)) (.seq (.w4 321796707487386602 330250607464746798 34701680101628806 198092973681446019) (.seq (.w4 211121284646434 31182980875093046 131101168861906386 73819799882373862) (.w4 65374829004921822 147004784192457858 131951370523321238 107172020564464178)))))) (.seq (.seq (.seq (.seq (.w4 330250607464877914 34701680101628806 137855421714566119 329687636309905218) (.w4 261987793375661826 32441496712578594 70375187088018 146438505572664374)) (.seq (.w4 141380627794169926 163898780379975598 136024743161433946 136729740683976902) (.w4 330663156367557014 324049125878473898 104085072965836999 72695115421911570))) (.seq (.seq (.w4 169385265992896326 107175830347785010 136869168379921370 330663164843069230) (.w4 320533712326561914 320574892364997706 148834423105195341 242289144782294351)) (.seq (.w4 24559466983919426 131951370694365306 330250298218975022 278175038470462342) (.w4 65515467866447034 134056986844924818 14007557070726218 321796707487386602)))) (.seq (.seq (.seq (.w4 137299201683820334 330248769333035730 103796076510288774 68474000256470346) (.w4 24137267507433310 138277857234718514 5563303650460058 137008720283378582)) (.seq (.w4 242709364561223174 111396348589544183 183315571678316542 82123565075995614) (.w4 74241569973937386 65796766584473978 71285696139167554 242281637291558878))) (.seq (.seq (.w4 65942920104317686 136870482361782078 270427511352790838 146582563172188570) (.w4 326872637286191182 5563303474433702 14468342820971414 70023276455069657)) (.seq (.w4 146301088158780486 70829515849011270 67211722089891650 110553516922572598) (.seq (.w4 68332103021044810 5563303364202298 321803833016918934 67205425912253511) (.w4 14566804766265178 321799640882679602 320529799507807934 247909526099797162))))))) (.seq (.seq (.seq (.seq (.seq (.w4 137008406930033735 26107579459506014 137158464497844922 136973511318241690) (.w4 134756607059763978 138418599312169178 242280322814644034 137149432001924166)) (.seq (.w4 320529799507804570 148417502217839786 199364205636066182 130538883730737114) (.w4 15414932120734318 138279111656541998 65234967714012114 312791161814190178))) (.seq (.seq (.w4 247918906309152418 242254378103803982 15411547523847158 321803914442510162) (.w4 222296998837328774 197814921593164074 102388771310344138 280564415817651222)) (.seq (.w4 154044574913204362 167554480448676562 326867041113149230 66359884062197970) (.w4 83389876082772846 65374554119538750 158824564224231534 312791161759011102)))) (.seq (.seq (.seq (.w4 147004775637257914 147145526010384446 250587317950550138 131804684607497146) (.w4 71117695329701534 231585811429918538 252839070616721758 137997245556916918)) (.seq (.w4 165692991258960826 107595813748803558 231585596594916590 247918906309155166) (.w4 83109612296770151 115056691582275014 65374571292985666 137856868960112958))) (.seq (.seq (.w4 138698957356601194 276766522387011302 146723326592488994 146582627596963906) (.w4 137997649398796366 165722415006163898 166672157772285846 119558800751270190)) (.seq (.w4 65374571299015566 147002469169563610 321800478478110798 109669858648595334) (.seq (.w4 101262871412284882 200346160563555118 76214446164609798 124345421476727002) (.w4 65375730948574262 278593489705700426 146301105375351426 148693685627195462)))))) (.seq (.seq (.seq (.seq (.w4 321800478573269126 131663942716431238 149678882407780490 133073640239894690) (.w4 101685917179644162 130256529270838126 183875953158326846 65233829516216590)) (.seq (.w4 117029597517121650 149823558386653486 148552905188774038 148412163405582398) (.w4 321800478573269126 138419337862123182 228179156101176198 300126926729321602))) (.seq (.seq (.w4 163755981307973454 65515308797201574 154041306418056090 124064311755088430) (.w4 134057162858761198 146864042444132418 138278793663156346 137434179915553746)) (.seq (.w4 247913309992590054 300405756168015015 111255297621688386 304206080631309614) (.seq (.w4 146441572345122738 250587317958545470 152074606667310010 252981275921456078) (.w4 300161896301006138 137573860629093057 193588643808614822 60587972043281486))))) (.seq (.seq (.seq (.w4 58485344911294922 148412171995645710 250587317950550150 138700812838970298) (.w4 257063053961042822 65375730995235714 195703640254254410 292245631675861782)) (.seq (.w4 90849379592637862 155730787820963654 148552544437609002 148834431705223230) (.w4 131382467916271442 320815599625771982 20058569103576050 131945447789107942))) (.seq (.seq (.w4 330244710759862110 257063053961042822 65375730995235714 195703640254254410) (.w4 148834431689493270 235212285309029362 97186844463926062 69316599750268078)) (.seq (.w4 65375730940184638 146722463116758322 137997645101862994 242287349494255266) (.seq (.w4 138282225332716846 186308816094960594 34130634133414825 133636737319116774) (.w4 124771387743868410 65796770896349862 303537856559646538 0))))))))
def a3 : List (Nat × Nat) := [(851,18447879117171534364819),(2286,13422977089),(2322,4888555943694959908946487977074721),(2346,495228912454475905562151624737),(2277,495227098696802589445103951919),(1177,596747551720567148063122153617),(881,2687521584288274935319489308555281818419601450),(39,8133843001035035884146868941480083),(1979,171377145803463838785079297671633225521751264750321776),(809,2308399383188001710930998313457452466192646186),(1807,7600977402654220247085),(2132,91057006343972387202906394364044533872),(2076,4056900392524206812751887652495393),(1107,190836675108268985992310508747166084841249567805677680),(1323,24960355926653882543527270498862530672233305168366471776280723),(2156,170244500229985910346518973680683151772810527996304014928050061423458571437680242296008238906076104224039414717038622)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 184866411441096773 138838956103373998 154323507368759630 81842055772703902) (.w4 146301152619727030 137997649398796358 131810478520864602 107601560349380254)) (.seq (.w4 113934760275808102 247913309992590054 287317496184480179 63547054118609034) (.w4 138845102270776622 174450527179442870 119143443146150478 148552905189034050))) (.seq (.seq (.w4 137997649396830270 131810478520864602 147289532065582750 254392800709381106) (.w4 247913309992590054 74246745559310475 75648721481697102 105063844612215206)) (.seq (.w4 107602728620197702 20058569103577178 146582627614399206 131663947026862210) (.w4 137439939295907518 167240240342443178 65515897233282878 215825484755046562)))) (.seq (.seq (.seq (.w4 83390138132402458 251710993015310398 146301105375088714 97468358013554758) (.w4 247918906309155558 85082200630397963 146439965922494790 247918906309152838)) (.seq (.w4 103797060114422502 130540301934333258 109148912403942418 149824318512236566) (.w4 146441834423849114 148412163405582462 247918906309155794 134478645217894835))) (.seq (.seq (.w4 103234308754443094 148975332362880838 250587635787833778 138000501209370270) (.w4 251184541845365690 211461402827623441 74246693832429290 97463577810639142)) (.seq (.w4 24277687265857330 320533854101770030 146722884219637570 137997636513763410) (.seq (.w4 247918906414010202 262835429912710822 291824750755127142 53833882476286446) (.w4 130537986980777830 108723908208299658 136593586003445762 113788761221434394)))))) (.seq (.seq (.seq (.seq (.w4 134340385952827778 135181898826975042 251290992503360278 228072644059269182) (.w4 133913784112846526 146582627596963914 250587640082796622 242282560591171234)) (.seq (.w4 136871217077227346 166956299948465030 65241036480384726 138841765168612810) (.w4 146864055312649838 321803914442510162 141234375391907490 257381247543611222))) (.seq (.seq (.w4 51444510806843517 72011850253850 133633292753112938 311524421262185098) (.w4 146864055319338130 137434179849228122 321800478565534418 141234375400951522)) (.seq (.w4 257381247543611222 149818073724553585 154042277122347162 85359831552559202) (.w4 103093352049739582 141378828144020310 136873660742573026 131378619340229642)))) (.seq (.seq (.seq (.w4 146864042444132418 131949042651172986 97464905029193378 247918906309155558) (.w4 167549983555488779 228494379949033542 321800478467232358 93946449456110470)) (.seq (.w4 242286039406414858 321803914442510162 62705162191739782 52285044278105058) (.w4 204847647120756558 64954442132168378 147004784219462674 250587317950550094))) (.seq (.seq (.w4 133915742637859770 204843992102642623 146864055328771238 137434179915550546) (.w4 58762721655102342 32409628911797826 180496814567130870 154320655386710539)) (.seq (.w4 136173306315874442 129692643034731018 18930014817161066 146301152611730410) (.seq (.w4 64388468348227410 250587318120812390 253968440862385082 237924818112778635) (.w4 115619319276051370 74248819841500994 96478565635655750 135603853772525962))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147004784227722174 138000754660282438 247913279896232890 231730410100007871) (.w4 65374554136054426 259318552613554274 146441426205084410 147145526010384466)) (.seq (.w4 247918906309155794 202282869812301474 131105532549466842 65374554350488430) (.w4 138843298326579298 135602169944416642 137853445750983846 141093642139540682))) (.seq (.seq (.w4 136736294803545150 138560260039442870 94085839288340274 137997593549802094) (.w4 131951216009219930 247913280081039006 138667785592311478 102953473662459686)) (.seq (.w4 75507657575703250 138843298349123686 41592233645252994 113931212460328402) (.w4 137997593725568918 131669741032509274 321973106191306562 130956235067555985)))) (.seq (.seq (.seq (.w4 2746582438453122 138141427717181358 250587579951550538 136730513776911290) (.w4 27909869172625202 158404374752727038 71010868069442 57743321788915626)) (.seq (.w4 144613664398837442 133921059702379770 138839480082702210 65234130258168598) (.w4 136726643897737878 30048529678279614 148693638382686274 321803914442510162))) (.seq (.seq (.w4 202320217774296742 247913279791107810 321976340171785146 138143416277475109) (.w4 15414979202585242 229055603217600102 180923030075412326 79450016671796058)) (.seq (.w4 102951631020559382 65374554119538510 75648704311658610 321941207330787978) (.seq (.w4 148552905189035802 148834384460845126 321803914442510162 131663942716169094) (.w4 321976894309993482 22731030713795229 35819483985413870 135886282115321694)))))) (.seq (.seq (.seq (.seq (.w4 91553904562474854 102251306660731826 65797917648685630 75930196458276682) (.w4 137714662610634850 147145526010384466 137434179915550546 201330647581039494)) (.seq (.w4 21463186528735906 32863214996226070 138698734006638874 18939012859891546) (.w4 247913292691211194 223706797095817623 122941147637813530 74242201348410398))) (.seq (.seq (.w4 103232942781695814 129974186590931822 146723068743191258 148834423117123666) (.w4 247918906309155794 201364222499557090 102248089659444077 110693983906891858)) (.seq (.w4 321941233066251866 321800478476669010 202320217774296742 137433466779664922) (.seq (.w4 128143786623605638 99858051978824558 137997589267680330 62456282925441978) (.w4 90708487526876333 97183721939339326 247918906309152582 52425983820994139))))) (.seq (.seq (.seq (.w4 34133073737748318 21041931937190614 141238773315862998 321803914442510162) (.w4 136586310245358470 134337658620517635 136870065811167518 136728748431705934)) (.seq (.w4 147004784265335374 138279111489163390 137996073130204114 138101520054035386) (.w4 102107906135891202 70863543833529370 138843676274132834 321941203033851630))) (.seq (.seq (.w4 132232690881072974 247913280081039014 321976280129670154 102811039612865389) (.w4 321939948904977034 321800478476669010 202314161870543750 58759814998041535)) (.seq (.w4 133636737286079434 138700924512440170 157418018383400594 201048211732761430) (.seq (.w4 296752718930320074 119278180418915802 65233820942928814 74100553275475790) (.w4 146723863234021450 146301152620253250 241334150223695942 0))))))))
def a4 : List (Nat × Nat) := [(2082,6110684610302003588976693309563083542426894383),(2156,180358986803385569032008231947855974804781484647538732),(1784,22016143360563444679792205011094159924493861126188),(2346,60452526696387034843848737),(1502,495229214833549798905578938384),(770,4056917728218671407538159957147681),(1828,18910463531606545975347961985862096370903313940525),(1154,23020724931510527835368412483435106245701238407210),(1122,12103515075568676704021784704476559231326460753265231439192109),(1842,33899370837478254405417953386954907790),(1437,4056940011744025966668256281518113),(2016,1250666035923437204823694865725884069962837899833030033432),(1125,343037860329092773104937512689833219579949),(1430,19997171383798095568948),(2287,4198954017170766221044134014246945),(1714,245490688376407113162403167632034488977792148041100729132482588284835967195307083117069983789)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 250587318046756689 132511910999434170 133919470674058190 286471841745574974) (.w4 138838608195290894 240031791670696966 296752718878675234 148552887958047650)) (.seq (.w4 137997649396830270 137439978055077722 151793131695184774 296784673485820126) (.w4 75796081929820369 135180356976183210 184863400548830122 74101915009752086))) (.seq (.seq (.w4 138697372723644222 241297368076324686 252842661110026330 137433466839704510) (.w4 146301152620253250 148834431705485382 247918906309155794 330244534490435238)) (.seq (.w4 137717278300736523 138839939714975366 155307196564310430 147285868518250642) (.w4 132649105148284994 137996146313070494 247913292787557306 313637493823152879)))) (.seq (.seq (.seq (.w4 136587328322211670 242283660070031206 167128905064059314 99575791186677594) (.w4 65378707362350918 75507653315856486 158824572804991418 137997129860581278)) (.seq (.w4 147004788616405946 154606915004568715 214278862678198698 97744434173513186) (.w4 131101516887166822 242283802006196506 15414927732577494 79451957998587698))) (.seq (.seq (.w4 102951497874868666 74241569964493710 75929870040762186 158826479779776610) (.w4 68612564567003422 146722141006275258 146582558877487170 137997636512452686)) (.seq (.w4 247918906414010202 330244534490435238 285916842869558283 319825944435164490) (.seq (.w4 130956389686378666 52424798231403822 248476350117384110 146864042443870038) (.w4 134059851573563046 15414931835919378 321803914442510126 99860215513193350)))))) (.seq (.seq (.seq (.seq (.w4 64107899612630886 137997589267681354 247918906414010202 160656500007341730) (.w4 283102363477807778 138846480877027334 133633292598580778 134055440725908338)) (.seq (.w4 137999358785683994 147004788522165178 199678894599769762 49330188495429045) (.w4 21040918081634326 138697836352443998 204847621447292458 146864046901890898))) (.seq (.seq (.w4 252842480717860946 173992813695012702 18937917676786846 34133000744014058) (.w4 216952149177835475 286611897202705474 18933351891404238 167837699317072843)) (.seq (.w4 109571601609726766 152490110291745114 139545220467989782 137852947748558378) (.w4 5700338702030526 252842291743887074 81419362298302302 108440925658089946)))) (.seq (.seq (.seq (.w4 146864055328777386 321803914442510162 330279723157625734 154041890500189377) (.w4 105209130327019662 113507960553015578 72974382785562442 89300137599895574)) (.seq (.w4 136871380073776978 330244697590137258 146582558878928970 137997649398534222) (.w4 247918906414010202 107036582172004006 257483781312415610 113507960553015578))) (.seq (.seq (.w4 72974382785562442 65937714532911126 136730646876064366 269160878357024566) (.w4 330244702109900294 146864042443869862 138278793663156346 330283266682461138)) (.seq (.w4 72130129707730965 146723008527537362 137995832560914510 156259520795059130) (.seq (.w4 215405106194357170 18933253152771262 155587383006402326 148693629792096322) (.w4 135188178136535174 269203196564937446 146582958285985449 321800478476931150))))))) (.seq (.seq (.seq (.seq (.seq (.w4 122477232083114886 207940070783257126 321800478476406846 251533508907703174) (.w4 250583529888091742 77057960558664654 14186867836391250 135606980423521709)) (.seq (.w4 81284113663332698 96482757539858678 164881687935784014 106189821647460702) (.w4 82122753366100542 201328136152092082 83390473098300878 65233825229113522))) (.seq (.seq (.w4 70722754770437966 146720964127688682 148693685628768338 131663955711561862) (.w4 228630775061745754 146582563335245650 67346154675310234 256079503054933806)) (.seq (.w4 159353671069667130 114777995293822566 207943845983095098 225961431430532930) (.w4 71426708652102222 83390473102101378 119699228955183166 147004784242658614)))) (.seq (.seq (.seq (.w4 77058316940939326 321800478552820202 107035333239053190 115619413752352514) (.w4 136165485082609951 26958073157324642 18933395029297466 99433425750002886)) (.seq (.w4 164031537818439382 209069496875031010 89302431278108506 146444333937265634) (.w4 116886622378200834 77060700634549462 96479755312369734 97183434130660070))) (.seq (.seq (.w4 233174399717281618 180784749237569497 250452181099551698 244011186148678766) (.w4 115056691534695613 164068852504924290 138563760334770697 118997242431345518)) (.seq (.w4 63547518058695222 58767722064449370 247913318556569450 83389498181458151) (.seq (.w4 137430735260944194 233135886479334166 97183442855464774 154181992359594706) (.w4 67347357304424938 115619413752351714 256079503168179950 321800478411657018)))))) (.seq (.seq (.seq (.seq (.w4 56900245491227526 353546704586350 305758109814822830 138841760701416670) (.w4 102109851849920126 250587317950550150 103519988399416250 91131142345787634)) (.seq (.w4 65656046326058342 233136681084192842 116886012519975198 147004784216840498) (.w4 138000084589938830 187537176578302906 137156497328507874 282220775295753094))) (.seq (.seq (.w4 215437747230730 12461355847847810 121815999202001746 330244551623122682) (.w4 46799447693135962 321803914442510138 153764443178900358 33856413464597258)) (.seq (.w4 135886251985281062 222160449901498034 146582150938693302 138701006128222330) (.seq (.w4 330245913290933946 256080314705708386 138278819337932546 207278701859904466) (.w4 277328664833368009 323029613203096246 62002257514796802 130960727762603398))))) (.seq (.seq (.seq (.w4 123360091551107458 190773670608570910 65375889963552830 107036583060637758) (.w4 130819483441629050 54959159589014358 71848599160506 137434282745208514)) (.seq (.w4 74522503752653078 46805293114658518 65797934901170026 147004784244099146) (.w4 138417293418104974 138704442092230962 146447177204963682 146582279806196686))) (.seq (.seq (.w4 206540279766031238 150241845129713566 247353018739923686 256357327336572162) (.w4 277041747994543458 133634482228757810 131240845511561026 190772824503425302)) (.seq (.w4 74663241236023270 147004784244099142 77057861843488830 107036583060638186) (.seq (.w4 64672090808190842 250587318033387358 321800478552821606 137156497328508994) (.w4 121868358 0 0 0))))))))
def a5 : List (Nat × Nat) := [(2235,15074863222201033442864115462596639224724420915441382853383990680228306972),(1314,272256469350791244175239904199063905378352),(1765,512569141091816471699542515825),(1418,21924810658600868346166675336356451254309413330956),(242,11693407049045879829505039968169941831923510861828),(2346,109962505379873),(1332,4219236429192085009206809115852824),(849,39050230765382284896551776460416811024),(1733,42207755740043805962313234545336524940),(1165,90060349070461097507540999687372095635),(1593,15019056132601839656765687691893301368665738826973289720999385571369852970),(1612,328071251942550061063589673340684972728457),(929,317295935536287990327128555150379241658606244362002504)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 291647253721058949 174030714674710010 194570473152119386 137711849279390462) (.w4 138844470908751210 18929937506181218 131241902002471926 190773593423682106)) (.seq (.w4 65796946985290934 149958068097320778 143905458590386226 146301105375350510) (.w4 77058269680438958 107036583060638186 64672090808190842 138704442092228446))) (.seq (.seq (.w4 146447177204963682 242284059650628558 297983331210039110 29765985230324938) (.w4 26957165807371074 129412889169854666 114356418539751682 65515291619691382)) (.seq (.w4 91974759781828418 146582296840178218 321800478476931150 169490669953817478) (.w4 29346019032630974 174866331465189427 149964733959575574 7111304080594150)))) (.seq (.seq (.seq (.w4 290307334314328914 35962622360494805 247350372996941106 52290859677851706) (.w4 97183442855464774 130819569292610258 77057861673100458 67346154675309034)) (.seq (.w4 226943424133533442 228632282756878170 250446829741477714 247913559074085998) (.w4 46796857995333255 250587317882261354 237468904161747898 208117156505523994))) (.seq (.seq (.w4 22729802553563229 268709933632130882 43144924514554086 24424836936433670) (.w4 250587317882257946 212767463734059962 74663821056608645 242282560666930402)) (.seq (.w4 29029725892315278 29907538886985778 7109517534631714 70865528073553730) (.seq (.w4 68474305043830062 147004784345028510 77057861843488830 64672889645893498) (.w4 52288007984189274 321800478552821606 146585909048315970 213434746085809030)))))) (.seq (.seq (.seq (.seq (.w4 65656046288964478 220329569643857994 146301105375349430 137995832560914502) (.w4 137401487629427642 137860708778050550 250444802297108402 321800478423063662)) (.seq (.w4 261109739788770182 215734202991090 73823162949640250 137431753087714294) (.w4 242283690169273014 228493671197514006 65515566612154338 130817988731012930))) (.seq (.seq (.w4 226943424133535666 147004784216444230 330244551780929370 228632282595266270) (.w4 146582563335245650 256079503056508114 247913258361360186 29910863206059335)) (.seq (.w4 73820976843528510 135602543616533206 321803914442510162 138704609700422826) (.w4 35684519011097318 138421283568394967 137995832632746710 250447108742783930)))) (.seq (.seq (.seq (.w4 242280163910032494 23266446884933454 24424304360095750 132087117259933486) (.w4 134475758915363542 197669996552851782 195556872715050006 137859763691133206)) (.seq (.w4 81561001717730882 97182699666343994 65517374695738066 221317244687812414) (.w4 146724554765705722 138279124375507026 147286486823148498 67345613406539486))) (.seq (.seq (.w4 136733447240748002 250446829741477714 247913559074085998 58765991088526547) (.w4 101683413161152286 238341554437557038 228493671197514298 121390011551654394)) (.seq (.w4 65796766592600242 70863500853708610 146301152620253258 147286486839136386) (.seq (.w4 138278810764380302 138697827838008274 146447177204963682 137575097517936710) (.w4 174867215331335046 13019108914832598 130956471292985346 77059742796680850))))))) (.seq (.seq (.seq (.seq (.seq (.w4 217058360353425274 238346386245226682 68472372462293582 87753528518713850) (.w4 65796766651451454 71285696285837122 35396300989728734 148552905188773962)) (.seq (.w4 77058480149827714 136729736322551634 133212218412440526 138557395296259914) (.w4 321803914442510130 78822495722374 8237367212705274 99009061613670250))) (.seq (.seq (.w4 69882491724696382 105204912619717634 65798969907940246 74665363093784394) (.w4 96480580051994694 43839944700661582 136871435949115174 93945144749132378)) (.seq (.w4 107035092759154378 77056500244219770 147004775637258030 137997580677091454) (.w4 330250337101877082 247913271422032846 63262997824440187 46796857860751714)))) (.seq (.seq (.seq (.w4 99014885533618014 36099279772912446 104360058214615718 220326541683789634) (.w4 164881511787726922 147004784218933942 138278793660797054 256079503256525778)) (.seq (.w4 29456044514283322 12459844019488370 35395695260796482 134616908747541159) (.w4 150659900225159190 140107710937373066 319270201680662158 156437988558970010))) (.seq (.seq (.w4 156289751825712298 210620925075066718 114493586874895946 79448814092225454) (.w4 65797389355911354 164876241862985546 146301152620253258 330244551686164550)) (.seq (.w4 131382532178252062 92679838794320138 136870078740235486 250587317950548590) (.seq (.w4 117304810484343738 256079503187709802 322645092519545019 38352724550554450) (.w4 322922169186452054 24277794474368534 97463693766496102 330244641815072466)))))) (.seq (.seq (.seq (.seq (.w4 43843792933952622 250587317909655394 35398345339502794 321800478426206026) (.w4 265046274761628550 197669004405971574 113508583376750402 65516283777977162)) (.seq (.w4 78608641312755858 146437470539681642 148693629792096382 154185565811314822) (.w4 133212527650085838 220328607588618054 93946450460606666 94087239447154506))) (.seq (.seq (.w4 247918906309150986 244076389300766586 128432409383868878 97745288858111442) (.w4 221317244609825490 148834431705223234 244147946462449754 12456167569162617)) (.seq (.w4 127723417598759078 99713590690650138 52291706014960823 138419359238390954) (.seq (.w4 312233838297550014 65234091555097906 114493861758961474 133212042205007518) (.w4 135181946097307462 244116601923898290 7113967057440618 92679838794977074))))) (.seq (.seq (.seq (.w4 250452438731786506 78606081409752174 97746418413013834 138278793612169058) (.w4 114532697033743314 322504281997778637 138416112258065266 321803914442510406)) (.seq (.w4 178639525819128710 150667949069640286 101687068086963382 133919367488146138) (.w4 243412879989608086 220328607631088410 137714499373826250 81419508328237642))) (.seq (.seq (.w4 256079503264384890 137995506199629626 138665105662616506 189647933944831694) (.w4 105204912626801338 74663241236024214 147004784244099142 321800478476144766)) (.seq (.w4 276236592238369670 309976283176443597 276200303858749286 244116601923896250) (.seq (.w4 250587317951335186 137574981767207886 7113967057439322 137714499373829946) (.w4 81419508328237642 330242571867328338 227381058 0))))))))
def a6 : List (Nat × Nat) := [(2072,236857797601051550541046101052011242143758),(1065,6287839149721816353227793286553625),(1478,705086334443698057663514026974959181881389),(1602,6125782928912215395385637240881183),(609,4766873870611414344536776552620076),(478,61964827714074438005841936),(1565,153417482687776722819296212545941421081111449613549585),(681,1761931754232856040993019554071034296449310734),(558,4158389200683361466355471657099311),(1971,39880896719461268309356786952828084241),(1734,279064775327728411708489923092137598582830)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 78644637276642073 29630929983570169 56368291246185802 146584817926342842) (.w4 81420702262830250 138557395254972230 7114890479995506 136871392957501258)) (.seq (.w4 247918906309151342 186406805481752843 141905297606385990 49189532682884466) (.w4 13721911557817414 220332588948062582 63825879079650882 250587317862862918))) (.seq (.seq (.w4 247913271190168506 49195575595272379 13721911557817414 58303432656748918) (.w4 198230498261009470 298118931820908542 8834204556920106 70766337662861)) (.seq (.w4 57210057631794790 62700308830979294 145034300392808334 42011674878513186) (.w4 58345406331293438 38915090251056490 211121265246230 8655615387697154)))) (.seq (.seq (.seq (.w4 143910131312427246 153622418168811522 244145695860003070 306040942070795825) (.w4 241718627080277558 138700056910826726 146439338821095262 138279124375507070)) (.seq (.w4 138560762722196434 314448784123957098 148272601574903234 65234087378096238) (.w4 146440618708247034 243444259071398018 274764505872933745 319270386183247934))) (.seq (.seq (.w4 137437585653826730 244110253770215246 7111278517096282 78607936837191734) (.w4 93946450461921098 330244603149881034 92678120814742354 250452181099547250)) (.seq (.w4 218396963268009070 42014562166711129 50737644979953382 38915420952133810) (.seq (.w4 70375187087382 8233398627401982 132229534083650738 250587317862862486) (.w4 138560259984528898 67346953452064562 101122997394673374 137995978604349706)))))) (.seq (.seq (.seq (.seq (.w4 137156497328513978 168961407656631174 144893855042966434 45952278208519910) (.w4 775243790353478 8936832658243594 186407054590017778 218362264231415742)) (.seq (.w4 101122997160318466 137715830727051530 92678481625288546 146582159396113010) (.w4 321803914442510162 256079503079449770 67346975070293818 192459797597423883))) (.seq (.seq (.w4 278312805032207194 38493251446310522 351867379451258 8936832658243598) (.w4 8233398627401970 43844054934164658 120125362853156019 198371480681122318)) (.seq (.w4 135182740744118778 146441834409955526 247913627804307542 141797342527298510) (.w4 46128118446359926 301249970404925937 46096172641361750 141660096768443966)))) (.seq (.seq (.seq (.w4 42996490291843006 89442649027020351 42011516939997030 146301152527983090) (.w4 46515078091312978 247918906414010202 138419372323276063 137430271413654658)) (.seq (.w4 138840566742190274 212818057566850 91981288089519462 65235461639703470) (.w4 90566573125076802 241015721294629394 282253721051270930 8937073337897818))) (.seq (.seq (.w4 62559529414099126 146441834173367494 147145526010122366 131386088402522242) (.w4 141797342532669306 137712970360495626 186407759084979054 132232948689080030)) (.seq (.w4 138565877961920346 45115694812994438 132793165774030122 42014377431338846) (.seq (.w4 305760751217869142 5844817118433406 139682208455656802 250587317862862490) (.w4 119138538288784314 105204457348466502 65241165343819594 146445171559959054))))))) (.seq (.seq (.seq (.seq (.seq (.w4 99155561700626562 262127766258257586 242285013153291586 60167108248143746) (.w4 87477688430431982 90566573124683842 212447381392787990 146720238383996770)) (.seq (.w4 250446898298294338 141797286697963158 5841548640322782 173601171522126294) (.w4 97180951548854506 133917408883445574 250587317945179246 247918906309152610))) (.seq (.seq (.w4 139685971147165342 133640223739449210 130257955079786346 102953099960715758) (.w4 63262963512837290 634738469307786 292953317883711234 282675478332512150)) (.seq (.w4 8234622737126214 148693625413238786 139686211591016094 131527440074739642) (.w4 31318289580098782 330248331243492530 138563704603872942 56267376854634322)))) (.seq (.seq (.seq (.w4 133633279771086697 130256091252198246 134194477323454958 46515146547859302) (.w4 48773775586172758 351863088285426 57633768914747394 137715830776727102)) (.seq (.w4 43845416335639418 138278793663156294 330244551847254994 133919535096336670) (.w4 56264134085513058 116181779775949653 138419552571035254 274231091350799618))) (.seq (.seq (.w4 137997649396827474 247918906414010202 59040730395550890 138701001944924446) (.w4 251291817224768182 143624026395315946 42996662227898310 148693642677388406)) (.seq (.w4 133916425540144986 136869554754752150 191480918792015698 137677825832852430) (.seq (.w4 26954310787081046 27798383586909698 242281289416645954 104081516700438350) (.w4 96478522622938982 227785619976425170 251289003876880974 148552905189038446)))))) (.seq (.seq (.seq (.seq (.w4 250587317958807614 139404491692647594 76917304566288254 247918906309152562) (.w4 28218508518297346 153053772033132002 263537430422298470 97464943601976882)) (.seq (.w4 74245169211709770 134337250598913858 5842145566196514 148412214945583178) (.w4 330244551780929370 141797278107897698 91835422494754954 65241165384977314))) (.seq (.seq (.w4 321800276528800406 146445171559963526 123077202430234754 97186140022835734) (.w4 57073194050195270 147145530305484694 321800478411525986 212483111144070022)) (.seq (.w4 137860571139085321 65375507670308442 251289003962603850 57919959836465518) (.seq (.w4 48765546157901502 45114965823653222 71680902632766 113373386402497946) (.w4 136876714407298878 146441834269181502 137997645102125138 250452181204406106))))) (.seq (.seq (.seq (.w4 247913314255576174 177962560526255679 58758998956382318 100983385043174706) (.w4 277466687929260730 104079008456973030 133492451995881318 164880919073720134)) (.seq (.w4 91834408867668474 65239494584502294 136876714407303534 146441834262234334) (.w4 146864033855639634 138278793663156354 154187996933725138 131382532279573454))) (.seq (.seq (.w4 50491290017795938 220048494029899513 46797008060487758 240734555600130926) (.w4 65516477068678670 148550637377488706 138278793663156286 133916425606470610)) (.seq (.w4 91835285159219042 250451700047350690 178002276166737006 247071376045836025) (.seq (.w4 175014769837278854 119141630586457962 109143917292882830 72134952942636058) (.w4 306037235506680770 178000540961148270 0 0))))))))
def a7 : List (Nat × Nat) := [(1565,2596462895357090332720768280109061),(558,272252148771496207938773775718479659474961),(681,167631133538259058320785907509456599195360666788675588),(62,167631133538259058320583083413420082491121194275815428),(406,102032532088857561398004767913178954747150210772031696717467467780),(1734,6847287319526778003214636040099314083164916515881848894483776429545865220),(357,42374031008253061440695664562574352442),(1729,23386869879907414523619880276795162146330314432570),(2268,2676289531125364373829218204069636959581118468),(578,61964827786138079424913555),(1324,22654702791034485253437419347836744388214891094021),(327,871548477895366388977294893081),(399,337594173509900477972610693815590363209733),(358,337594173509900477972610693815594255638545),(1264,410057431002997888098822590284035405725654024538786296803257729118771267461804310785285652435358528183388105734773687130524869233424085127725060)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136876714396423105 146301152619728970 148834431706927182 133916425540144986) (.w4 137854626973683554 89441656833772214 106897688290463570 57742986896153550)) (.seq (.w4 58759638907553474 260297603352432382 138560144246902610 252451398179298182) (.w4 129692131790490457 58761404063485618 57772745617248030 236230337493927506))) (.seq (.seq (.w4 146439746860682438 55806621176500294 137995836913160006 247103970726847418) (.w4 210621191256476981 103797060967926050 116886012629814602 133916214989622194)) (.seq (.w4 138560255668326222 247918906309151214 129695661265226718 220044856321707262) (.w4 135039357445013510 210621371747469558 66359987132631310 31319930452117310)))) (.seq (.seq (.seq (.w4 89441936043216538 138700993363117618 97745151466085094 133491764800195282) (.w4 148693629792096322 330244551847251794 256079503100415646 138560066762510426)) (.seq (.w4 177999278195547014 267052517425484133 58767352593190502 321800478476144334) (.w4 65517220068531078 103796330897414290 154182460560182442 191371955295031366))) (.seq (.seq (.w4 137859789599610449 217821540717886 80717070645921386 34980475042203910) (.w4 147145530292248270 330244551847251794 124484857602445090 250446829647890246)) (.seq (.w4 137572597958384750 137682288296267618 197954138655230706 147008881693101930) (.seq (.w4 137997649398796374 65517099817051066 256079503093209234 243163668945243962) (.w4 80154236637092069 117169025080168038 243128218210075586 83531859322277646)))))) (.seq (.seq (.seq (.seq (.w4 65377032460633926 154182460560182426 146582279806196686 321800478422532986) (.w4 318531541273222022 56933470370074626 38491962964648914 70375186957394)) (.seq (.w4 47781856958154090 84942493907354794 134479182124484966 242282294243559466) (.w4 137572597851034942 311528858073635522 81560138424061270 102951497878014126))) (.seq (.seq (.w4 247207389085108598 147004775637262842 148834431705747518 321803914442510162) (.w4 256079503079449770 138560066762510426 81422068046693950 136311823184758650)) (.seq (.w4 49330257306752319 48485552944644106 145170734549081831 46803416395875538) (.seq (.w4 280427251830297490 192494655587419422 251288780572265489 136869554778736702) (.w4 148412214945583178 247918906309155794 192884372140105175 280423669773571222))))) (.seq (.seq (.seq (.w4 138279124373542238 256079503256525778 138557013175242462 204430561822874502) (.w4 105204912735196926 65375176893074326 146439630888044362 250587635785863294)) (.seq (.w4 116885699161821010 247913271422032846 260441433280382895 134616835817807078) (.w4 69174719772303858 134194477323455738 323063860409079134 146721539650292962))) (.seq (.seq (.w4 137997649397223490 330250337101877082 263816650454535838 177970755401877054) (.w4 67346897605821850 191335830327988002 247913271422032846 7108323573536095)) (.seq (.w4 31316571576143690 137859725103667770 82267639866660706 90708225492322162) (.seq (.w4 119699228955183282 146301105375350070 250587317960642646 138560552207584942) (.w4 131523656128863562 81418176925081046 89444512984796822 67348761771450062))))))) (.seq (.seq (.seq (.seq (.seq (.w4 138003185600892638 220011064694350778 137861966948667166 34975003405649514) (.w4 138560143999173498 135604188666076038 314516364237409530 90708981475121857)) (.seq (.w4 193905616646508618 218919562978461881 65375370214970222 101410957592565126) (.w4 104364791267790698 138560762561106046 50459820811814462 135604729828542730))) (.seq (.seq (.w4 106899942977112558 115623661610142970 67348761771450062 330248082138402526) (.w4 36106614503085374 322614066485199726 79360293930598 244119028495880450)) (.seq (.w4 132232690985930586 263816650555860138 24284782453919814 118997401226484507) (.w4 138841739425421062 137997185437860854 106894260837753786 306709592366586830)))) (.seq (.seq (.seq (.w4 68894632135171302 31318289670145858 71848403344154 137430898487272410) (.w4 148693621204258882 138560066871168858 135182517377637706 137995836910406578)) (.seq (.w4 277467525362426810 256079503264386782 102780971732111162 65798978528021250) (.w4 164878204663040186 243127196044958950 277468096576818142 146724670797716198))) (.seq (.seq (.w4 330250336997019730 138560144185695182 50459820811814462 131386011092322570) (.w4 106896119432185722 42019882512912142 321803914442510174 78606123384413062)) (.seq (.w4 137996133229727562 156256982469387194 81560864238146910 65515291742899514) (.seq (.w4 65797586947737454 137714039981935146 146864033846593722 250447065788125270) (.w4 131523192347761774 104366668186716618 330244603318046562 103094065070901435)))))) (.seq (.seq (.seq (.seq (.w4 129130414495438950 250445897543256250 191336848211385454 104366668186716618) (.w4 81418176925081046 247913314255572794 78647149884016506 192040278079511269)) (.seq (.w4 65234967690283878 88175221246075386 321800478478372930 133919535096341674) (.w4 177970755317731170 131382630901155226 247914924875122554 129131986561698711))) (.seq (.seq (.w4 65375696605744498 114071198298999686 146446696179107646 148834431705223294) (.w4 154185484377853778 62700029711061082 42011783143694018 138841756406449166)) (.seq (.w4 138278793644805750 256079425947114450 198658384595159619 104078583237907794) (.seq (.w4 103373680270444606 135181177306942322 137997572089253034 256079503187715002) (.w4 62700029678030558 42011783143694018 206676388334699859 116889860868474686))))) (.seq (.seq (.seq (.w4 92395623670549470 148552887998418142 250447065793499266 46799409036074094) (.w4 250587317949763434 185389277486719930 101403621872177270 92403500741887806)) (.seq (.w4 78605965409717002 137997649398796354 147289596490097594 109568320266771786) (.w4 247913288491405158 88742406189648059 137438715174521326 177970755443559318))) (.seq (.seq (.w4 146579810207204762 321803914442510162 137156497402826414 81418692277767902) (.w4 192565785586241378 65233821150023170 97745529519934774 106893668010370062)) (.seq (.w4 138419556911876590 136587714635695910 148693625489917502 321803914442510162) (.seq (.w4 137156497328509214 91414072169307014 192604834272577786 306037003585525602) (.w4 5475 0 0 0))))))))
def a8 : List (Nat × Nat) := [(1793,1671618726749604839491272193391273656938408012158906746368693530722308),(1755,37050297560207590743394168119490387479770461209220841263482181938251048785240426590977297939729678340),(1977,106696853742578864476586040),(1909,5030545197574948934700765752786968),(491,562186517913644664111479078575770633920656),(2234,1671618726749586428592420242626675286673452374874871005148837035843588),(1377,1342003174062496341478648225939),(1367,1228112992421590472047761825968),(1727,39880896719461266501436248993950736388),(810,2821381866606227241472638615910873712622198838),(399,74960964881990074559078547),(1368,765347891989343987336829779690433672609882247991555532818694451654210931866768408291942611594298651336193945087274618103509222883368)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 67063923722360161 103795888440544770 118856448972490562 102671113864809802) (.w4 114212017579693138 148552887998811102 148693685626933310 154181953848414342)) (.seq (.w4 321800478430924570 304809781119618090 132366741069695289 103796451238284162) (.w4 219765451508090698 105345547048783286 97746680489644166 308430679075526910))) (.seq (.seq (.w4 138700138705915730 309280480299293574 99716704538795542 65234967716892374) (.w4 71075470975482 137853162565861542 138844402349972198 304771255172925214)) (.seq (.w4 146441589415021610 138278793663025222 330248082310372306 136589742039309262) (.w4 182187429756052055 81141589652211850 195279611139788326 159393630233627402)))) (.seq (.seq (.seq (.w4 79731027991137710 120263347105499426 103795888440543294 119700861057173314) (.w4 106893607963659574 64673113013423358 146728269928007438 146582558877487170)) (.seq (.w4 137997649398796410 247918906414010202 147289596490092206 322896422050795158) (.w4 308430412684402198 138696973117358082 64107899783679850 138422713587139754))) (.seq (.seq (.w4 88174765988974402 137997580828872382 247918906414010202 131386260305945770) (.w4 141794593892639319 42017560130429826 88739180572515046 146582146505837038)) (.seq (.w4 321803914442510162 109603328716249990 141802779879219221 131382918814573518) (.seq (.w4 321803914442507434 319868692373373646 138701031880464637 139408752424846350) (.w4 137997580677222258 131386260305940126 250587317861154922 247913309861782458)))))) (.seq (.seq (.seq (.seq (.w4 133921480708917122 126742064975879703 65656046275725698 192038577115564090) (.w4 148693625481929490 154185484377853778 58765281510133470 241900123824787306)) (.seq (.w4 13585743914533705 99435238362776402 136872788849659670 159388321730857098) (.w4 103516105734687770 74663503229028162 138278793663156346 136030348380019666))) (.seq (.seq (.w4 49154847395221186 12600834911306814 134479182166167282 33854746920295522) (.w4 207522020175840246 137996081734420846 257624248238671746 261984116743536746)) (.seq (.w4 138416091036589590 138706615450275674 256079503054938898 133921480708918498) (.w4 206780834550845242 161505271405579814 206817976173532402 76917549419662746)))) (.seq (.seq (.seq (.w4 102110607875051222 122797133003952562 65515304527662106 85359895959897922) (.w4 68753503804786762 148834423115026498 137996081723936858 261987114638840726)) (.seq (.w4 3737813640880862 250587317861158550 315889516737405882 133915914503527142) (.w4 247913271422032846 29592336604401410 29907130879508498 99435182442224010))) (.seq (.seq (.w4 136872788960808346 137856447987123138 207522290725491770 102952795000999326) (.w4 132928836292512118 148834423086851038 137996081723936858 3737405509535618)) (.seq (.w4 270998028948934294 138278806432981726 315889525603507154 330244710759209702) (.seq (.w4 67345373104639018 256079503009189598 166248437904510778 84937601902906098) (.w4 182188374609432686 65378144799497314 120123189601438022 85219691036740630))))))) (.seq (.seq (.seq (.seq (.seq (.w4 65233825265682570 306040422403742578 146582627596437578 154182460559659130) (.w4 137996081723936858 261987114672654210 3737813640880862 250587317861158550)) (.seq (.w4 315889516737405882 330244710759209702 67345373104639018 256079503009189598) (.w4 295023239749635898 188663531819435646 138838960373171706 315889525373341278))) (.seq (.seq (.w4 257627967646535570 314065465803742742 137997331471860430 330250337101877082) (.w4 109568144275086286 133914204861047382 247913271311532138 165865088518031226)) (.seq (.w4 106189821830829746 118855976515209138 146301152619728202 74522743383232642) (.w4 192887473098262582 118153852518600822 146582580352063198 135604656814362758)))) (.seq (.seq (.seq (.w4 221067393522666462 83111068250478961 99435075120077754 115622184026835710) (.w4 123221978392891826 115056060258913314 65657609688779074 270992028937160510)) (.seq (.w4 118997199384808766 106893607893407882 137430271493476110 146582580351799370) (.w4 138000754660151418 256079503079973818 56234064890629782 137152769126369546))) (.seq (.seq (.w4 277471351302888326 306040379539265638 85360462913801534 102951467805378366) (.w4 99717374646225786 146301152619728478 247918906309152898 219800859338808270)) (.seq (.w4 242287005783891485 113790814274001002 137997649396828546 154187739169361754) (.seq (.w4 133916215091862478 207700914154180246 138282001889304093 138419329449139154) (.w4 114917447539334022 116040659952273214 127445189696758546 148834431694605234)))))) (.seq (.seq (.seq (.seq (.w4 256079503256522578 207660167786598110 122480603739393898 247210958202934350) (.w4 148410656029743862 321800478573269126 65235977075760006 315925014754959866)) (.seq (.w4 139545487006308397 242287005783887398 166285549528359698 123220535197895414) (.w4 103375020351360374 138416602038601546 138278793663156350 250447065964682194))) (.seq (.seq (.w4 109570841405365358 247919164166704862 191616721215982947 159390267289049070) (.w4 103656547040433474 103795888485108378 118997199384807234 304773776388722466)) (.seq (.w4 147004775612877790 250587635786649726 256079503256522578 109573895202475670) (.seq (.w4 81418353141026526 330248082138400634 220252570291555 48485548681134082) (.w4 35960221571032030 73539544711368814 242282560531535946 65662505915189922))))) (.seq (.seq (.seq (.w4 138421657150882986 46798893639208558 109573895202475882 67345372868977238) (.w4 147004784227716830 250587317950550102 137152700651742138 318847309355785094)) (.seq (.w4 242283780367651214 25966837672641534 64115540488954558 250446571880124254) (.w4 41732902326180974 263822242598162266 137153155739357106 128143971266173830))) (.seq (.seq (.w4 78886156174953010 147145526002125386 132230436194422610 71848654047795) (.w4 141098882213417226 94087874219705650 136587680464179042 266067024235798802)) (.seq (.w4 307867815024599862 133351714508710758 41732902420811842 141378858202500954) (.seq (.w4 137995836920631126 277889746441413562 256079503264384890 222691515129073466) (.w4 199335826 0 0 0))))))))
def a9 : List (Nat × Nat) := [(1718,345768759530386617519173319714638781702155),(1925,82583441566932032547763788064385818768),(1570,82417186655405761796724311881485099155),(1475,6133031634733689772082916454068537935417040913),(478,7564065883065727295635),(1974,628946083033322446269492494353),(652,4706014261493372164297408038199350),(2116,1557133710849625928824733852572494323179358258651816116230),(2240,5152227271866977628397482718421009),(1520,705109263890224867253415646635617727643659)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 266064305686912277 6263636682015474 13440436580843566 41732971133731190) (.w4 181199819296637683 137853467232895334 132227339346846466 250587317951333682)) (.seq (.w4 146582309764144458 277888900335603514 321800478647453562 211507031939974) (.w4 19633182686778610 188693845528481706 80716602538133793 114218129173846430))) (.seq (.seq (.w4 63547204516907634 242283582797973270 49195386489479934 492604871737522) (.w4 13159365343379462 41732674956889774 89446321167863638 315224355428437842)) (.seq (.w4 294216403068850873 328843267058769902 1905713789993318 250452438805454102) (.w4 250587317865618542 138138159361106874 247913271217557574 132365602983810291)))) (.seq (.seq (.seq (.w4 205835072979799350 149537749665251478 307872805637521574 53973236953713362) (.w4 12463941631545090 151227080787697818 137431272098697426 263820902418293506)) (.seq (.w4 147004775622968482 131669998625689670 141093646609357774 138838960401878870) (.w4 321803914442510138 280850120466078598 158267300900046622 143064014159682446))) (.seq (.seq (.w4 23574643887116210 13440445206954746 284079039005263222 141230471144211838) (.w4 277323966242525147 136173571542585558 288727190198226690 136587671862976714)) (.seq (.w4 261992423352769962 63410908028542766 49469946588890206 211121265639470) (.seq (.w4 146437758225678726 141097147076775598 250587317865615278 136733537531529706) (.w4 219489933661381378 36523433498709938 142820932022767418 211688343540409)))))) (.seq (.seq (.seq (.seq (.w4 151505222865985518 328843266939232086 330247214461292506 138138150657137774) (.w4 138278767884043570 136733537531534290 321800478402618114 149817857879677830)) (.seq (.w4 36388975410614422 250446833873129174 137995832616885358 328875891627205562) (.w4 137997310050241073 149819615692923834 163612392011497827 65235045029579858))) (.seq (.seq (.w4 148551698458152194 321803914452209786 137156497328506778 315050416731036550) (.w4 312966417866491038 150803854614663793 192741989675110570 154042242720930278)) (.seq (.w4 148973292255251538 313074118668257086 328842691530918894 89302293733771162) (.seq (.w4 138847155264096398 137997645103566974 330250337101877082 138138030504877006) (.w4 247461313079609210 201191315746787502 65239941270931886 146440636132822630))))) (.seq (.seq (.seq (.w4 77057363457937478 247918906309155254 103233930775007407 104218083725610854) (.w4 148974756883669326 256079507380572282 242281186150780710 138143665391999414)) (.seq (.w4 280564414785887110 254529784389245238 95633672503105982 147004775569885622) (.w4 138278793661583430 247913301548014546 97749118883044070 34979774017144974))) (.seq (.seq (.w4 64678030882967250 321803914442514214 280174755057179526 83389876185929205) (.w4 227227227018299202 280142203352583766 149817326305479190 138419677328511134)) (.seq (.w4 231585626815926446 146582580351797390 136449210593513558 247918906309151506) (.seq (.w4 142821181234810126 222721282357929105 294352635136376874 2745173688394698) (.w4 41733134436474250 136734521086775130 129131118903103410 322401967334559570))))))) (.seq (.seq (.seq (.seq (.seq (.w4 29062697273852741 234679978756211054 222756320862208002 9929988287438817) (.w4 41732971133737146 29033904857875438 102668004321723202 65381176993973450)) (.seq (.w4 85361910361694530 143059715041991958 26958025927888850 322363261084959726) (.w4 12462442586246826 42155424124440738 81841621977075994 148693685626668902))) (.seq (.seq (.w4 141234375502663514 142782354742905618 138138159422966218 97746371244918650) (.w4 247918906309152342 266909532710347522 318700066019672910 26951445976384734)) (.seq (.w4 138560260039443438 92678481626206002 214838123298097778 103233866234268518) (.w4 147145530376259398 138137880175906650 88176393826274066 330244701934128962)))) (.seq (.seq (.seq (.w4 321800478460152538 7782544384793478 78363833471178 331789022051893530) (.w4 141093646403830514 123647415151067338 137712970262712142 94085839328972642)) (.seq (.w4 102389656028778186 129133442480676230 148412150513339098 99716545854902106) (.w4 263820236848303374 137995798262386478 330250139428004794 146580149392576434))) (.seq (.seq (.w4 57322140223082298 153338181579900466 93243244056481606 102675572054100594) (.w4 265924676146103914 282956944438922854 2745985437212454 318850175417392522)) (.seq (.w4 146582563163933366 99716816336130170 41736480223595790 137995798262386478) (.seq (.w4 330244702165077826 138281379137261346 67347103988128722 43840536457747334) (.w4 92679813066723146 159389270836447858 146441580854844806 132230517627883642)))))) (.seq (.seq (.seq (.seq (.w4 256079503066336018 88176393826278730 315326536995376978 67347103820096682) (.w4 330107344650047558 250727479864501415 242283587056505214 279716550814406662)) (.seq (.w4 289154324807749378 45538651388970442 41736716420976418 137432848308965166) (.w4 138278793661059138 250452438968769490 138138159243140206 315326506861791098))) (.seq (.seq (.w4 135602543865796795 95353559175832455 138700735618158010 35681160308401030) (.w4 278027086487167342 137997597857612494 219484161228348526 138278797858377650)) (.seq (.w4 330142529194105810 36104029899919177 117031337115586262 67347073862147022) (.seq (.w4 138002730327412858 5813074183529402 141238554554861302 312340925745010782) (.w4 137997065273150906 85678105943024570 12886196877328757 9961483024138522))))) (.seq (.seq (.seq (.w4 137997314345077121 9889423349195706 182051103289573578 141377505285312578) (.w4 249849782822178454 149678891057218386 76913044115361586 288446282050375426)) (.seq (.w4 299562018234244950 248198555857391830 142501072795804814 146582563205090958) (.w4 256079503085342850 132649392905981874 138275856049308338 137152898212371410))) (.seq (.seq (.w4 182080605300136838 159423218263069105 296614382103633749 182043943347225798) (.w4 97465025185124266 41737918827010790 137152898146045786 182086691444297554)) (.seq (.w4 82263495238817637 240875864286496626 99014310175646254 137714606790086478) (.seq (.w4 303219659769057714 117027179627486166 131379719144935262 148412154815385666) (.w4 321803914442510162 9408174 0 0))))))))
def a10 : List (Nat × Nat) := [(2336,4138106786243600630549442101501998),(88,69218382663296757099814966),(1995,5152328797156147460829126767829137),(2223,42206193801359381640533234334113726495),(2240,9371846802289263354003),(1067,42374030938927512361819160466185937041),(1614,135409100775832879780569233),(1014,42373280472432553296858060692711014431),(2290,2843689417452035423766768555403515270510411807),(1582,7379458824692802150446),(2273,82513799383676958137516079),(2345,42373280472426809865999009709627269137),(1781,596747551720549133114856857663),(2154,2981712305417190853209604181188625),(70,1761946719345536701129525901374539312129998859),(608,631425893485866032313236873274),(1132,9087153404812204732529678876909632),(1293,277703645312389884062547344076193791213585),(71,12806556599165859463306957502916369469853820140320782769446929)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 256079503264383261 247911141008412474 10104711698785026 69462147566998885) (.w4 73682506992782382 109990197879965986 119699228955183166 149681669854793014)) (.seq (.w4 147004784229290138 250587635786125374 222721123451604654 65235066503760070) (.w4 189647903859872874 256079503065816454 129694124625170234 10066903049904898))) (.seq (.seq (.w4 268640246782824274 110134663150242861 104219634208804710 268606891910568826) (.w4 148693685626933314 138137862996037466 250445639798561206 10066903105870958)) (.seq (.w4 321800478633561702 62707241105070982 162483270754698938 205973542663292466) (.w4 135181538049592634 146582563322269978 45532784531935354 321803914442510182)))) (.seq (.seq (.seq (.w4 127831110787993430 81138033316272758 197669455361411362 148975190671432382) (.w4 137572499062724318 133492490650324838 128001323525938642 137714044092485066)) (.seq (.w4 201189103715159886 129697711093650538 148552557260115198 148693685626933310) (.w4 250447065788125318 136449210598628462 77060571783832322 10066903193819878))) (.seq (.seq (.w4 247918906309150586 64674500419165143 320111624313832718 137997181198731994) (.w4 247918906414010202 96518126474691254 64677347772277069 17389048308532382)) (.seq (.w4 71470526304470 283095135032377986 144889989562172946 156684649362031138) (.seq (.w4 122936672342314666 65656037699029274 94087814982732662 149823695741456226) (.w4 135187752945389726 132227343654522946 141377505177967566 277608928591414430)))))) (.seq (.seq (.seq (.seq (.w4 136449219083568594 138284660688359254 247918906309155794 65941094718283631) (.w4 154044008051708054 79448814096682406 65374567004310414 157418026885254006)) (.seq (.w4 299983938685831794 277608928591421294 138416065023118006 77060842468875222) (.w4 146582558749953838 250587317950550138 256081938326430650 247911141008412474))) (.seq (.seq (.w4 222721123622653734 138425393770561823 222717382495767018 137997292840755970) (.w4 67388150921765818 261989236465671077 219831474127450 52424892659073026)) (.seq (.w4 141375117055171526 261947735252605830 199645711581511730 42010224154581910) (.w4 88737711790427950 330244551780929370 134062278229690490 247913310136769554)))) (.seq (.seq (.seq (.w4 1767212627887994 76354131330404222 138278806448574290 1801968861125586) (.w4 161497945295233117 261991014469271554 272117576804801690 133633292598579050)) (.seq (.w4 242282560680958834 136727752277426226 76357734750818374 248476122476252898) (.w4 137999358785687390 146867285144183738 248514785771065426 252981478832935477))) (.seq (.seq (.w4 83389266385504570 65232403594939546 70863483833616194 228633777381382010) (.w4 204847621453057686 146582580351799370 131669998635651150 321800478411001506)) (.seq (.w4 138425101709024274 228663743221668742 231698301869433217 239471942520737366) (.seq (.w4 301815780866329366 96483461793648462 147007374019468006 137995437474909854) (.w4 141093380318367458 138278797858246574 247913310137949138 179798568988740279))))))) (.seq (.seq (.seq (.seq (.seq (.w4 66360214767079706 65233829551868782 75648704311658306 79557951165066) (.w4 2752402133287078 141231338817261358 16684369673129906 146301105362248598)) (.seq (.w4 138279111488901190 131810736108674002 321800478402611322 252838989017583454) (.w4 278310017716364183 134480345967300458 146582266697681910 108020113340173982))) (.seq (.seq (.w4 65657291825809214 41592156264794222 163611554546782042 148410857742471306) (.w4 75648395101671134 131808373817414050 146867134983376722 53559106801995858)) (.seq (.w4 134483442638721734 97749119956094826 242281186340310886 313637493820561846) (.w4 131664397984531614 75648395072440442 158824559919696750 137997129804744606)))) (.seq (.seq (.seq (.w4 138558039550136398 321803914442510174 52293577508363142 164878200524181202) (.w4 138140096358324562 138557395228630742 133210899706613554 250587317958677642)) (.seq (.w4 88176260677575850 74241338008341262 76352396038575706 158824572804991418) (.w4 67346910650369950 137434639477051218 185039099139400598 228069272464726757))) (.seq (.seq (.w4 99574103167801622 158824559919695834 321800478462642078 225993708156689286) (.w4 152349815112540149 203296640091489614 136594505047019362 138840399240826606)) (.seq (.w4 227226196198755166 20908079167245018 146441834362771010 99574463933260970) (.seq (.w4 65234967684515902 138278797858244706 185006324305170062 158824564214796126) (.w4 146863591571130270 76354573824626498 250587116087084922 29731433522340794)))))) (.seq (.seq (.seq (.seq (.w4 35545941790097430 138560294311888450 136871272637206186 235106142651354710) (.w4 179797241942972858 97467164072809966 12459328630492854 138138545801597090)) (.seq (.w4 66360214865385750 74242201423252334 75648704301827902 68612216462971298) (.w4 138423036004732738 148412163405320274 131669998730547034 137995162545360546))) (.seq (.seq (.w4 231698873297609658 130253033243740198 330951035073922878 117168805996857442) (.w4 146864055483434910 131804676020047994 247918906309150842 62700029673180942)) (.seq (.w4 43840670412510178 137860034267909938 99293315343519562 146864055316976266) (.w4 76354109903015770 129693832631879718 321800478461464418 194436563821763462)))) (.seq (.seq (.seq (.w4 68787545661444162 285771698693017413 102106987067148890 98876201039630158) (.w4 226803558697208598 45530568270612386 146864055321303482 131804676094234746)) (.seq (.w4 89442760579549306 136727743457731478 242282560701927258 231767024833728338) (.w4 10204685572182757 261991611604075774 151508581429609074 774964752745270))) (.seq (.seq (.w4 63826171128652642 136871435948983518 133210899706612314 102109284915285838) (.w4 133633292565154554 147007228082462086 138279120080277582 76354109977205714)) (.seq (.w4 97465020817149874 24284288526260966 133913960123535150 138002889183136238) (.seq (.w4 318739317939971002 330946194728883305 135605099370186850 136727211034873462) (.w4 89442760579551042 321800478638409594 108160051116612486 208262652858932282))))))))
def a11 : List (Nat × Nat) := [(1972,2676260946908082543818762701206513545300410399),(478,900812844811133075),(12,326705137768368546512671597737774718001158),(1765,39880998262740301087972659922349711392),(2144,326692176030713720952170908179379184336943),(2277,1080973873074380947),(521,596748761531843997825464770707),(488,1332091189717809867700340678800),(1646,623982232326519032886988480556),(2264,512567628790834808146067300401),(1479,744580358662648319542552605214010461782093)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 130262271620225013 136727210857929146 138279055653802050 133913960123538386) (.w4 320539450300500462 254357553088235386 231590930893573286 133913960123540322)) (.seq (.w4 89442812113520762 247918906309157782 158824259281920867 199356737701611494) (.w4 76354109806415954 89443731399446286 247918906309157782 184863399498319738))) (.seq (.seq (.w4 74242652305300502 75929870040762186 146301152553797730 137543565042978462) (.w4 101264825721622922 249178753324616502 90849723138772302 130536019825987426)) (.seq (.w4 211045022951742486 154323206644504094 148552896560434494 131667567682719806) (.w4 107598304657215138 242283797490246558 321805804227334758 199218623404415878)))) (.seq (.seq (.seq (.w4 146301152581061942 241055699065179986 105064660434362505 146301152627069790) (.w4 137995437490769990 247918906471681858 186269233453244555 155732110536543562)) (.seq (.w4 65374953763311758 65656312738552514 199364189469876562 131664977780614046) (.w4 89442812113520762 247918906309157782 226524380519174234 137432152413898814))) (.seq (.seq (.w4 147004784381598706 321800478411004882 247035561561493294 43840644631304310) (.w4 311525533716646126 257205102296502114 118855482739069694 65233829550819598)) (.seq (.w4 138839836583200526 68612564474597794 242283153196650306 149256163121762150) (.seq (.w4 227791345317778754 74242489186062926 138279124373540930 76354105682238418) (.w4 136730964703776526 137862151731613982 138002897896019646 318704258027692986)))))) (.seq (.seq (.seq (.seq (.w4 67346910551806030 220332240118324102 29908054189344306 116467815958127582) (.w4 242282560679511938 138841734947996338 138701023321722690 133633283975744262)) (.seq (.w4 226803558642555018 65374871987490102 204846676457230754 147291572069144098) (.w4 147004784387362646 330248163743830094 89440729062772386 247918906309157782))) (.seq (.seq (.w4 57636122555753315 179091982247857450 65233163763786234 148693625429892070) (.w4 64390663075073806 138698588156399450 56375184657552734 118397674683830114)) (.seq (.w4 74103319408872246 99295286768504650 226803558669159190 250585406663101750) (.w4 89442812121910942 137862151731618718 146728652181673662 67346910551806030)))) (.seq (.seq (.seq (.w4 186416399426362246 65241332803634042 166989069420661050 138560225645630006) (.w4 146444101990161638 330244551780929370 136730556681883406 146865820548539294)) (.seq (.w4 201327521959972514 191477371084935758 242281916435599206 67347374340512038) (.w4 247918906309152842 65376027371179258 147286486839134266 137681480910049350))) (.seq (.seq (.w4 99294492199555478 76214446015843094 242284617869364102 74245169270298918) (.w4 134058709052360514 131805139780046922 321800478402611322 311915711262956422)) (.seq (.w4 184866084903390978 118860529410578726 68752258134640702 136732721553153010) (.seq (.w4 147004784227722142 148834367280451710 131669998730547034 89442812113520762) (.w4 247918906309157782 194435661943513954 165721787774339178 254389596760246086))))))) (.seq (.seq (.seq (.seq (.seq (.w4 146582558877487170 131808305172516942 247918906309150842 53977062896797734) (.w4 133633292747349926 247913280073174866 75509573166211263 79369003668750)) (.seq (.w4 231732759406248102 211463133616741678 146582580338821842 330248163743830094) (.w4 141380533077479074 73398794341519278 137995837082900470 67352670196933562))) (.seq (.seq (.w4 199920881675700947 313637120043193922 65374554121636750 148412150454618210) (.w4 135602900172741586 89448464428763174 320537195613851474 5814993893787514)) (.seq (.w4 262834894082606838 137852947623251758 242289157693836026 141234263801137874) (.w4 320815320284729266 320533768013554530 147002361851742330 138278793661321286)))) (.seq (.seq (.seq (.w4 330248082310372306 261991817714501499 233030410677853486 145171009371312765) (.w4 289293928409796626 152211976812961354 49330398947512570 232996385908130934)) (.seq (.w4 136726545121743350 321803914442510406 137008982273369258 289321669590452090) (.w4 5569260628678201 321800478478110786 166601281111792518 75391843637381))) (.seq (.seq (.w4 43840670534801526 136169427840337686 135185175953347662 123218207394435702) (.w4 71427967149739042 65658039157460166 175431274343892798 118997199384808766)) (.seq (.w4 324896037543022198 226661833287601886 289289916729986030 146444750451573274) (.seq (.w4 148693685626933374 330248163743830150 154182009512333110 226801192062619458) (.w4 137714679764291286 166988047276509958 137997593562517154 242958005510022074)))))) (.seq (.seq (.seq (.seq (.w4 245239048512277558 116466432908003294 138000754650318718 131382583811580858) (.w4 81105001802827670 103796408144697110 167271283172903726 149397407431463554)) (.seq (.w4 83390138122309770 146582558876961146 89448803592900270 148415247355285330) (.w4 30900372247187811 138560182661350622 166708629641044526 118997242338153550))) (.seq (.seq (.w4 136871985637559322 5565240542170766 134620430700840210 131380530686400810) (.w4 148412154817482818 330248163743830150 89443379049205558 99857485065427246)) (.seq (.w4 131805753915936586 321800478476800078 137540734835825542 138699404187473634) (.seq (.w4 130254544909180914 205550282373795626 166712950341307610 156575152402926902) (.w4 148412154815522010 89442868010230954 141093418865987410 67347069331113234))))) (.seq (.seq (.seq (.w4 250587317949367458 226627320079918010 146864055336243494 213023005839010) (.w4 58758947417823346 222861981205598050 321800478552167774 138137399035498254)) (.seq (.w4 189506864693877638 209490867555994226 242987433412202102 148834423170730942) (.w4 137995836846840786 138137399043367866 93244368252279686 97605423356644182))) (.seq (.seq (.w4 137995836922728570 62810331038294970 34276293800951814 63830676653409926) (.w4 321803914442510178 147286018611810102 235073506411482966 114212455477610850)) (.seq (.w4 125753466503498354 82263495327684374 120264034334345074 65234430849125430) (.seq (.w4 119700861006973830 154889931872996662 146582558876962546 89440729119264898) (.w4 137715869640626002 143888214 0 0))))))))
def a12 : List (Nat × Nat) := [(2132,91389313281020707328031180125426049169),(1712,1346951609230916577525534711953),(1533,596749366142435844670541242515),(2095,85406955684047264315049594017498120196),(478,109962505461907),(1655,220526901836276644963667932261721749725190),(2055,34397831291323595161034452142932746285),(1183,2687563779634161319695329133248673890270601361),(2308,68792437355151505450714001630343454867),(1169,68792437355151505450700485883591811217),(1112,1477503813140065138650865646663909985877335556308123770957),(1099,15274845459166035959955),(893,209004190104950477677831522721083682802172319263110538359682990156),(1449,380176406785096447566439560777830026205908303932031123),(1097,104501643101145051514452989509057754579387280908161316954602799163)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 102074578460938533 207942115210758498 106049054110190466 81842524029258106) (.w4 65515295938382030 222864777210957130 146440227925724798 135604605288648766)) (.seq (.w4 155166635134355950 138138051885078246 324897514976645474 99293315342208874) (.w4 321800478551118474 146863591474011014 79345301126713426 78883544830945))) (.seq (.seq (.w4 34276873494923606 138701800601224838 137854425113502890 138839480158851162) (.w4 247918906414010202 84129503798431374 204002642337401729 126175713201689950)) (.seq (.w4 148834367249911130 137995836927708898 138559611508433850 84133399377940594) (.w4 136867209601815521 45811845640428170 192461605684058478 109004816278296910)))) (.seq (.seq (.seq (.w4 131099536706832402 137018023191449674 89442812175648634 63828666607931218) (.w4 250587317951336290 137543006801830842 210622084567730346 138703784888176434)) (.seq (.w4 163473548603493182 81701438553265942 146720861050177738 138279064243998782) (.w4 67347069451836370 321800478423191310 247913288492451394 192460519039207267))) (.seq (.seq (.w4 105768060278606714 109990017316753554 65375168344427462 155165501348448098) (.w4 147285335793145574 164597215093919574 138841735016424466 166988077305367290)) (.seq (.w4 146582627596966190 250587640083058766 89442696230274938 226841212741291858) (.seq (.w4 133351787520923397 137714662645212179 125754286939900246 191481528486534374) (.w4 138138339603582190 147145526010384510 89442812194394246 85364852572098386)))))) (.seq (.seq (.seq (.seq (.w4 109989583496481946 75648395120807258 75507653330668398 121388400902473938) (.w4 226800783975713342 72217919790527 35824285974597446 146582563163935378)) (.seq (.w4 321803914442510162 247913318551588674 216105430775011327 130257633045974794) (.w4 138842748565262122 240877805711333790 45674015951753370 267897895877152686))) (.seq (.seq (.w4 146301105375088482 148693685627457606 132230517627883654 137995836846837558) (.w4 67908443260003258 65376358041585986 65235453028534374 75929878643935330)) (.seq (.w4 198657717825411374 267897792881430810 146582558878928962 321800478423191674) (.w4 104077685539675014 65235453023029058 75929878667921506 90149569569986862)))) (.seq (.seq (.seq (.w4 166283818836368762 102108095173564182 94086496453069658 148834367280451710) (.w4 137995836907264978 81560516501382074 276872170969173014 131380530872258290)) (.seq (.w4 306879165132248630 192462752440327830 106895965817740518 146442057681538782) (.w4 138279120080277574 67347069636254674 137995836910407394 75789137017512890))) (.seq (.seq (.w4 106048873667300506 118855117521882166 307061409075758910 232289245435074401) (.w4 307023325726709298 121394259370381862 81560696769808594 65656046287914846)) (.seq (.w4 75930196458407742 89445595260061794 250587571361353794 132230436194422610) (.seq (.w4 271098317613500282 65375108198110802 137855387214088294 280569294938640850) (.w4 45670584136828370 146441851455737686 137997589267288146 134062278334549850))))))) (.seq (.seq (.seq (.seq (.seq (.w4 137437551187922594 230180368304413574 65517533669165726 52427895096942886) (.w4 307864649532899410 147004775629263130 137997636512452678 247918906414010202)) (.seq (.w4 298617159726862050 297738229148622101 160511764747321678 226834684108935578) (.w4 138837538726679205 136731123792027730 226798524763938070 321803914442510746))) (.seq (.seq (.w4 67347069360350378 158583358808202118 174031011883582045 139541282238045462) (.w4 53833182657680039 136734916119693086 152919276188541990 359134698610978)) (.seq (.w4 38915227701026686 71019469144106 45252228716761554 33988681258569722) (.w4 330250337101877082 133919113979039458 89442898202665254 247911141007363906)))) (.seq (.seq (.seq (.w4 95494240652661147 147003324016038538 230215368951140430 325456135459504801) (.w4 53841003773104402 133633292601984798 321803914442510162 137432212648436906)) (.seq (.w4 131102443537144710 289285909545031278 137995063723368362 330250337101877082) (.w4 298578668229955298 33990833018445338 242280163939520310 138811177500348226))) (.seq (.seq (.w4 70724515915569558 75507983993210702 158545211163087498 230180369157259802) (.w4 321800478476669010 242280331503275746 138423594330033886 67347069456681454)) (.seq (.w4 138811263294708614 169803952311574202 178394153412396202 211108431332730) (.seq (.w4 306603866332929658 45811124114228686 138278707897241446 24428032670112722) (.w4 271139883214379750 137012139032776542 158514511769438074 137861198284132382)))))) (.seq (.seq (.seq (.seq (.w4 166988077304975210 65233825225836650 298583496035473554 146582580351802906) (.w4 321800478478372942 137434179678572342 298617331586109278 5001156686060845)) (.seq (.w4 76219835453510 262413961248576406 136727752008475358 137997580665558634) (.w4 298576636815287466 89442898009853734 35827511462530906 75054118863048514))) (.seq (.seq (.w4 67767409347200918 83248769191053122 316593788350435986 146446752013947042) (.w4 131805139779653714 68334425471684278 103935406157795118 148974756883669542)) (.seq (.w4 299419021554681942 48485531595113766 287460552656095958 45670584407891890) (.seq (.w4 146441572275523502 330245045605306430 131804748863835958 136449206453995994) (.w4 321803914442508062 133351499797300730 293972994515076090 6548470151717913))))) (.seq (.seq (.seq (.w4 277042774472202850 134480960228495174 68333279782050090 330244998361058966) (.w4 131804748863835958 133912813321916086 247918906309153070 257590018366836482)) (.seq (.w4 314064009828572462 171352064672465614 106048002010713858 70722582971615610) (.w4 293934331270072286 330245054195241026 64115037781692214 53841909972012890))) (.seq (.seq (.w4 247911815318540098 285487908581843107 141090725831837006 136871435949507806) (.w4 94087505774445574 209353767892879982 95493527920252854 75789132552406854)) (.seq (.w4 98873181618767970 64107569044590414 146864042444132418 137018023288049498) (.seq (.w4 138419513955780474 138002219188161006 234935023780963258 212590190855710) (.w4 136871856853819382 209033450 0 0))))))))
def a13 : List (Nat × Nat) := [(2308,133594973906428711325130899),(2181,8417796741530788350125484190982291),(635,596749668226199698299623301267),(1926,38053350333359783091355205227795849245),(1611,1918076441217137820399992068883726071566147596),(1635,626468691908126122621883637907),(2121,512567628975369814973275693203),(2075,45196733727449788075962689902648369164),(2088,512567628975356299226524049535),(1594,470587018532476985642684490121235290078239636656036201848468948863193215625327360351479627783)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 65937641659768605 263254464990221050 52147785829259110 146441572287579294) (.w4 132227399489359934 45814263757737698 138276555909304118 247913310137949138)) (.seq (.w4 319974688014374759 136727752008475358 64675307737519722 79449565802860390) (.w4 105626626845116686 85359359086889870 75929870040762186 99858344037255266))) (.seq (.seq (.w4 298577289796456298 147004500706004830 138278793661321286 137018023354375122) (.w4 89477880689657722 197672680954206837 138840910363825786 154182460559659134)) (.seq (.w4 75507653315857870 76070620473134458 75929878651541922 65375477613402186) (.w4 131803696689645670 321800478476800078 70709398444934 296330776980430174)))) (.seq (.seq (.seq (.w4 308148903317144738 330242455635428998 138135238669307618 138276637578563674) (.w4 12456352325770194 247918906309151178 296329819165204711 133076407140161086)) (.seq (.w4 137856864538925682 146444402731325586 148693685627457606 88174091829842054) (.w4 109989261355583302 75648395120807374 166987347129600442 321800478423190286))) (.seq (.seq (.w4 147004788508269446 153335273880197195 57104599057367062 150663323224182253) (.w4 221315483721599390 134476063969054810 148834423115288642 321803914442510162)) (.seq (.w4 245802183211948934 138140010373615099 247913086502633542 152354544118568559) (.seq (.w4 58762602474049246 96198280487312734 180921178881593190 138279111438961498) (.w4 75648395100232658 242285751780051822 75507653285845066 146863591428395658)))))) (.seq (.seq (.seq (.seq (.w4 137995836866236498 137018023214523322 305159001790941050 136730694061728086) (.w4 134337250558807678 229052463596244838 136870074411455510 146864042445574218)) (.seq (.w4 250587317950550138 67347069636256698 258187119924321158 202036311852126714) (.w4 300265486675544026 72553497608133350 166987334244305774 99576259241512610))) (.seq (.seq (.w4 321800478423189962 138103603007134598 138706027062953430 247918906414010202) (.w4 57042911346107562 56366702028062906 93242814558965574 180922106554944074)) (.seq (.w4 138283745772642534 67347069636254674 72553317097869026 166987334244305942) (.w4 321800478423190286 147004788508269446 137544875085470438 133490570805185114)))) (.seq (.seq (.seq (.w4 67347069628387154 93242426960747398 45814285318425202 67347069562064730) (.w4 75789136868738974 75648395120807258 87611390811900782 99576869060806474)) (.seq (.w4 247918906309151214 125929353936047778 57105977652485045 43847606746287914) (.w4 136871435948985898 93945144749662822 250587317950549706 67347069636256698))) (.seq (.seq (.w4 247913322866740962 304488448901286511 102812684687972614 86486053580248086) (.w4 110693623254288798 161922322480697194 128711109853255278 70723261589687674)) (.seq (.w4 65656046330776430 75930196458407742 99576869060544610 89442721920387530) (.seq (.w4 146864102573674146 321800478478504066 154185484140875574 11893484127160815) (.w4 176840831250793758 42998569060473666 237494513874436102 280566924116172494))))))) (.seq (.seq (.seq (.seq (.seq (.w4 321803914442510162 310119099385974586 247913267017483726 242529805692380330) (.w4 180778787942371058 211108661365730 237501132535697198 2885180790607702)) (.seq (.w4 52293441004310158 321803914442510162 137150737671726250 247913309967419886) (.w4 326727772470420079 59039790883741986 633342320248458 33003952514601482))) (.seq (.seq (.w4 211741254213108478 96335092132548422 310122449524427462 233697243094650546) (.w4 137018023354371922 89442859420288890 117590219758440294 46514906267814579)) (.seq (.w4 264520896268665170 175886957636427042 91833201975693657 146439871415263738) (.w4 78886013369946242 138134925133285714 151513194367615342 242284411608044422)))) (.seq (.seq (.seq (.w4 289150540834472674 131239797520270506 138278793661057714 137018023354375122) (.w4 89442859420288890 247913309967421282 57036808244367034 137578095386100602)) (.seq (.w4 242284411689828614 67347069636251474 250587317951071454 297985272535262138) (.w4 775368355680978 169553830557057026 2467121724985133 321800478461984850))) (.seq (.seq (.w4 132367109547858822 135182234062098550 221315419251479570 277468453154131758) (.w4 289154264680566614 106754373735354162 115055055019117590 65233825221250202)) (.seq (.w4 87189543440025410 146722420145326514 138279064243998786 67347069636254674) (.seq (.w4 138558786865270498 180922274098252650 137996227746926430 285875964431508410) (.w4 178389424663760822 39056136981124002 237500853119025154 52284722386378450)))))) (.seq (.seq (.seq (.seq (.w4 219482026774274571 60311251776243386 285944480748737234 38358905127243713) (.w4 59047989090550078 58196822062995102 153338181823037458 42996808382882206)) (.seq (.w4 9226244734386546 55811139407515678 158121529580392262 96339005100333798) (.w4 136589690390384478 137996244901237782 330250337101877082 137152773421338422))) (.seq (.seq (.w4 247913322852190702 31315832988011187 306006424418189498 52569676129704634) (.w4 146301152619726286 247918906309152898 65375739565246270 65657678400523122)) (.seq (.w4 198657717800110970 146444707591033114 148412154815385726 65520866713997138) (.seq (.w4 103092205329517430 103373688910318510 137852651406661135 306039584953274182) (.w4 242288410262572886 148693642677131962 321803914442510162 134054512927909034))))) (.seq (.seq (.seq (.w4 95493527678422882 198655189009893186 260125410698923878 193870097258053894) (.w4 147007700642633906 321803914442510162 138558112555279530 310088696391867270)) (.seq (.w4 136728559654735538 289154526670688066 148693625485599226 321803914442510162) (.w4 134054512927909034 138841760741134138 289187919912177502 279717237780849033))) (.seq (.seq (.w4 141090601518433614 138704141585026902 134054512927909034 103092205315886906) (.w4 65656712030783294 229054439194823546 146864046703841830 138559207705348118)) (.seq (.w4 138425140473565018 240774223918077454 238342976156666169 117308598738422974) (.seq (.w4 221315543867657654 172898974553932974 9226244862450210 245801964256563022) (.w4 148552905188776634 148834384460582974 137018023183454034 7347740149626))))))))
def a14 : List (Nat × Nat) := [(2121,34397831323518802038551897387459305598),(405,387963106954187218096473994670160381943828),(635,7637852859360699736211),(1204,47358858834008181166998888432376700960),(2178,12656108390051261696659408654978097254148344364662260014243869),(2031,1544872251680566573933932546108421439949239373456996556829),(684,40924811419456933871517836216864686765705018441788),(1848,22654702791034485537396105559264904343961106333721),(1411,135711332176701039805071507),(1710,11280553703514024871937876408186658899535465463996264678027046047863328600718928511774839043669038778804086822244183764623385)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 89442859439037113 83390425870962530 115056072947730962 65656712030914370) (.w4 65235732238109562 163473582911458158 146728652286528542 103232947083743310)) (.seq (.w4 138417302155758258 250587317911754254 247913322852197306 249889381504289459) (.w4 633325176684930 32863210731143182 30082919484299694 326305323650716505))) (.seq (.seq (.w4 247911141007369386 205126501130931874 144893558682493514 152634129137996218) (.w4 24423411126573150 137018023072307466 23714926193346426 178849729075283438)) (.seq (.w4 138700993191549673 67347069360604094 321800478565534170 174313336284748678) (.w4 137018023066797138 256075882530277242 294638349426529991 326732037239676194)))) (.seq (.seq (.seq (.w4 9226120303027370 77934391791414 72871308050110150 159105687069459977) (.w4 137712510706058986 261704402673405802 153060065208897346 238909894693687546)) (.seq (.w4 137997576523817146 132232690985930586 67347069337276118 1619711760735562) (.w4 54536315768340486 29484922570475274 39341447324696586 256079425659928590))) (.seq (.seq (.w4 2467778989949431 144754431954718350 137008226541830646 11196196037789562) (.w4 146586145229307906 202600952836624086 154888415800790214 206677041127425854)) (.seq (.w4 260435403064675634 168538551916367102 100420392195133278 116603987791514386) (.seq (.w4 242283741639805402 151226681397548870 174870987302703122 45248522230112702) (.w4 39337792311594994 13440436580844190 148834431705088374 321803914442510162)))))) (.seq (.seq (.seq (.seq (.w4 256079503079580842 138135900090204422 38351143940332422 263818681836963514) (.w4 72797006068387910 263812960952190250 321803914442510406 9222327848608938)) (.seq (.w4 17705304808296246 185572319101130141 3065698526629750 285916013757138097) (.w4 250587317948974358 67347069636256698 256079503084162018 48485364196904790))) (.seq (.seq (.w4 274088137785647039 53841676804522742 288867858887935774 219480712504351294) (.w4 137995832722526042 256079503056511930 136733863786254778 152356326368546646)) (.seq (.w4 13158961659184030 13440445206954654 326722497976928010 145175136747716870) (.seq (.w4 326581343911743426 247919163941392182 11338710582530026 39059070392672767) (.w4 326414146310054070 137434394492471882 229473572160474770 89298333950091262))))) (.seq (.seq (.seq (.w4 310544004839571458 143630601950134822 137997756776910826 250446383072748474) (.w4 138138339512622190 247911141007360966 48203884733703235 229512046578572406)) (.seq (.w4 127723499204977617 117595919075972134 12178029937756946 137437160448525618) (.w4 191199924587925138 11612146534383630 107032086108774030 179932885335475830))) (.seq (.seq (.w4 637491258396666 310544004999881214 19355826452374562 146445351981613114) (.w4 321803914442510162 133356585142920362 137008982277161222 326626492803123066)) (.seq (.w4 205134829979763005 9222328031715594 151370734373769014 68478749378842862) (.seq (.w4 137997310044211690 86871991960937402 310539267486583222 88174830458178106) (.w4 117588999830308470 35678033610346314 295764068955000534 137997597857489986))))))) (.seq (.seq (.seq (.seq (.seq (.w4 256079503264392122 33992319085379846 326624091748241206 127728747648066193) (.w4 132366122641857254 128427513080514982 65516764817459638 155447362735376194)) (.seq (.w4 78893324527143466 12458856218823242 137434394492471754 133631334001083374) (.w4 148412171995779142 137017765485154438 250447065895864186 85223327804791918))) (.seq (.seq (.w4 125611715335882558 123499660917548078 113652275861327618 326022616126654278) (.w4 136307815943442006 321800478476406850 269762169387424646 137862125977673345)) (.seq (.w4 247918906309151506 94085839423447935 310963653164993382 224972455110318822) (.w4 223001692180385342 147987459783853894 123640793449433758 129129667286999614)))) (.seq (.seq (.seq (.w4 148552905188773738 137012486978867270 256079503100413818 321800478469065402) (.w4 9083973078457222 296891622233283862 192462554871562934 133916215160939506)) (.seq (.w4 136729195183935774 137995162601857670 256079503054939066 219484320125881566) (.w4 209880671362158402 277323223195648258 116886708202184950 219481227813916426))) (.seq (.seq (.w4 118856324508749634 95352571146733386 133913775439553706 321803914442507570) (.w4 115905136586853298 173923916948377022 277359150403224189 63828550695718753)) (.seq (.w4 185285007305803098 49196215542154418 492604853519554 250587317834547590) (.seq (.w4 137996055952172202 250446533188723642 277152954572803906 123220745731512178) (.w4 65233829572447598 118997173615396674 132368201470121326 94931630055688946)))))) (.seq (.seq (.seq (.seq (.w4 123783927641475726 148834384462418002 96624100682174750 138276010512813902) (.w4 321800478629501906 173923916882710326 36522806501514949 135464701016448711)) (.seq (.w4 130256091147606218 247918906309151210 53841092829088738 223284249398806302) (.w4 229478008960913426 38493010928535306 13721911557554198 136171978934124926))) (.seq (.seq (.w4 201046510828588874 147004354627837486 46799301847093334 107034903839313754) (.w4 67347069618294574 247918906309151418 148698495914544434 221311699823823518)) (.seq (.w4 250446829565973326 173920824580709486 152635048258641781 181347497478922070) (.seq (.w4 43700358128011018 38355503247459430 247913249930149890 171736156086017134) (.w4 45256931580514206 39062648374624262 62140259252903418 131805195646605914))))) (.seq (.seq (.seq (.w4 40462051537262450 71848400066938 136729736386910822 330248331243494350) (.w4 321803914442507570 237396524130963254 152636263911595185 211640442835506010)) (.seq (.w4 290701895956762561 39342585620402190 63120769970275530 4855862328624890) (.w4 48491067720269846 70710229796026 138276010512816742 137018023354375122))) (.seq (.seq (.w4 136729736384546682 237396773409594246 64110150154392377 321803914442510122) (.w4 246753287589665670 242284411727848206 192462748272370142 133921300155403570)) (.seq (.w4 136449017430740826 137017765485152714 250445936319465338 119139830063406190) (.seq (.w4 192741989739073706 297313005866654430 135181598221472026 313079113514422410) (.w4 4581794713430 0 0 0))))))))
def a15 : List (Nat × Nat) := [(684,2765574191652161814660900808762215338907238460),(213,16991305835236320315768252910436124534031952109597),(1270,398119443267880095816503749088740741921445788395085855),(1134,507615868633648247196336218156),(125,33234574253325359357453618016180903940),(21,16975281679209385877517473685570030749588558518326988978126852),(517,14246222283337484512463507936710450686966184009226797233993382989177946126),(1085,149673206412961499703673637457778232848246971165704196),(2175,5776105359233707613250613805959139613210787844),(2031,116742376931540520460478194486431988625608791549853700),(1630,3925388531665134277569165694635810841514213392),(413,5172579012158380742421300078846006),(2320,4056900388894957170399266344263684),(560,7379458818639179243551),(1916,2843689412965911220403490726043086913693523973),(2271,631411989510774883623613128762),(1598,4158389201287824317598396687048708),(1970,6125718541824039796541887879659534),(1969,708146135181018224591154421764),(1235,344399820848326674881744873247879102455812),(287,89061257548752138233379957467829755933),(1503,29781285234702442675808759444469250493081362604048),(1686,279064775003155379015784226854561055498256),(1230,82417267700863649084541820187844812927),(2243,41543263436608969935924401047902085151),(1066,258733536332038442239277874215607616817662370192600155445251791541308572012608858899613999133)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137997645103567017 131810478520864602 67347069636251430 138418895457814426) (.w4 150139530629290886 237359647538220901 315746545969335602 138418895497536218)) (.seq (.w4 250446382998556506 137432848303070318 247913258598338386 196127656720371883) (.w4 65376770368669334 147003521655839082 138000754660151422 250446382996071354))) (.seq (.seq (.w4 315783826285730926 203439868502021385 148415075419491030 147427026757554310) (.w4 132928999601509219 101404472240310682 148411510551022930 197809182478930054)) (.seq (.w4 132508174343801530 147428594348921698 83529694636871782 149254105813813686) (.w4 146582627596441746 88317479218253954 107035354641272658 120122210188593526)))) (.seq (.seq (.seq (.w4 137439737364286974 256079503079575342 247913318727883730 196127115554492519) (.w4 283237706506113254 141801276653506382 306744341764181946 147708119443120910)) (.seq (.w4 250587635787960402 136449017497063250 137018023182665626 250445626975651706) (.w4 247913318555524206 126315358910388826 115901825072833038 148834431705223294))) (.seq (.seq (.w4 256079503100415650 273110731102720090 321803914577514598 137432247007645346) (.w4 136734284863441890 246756646385291110 321800478468278970 141662247565106054)) (.seq (.w4 67347069636256334 273138687977528198 250587318064320353 67347069636256698) (.seq (.w4 129977754833099654 134478847273273970 159669315629680790 233982364524024318) (.w4 59188448463095678 9220713037498006 95633436429586534 85219691033594818)))))) (.seq (.seq (.seq (.seq (.w4 138417310575822622 117168196326070418 146441550778797322 250587317960511558) (.w4 133916214916091702 155590024427278050 321800478467230186 196826695853120390)) (.seq (.w4 13019405289591994 6551691417784631 137012096087429566 138000501201241978) (.w4 44653120571253690 59326093385729730 139264029231878386 144752919891482014))) (.seq (.seq (.w4 179514997916504994 148131079437746474 3170680287858414 71848396128574) (.w4 67347069337276726 138276010419233962 247916900730608594 217503718473819)) (.seq (.w4 183732793207620674 247913623500562826 63232715114749038 136450520739022194) (.w4 23578659912455195 13440836012802058 168150763656648562 272822900492540373)))) (.seq (.seq (.seq (.w4 118857140519505762 65236200336590614 53982166332809954 194292228125429782) (.w4 38493522020468490 13721911557554198 148693625373131134 247918906414010202)) (.seq (.w4 136306312741067726 254109048500227806 84658545186244850 67488953667749838) (.w4 82968793205772882 95633672461421194 105908587199139326 113508789494941658))) (.seq (.seq (.w4 224838263093790534 184445818102157458 147004775626510394 148693646972227710) (.w4 154181940963512454 96620445558580394 131382532178251598 247918906309151210)) (.seq (.w4 89340935659785186 59751664479307141 89306253828231398 277186806332464714) (.seq (.w4 136452809886737442 36526508690181918 138276010448457526 136311823356730322) (.w4 221133102550839 261983236154917122 141375112889179846 45811991802061947))))))) (.seq (.seq (.seq (.seq (.seq (.w4 72833293217080355 152773810015113022 263672283733626670 250446572046849426) (.w4 138142097634428210 23575348230291458 775557289541646 211887682513600902)) (.seq (.w4 146444054636731670 250587318128024198 40329105337689018 229443757550534662) (.w4 298298769608479262 261983111796170582 270431101860256878 321803914442515578))) (.seq (.seq (.w4 212422650567558 13440445210231158 211915891851068790 211884611735592973) (.w4 82936032172638214 94935761827734498 65376894944483454 64109772178131270)) (.seq (.w4 143345313130549034 314198433531628698 149256764422033230 53977287392827538) (.w4 144752928496748178 39338063075413762 211121265640518 146437758225678726)))) (.seq (.seq (.seq (.w4 148693646972227666 250447065793499270 136164948187487342 147285799539773114) (.w4 250587318128021334 196933397959091130 126037174795442802 95633114115804210)) (.seq (.w4 148412154815515286 152216184848093314 147286104580497238 637534466147542) (.w4 168112757627492230 136168062048214862 321803914442507570 165017236168743814))) (.seq (.seq (.w4 65233825225836870 147291121042266258 3733759051501362 141379132853653138) (.w4 146445815583675646 131664131710324806 138276010509012802 137156935481629650)) (.seq (.w4 27100587658812294 61718707987618482 174873027303772426 23574729770342418) (.seq (.w4 492591957213958 13159365342986246 143623987707316534 137715818053181262) (.w4 133633253910056626 147006317482412682 136171167301832790 136308962733657758)))))) (.seq (.seq (.seq (.seq (.w4 321800478468278970 275044842890006338 141234259433821006 22314285955089066) (.w4 138278621802731786 219481227933850578 323740078285459266 58621297935194954)) (.seq (.w4 144612427372371282 154043024432631746 65656037721836706 95352571175044926) (.w4 148412171995908746 148975336685637454 143623721662484226 250587317864173550))) (.seq (.seq (.w4 39336413841531834 306179639463807883 103938709016880238 39342744555298698) (.w4 11330542532231838 13440436580845246 137856387914465654 270431209318846178)) (.seq (.w4 250587317864173554 216841571029689274 98591487534894921 96619024088499546) (.seq (.w4 63828683788321970 272258022117803806 70392406417734 11188993249448206) (.w4 3733759235787746 272826989472456550 12742513116388874 45247388323487430))))) (.seq (.seq (.seq (.w4 136449206309687278 135182448650030750 250587317865615010 137431272174855098) (.w4 219343573060524934 177823811581708818 96617898626980582 115619413837292546)) (.seq (.w4 138419548321942006 314198399170316046 21041871600682746 288726223683649542) (.w4 270576147421400918 139827009107595198 147145521708339070 321803914442510162))) (.seq (.seq (.w4 247913292780998438 323733025951518466 82546078178545418 294641325805342974) (.w4 9083102162392298 261989300775361158 1620416276800634 211129855181946)) (.seq (.w4 219480514682356090 250448976974782150 146445171370296334 321803914442510162) (.seq (.w4 247913279901863718 216845410638434442 145452763468996145 291537713698377470) (.w4 161786691606351150 323774007345745526 53836313503929706 179671306))))))))
def a16 : List (Nat × Nat) := [(1066,4056900388896322391591956770971664),(1240,380176406562088995913338841976724413625580219523891244),(2012,2787917132695160918486547519220044334729781264),(1049,133595638245927690588807226),(1105,344407298546938269186730508444853413986320),(1101,85405495192075294861147771240028823578),(966,3836072581278970928070521868570281660823994389),(22,300843677882401979067225665687739802419231),(1489,110010061261796893234296571552782826317258984796512260),(1286,21270224100666820622422817057555087389),(1194,304561662741657673696010280967),(2334,2981828677826545925301107433906182),(2312,106390158162085375174246429),(1505,47690111194697346757487824974070915078),(1399,73611132335260190402876861383189880956),(2003,344404639441820450379524536963322759036957),(1540,5071184293184092844484093173555229),(1370,230472070545194761577047089839120193919779831562136419972272858248180527951999644713993266042569583219388706603127624538483321243128263526360778617156370436)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 250587640081093993 118856161262768266 200062366353789230 146440266534815622) (.w4 136727210890432306 137434639332870278 75654665837288166 135181873084958530)) (.seq (.w4 65657248949537714 147004797063989922 318845330523099262 321800478467623674) (.w4 261953537758662478 23297146027442718 57597503253053610 161223496962736130))) (.seq (.seq (.w4 138560096762011790 137574431977186290 324471351029993318 211451997127750) (.w4 138279059992150654 133916266515602386 134055367559547406 242280327087853222)) (.seq (.w4 135181873248277930 136734491085573042 65374872041490566 105205982114024090) (.w4 98870986909222730 148552905189429070 216810286395887678 247913280073174866)))) (.seq (.seq (.seq (.w4 219343573038239814 146719903237214054 247918906309152854 138698077119881131) (.w4 115619383744859998 132364190067793174 173740431543698050 91693267662741418)) (.seq (.w4 23014782206284654 24285237772354566 76779693811368006 166988244898352806) (.w4 91975644603293202 90567784351991910 133913710948583234 318843689798535834))) (.seq (.seq (.w4 146301152620251790 148834384460845126 137434321583148890 98872211024580746) (.w4 321800478541811514 305438745895833422 5982827406627462 275495572854472710)) (.seq (.w4 138133920105041566 250587317951202582 46908644121584570 143489692950662898) (.seq (.w4 11610857857683394 176841312294866958 138275980449615518 115236384475519954) (.w4 132505000305042373 75509573137900487 76634437959878658 96198271861854002)))))) (.seq (.seq (.seq (.seq (.w4 492935790399310 275779105041490886 137434162453741722 110693082082779802) (.w4 147004775637258042 131664131708620870 71556324200086 138698192788329290)) (.seq (.w4 138847352938631002 106898117611822246 74985540046491478 47507954087959909) (.w4 322500231609385510 74950763754889850 250445876019269470 321803914442510406))) (.seq (.seq (.w4 38918131163008670 2468208183412030 133497382758453094 3593780668767510) (.w4 322227796747715738 48906283646386498 138284424296465766 38917933771856850)) (.seq (.w4 2466979984506882 74985892233809766 211752789548341 133493525716730026) (.seq (.w4 138698192788328118 247918906414010202 21182166973188179 64390915581772098) (.w4 138704669666512738 173740431566111826 166852287827215718 211288770940566))))) (.seq (.seq (.seq (.w4 138278656209003526 74985462805896146 146441263121113593 35542676621594754) (.w4 300687218263106023 238868904415265962 262550442469167090 137438178533645598)) (.seq (.w4 262307489234751558 21611276854165837 200061567384358638 137291492311106002) (.w4 309555737213994818 275355595508748594 106893668145629086 137714662522294110))) (.seq (.seq (.w4 40184571003740646 38914905541771306 55104028828304762 138284424459919998) (.w4 138002597190376402 137852659882992570 5986435182828422 131382489393594374)) (.seq (.w4 227647072076005446 247913559082738298 263812424345356291 269027781509972286) (.seq (.w4 72132178600723730 148412154815515090 14988604916436638 129693167018119002) (.w4 247918906309152606 72164184406819086 285070098429182993 143629897708408882))))))) (.seq (.seq (.seq (.seq (.seq (.w4 38919664521253106 40180598044165142 24281466842320962 19074403010157870) (.w4 21045174574941207 131667485975576578 19070670555910002 230460804840195095)) (.seq (.w4 147007236770040490 233521610034712662 291370473183715226 144756712517865246) (.w4 494447637630722 9645175977878470 19071052983373734 211288924036374))) (.seq (.seq (.w4 96057568525493254 132508436379275066 250587317835992726 138841739275206726) (.w4 262828000685133650 138138339640545090 59462776410151814 302093600966742663)) (.seq (.w4 131665012329620090 321803914442506666 166887042530873154 138706284593876793) (.w4 166844294811419622 138841743606616154 250587317835992758 262828000513827770)))) (.seq (.seq (.seq (.w4 166883950256656194 19075738799120525 261983541133516690 5990579582337030) (.w4 45676949314535590 262832351312023466 250587317835993158 137430898263139258)) (.seq (.w4 241439345800878982 260861167609776810 132508363461824346 137997344446024446) (.w4 147286044448859066 247913279905140566 3739054774191239 4996346317835922))) (.seq (.seq (.w4 40743857214128306 138278591675040434 138841739275213778 139545474169114450) (.w4 247913279905140566 162771514586202255 45247388164886274 271556757163548202)) (.seq (.w4 250587317960511266 137997344446024446 138138339633603514 59462948224700338) (.seq (.w4 59504338915102434 286335387338611709 138985835474262926 40184880236662642) (.w4 46514025559426290 204563229970898814 132511911114511550 42291900035469234)))))) (.seq (.seq (.seq (.seq (.w4 261003098868876738 49189566933042150 492604851553474 270428327278608722) (.w4 5000353497031702 321803914442510146 139545426748182378 247913400161210246)) (.seq (.w4 42291899797049058 132364232919156162 324612320459424354 68471483177041934) (.w4 136734499389377506 311383091030727926 250587317950549862 138982313585222586))) (.seq (.seq (.w4 141797286698094462 247913400161210458 218256912970223330 196966614069355373) (.w4 96623215800820286 147003895235546914 147285799739134038 98732053349601110)) (.seq (.w4 247918906309152590 136169531020318779 165864415184364262 87330856475757878) (.seq (.w4 65375829727447502 136307206196239946 218217712936361902 138279120080408226) (.w4 141656523432467410 141375022700502538 134054366811456594 137997314344816926))))) (.seq (.seq (.seq (.w4 221281176718091194 65516215046315598 75930187868473162 246929019442759782) (.w4 283946208650659974 137150776454352746 146441404732348474 137997589267288146)) (.seq (.w4 131669741032509274 138138339635957582 134053770001846194 138701482984511547) (.w4 221313825969217354 76777395947112262 147004775628344058 138278793661321286))) (.seq (.seq (.w4 270572148842372050 247913400161210458 123788152757781882 137855318466043438) (.w4 272299421480062802 247913292773660689 23996263781799955 118861512884031294)) (.seq (.w4 216815440278522382 116187105343377226 63828675198519798 96624998224299806) (.seq (.w4 153623363087437602 5004846186826722 148693625564106562 321803914442510162) (.w4 141656489073512094 6660672524222 0 0))))))))
def a17 : List (Nat × Nat) := [(159,5798430612073674132673516065749224933935906820),(2026,1079558977268666997410126733341),(747,41543141729768320818596632387702202372),(1833,2810166145335535743356785758553066873655795716),(2289,1302339218269026058744021491716),(2291,5517179395884170184523252534222859),(2305,86071001665502474212134384076427763716),(532,343037860389939986500981474183188001726468),(818,10912567792656830198039667954311294),(2169,6369137167626810410873992784355354),(1863,135770498511779063408912984102609815217809570304609320866467069956),(2207,1569464769193608122846244399375231329441732019743805808644),(512,347122412090663411607093660721005363077131),(682,2843689416455175256830266154867059573300117562),(2022,284384287940399520652381200373214223030266462487396356),(1185,34397831303702994889494710516229218308),(66,46954665230517000784957360770168502106713695166469),(1540,5132031521995047855755934927413277),(1550,5731751615669644102451208173729827856677314565)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 141375022700501049 119246497469635462 187820257832668482 3879653797104870) (.w4 187818350784881179 137152807847531358 256076054360563510 250450076728103134)) (.seq (.w4 146301152529291322 138278793663156294 141797226738162642 247913400161210458) (.w4 281158775061911611 187823711005381469 148552651739303542 147286323628281918))) (.seq (.seq (.w4 137995845502438138 187857078721913786 41026977400298377 17100281330869138) (.w4 144326927984033802 288582952210728226 330242099249094474 35121964226646974)) (.seq (.w4 136728813016778006 137152820695342902 151930209874418706 321803914442510162) (.w4 139404689259826846 141797286698094462 247913400161213962 218213477862015294)))) (.seq (.seq (.seq (.w4 305611475300553495 281836155667285386 95497139811063558 75648712891762502) (.w4 24001374706274954 270427421157560122 147004775623500970 138278793661321286)) (.seq (.w4 141797226738162642 247913400161210458 250449019875164686 230184457032667926) (.w4 136841359330707590 92544229505566870 137575123484608310 134619631744655274))) (.seq (.seq (.w4 127725651080975118 118856504854908654 129130225517136398 138839523040764478) (.w4 123785237494434458 148556714796324614 96620990937763974 260861167641759546)) (.seq (.w4 138278845186774142 218213477852847058 132650329310695294 137856684267343962) (.seq (.w4 247918906309152438 181340260246784527 141376435879878670 138526502674173882) (.w4 137292965445573078 286055836486147694 153060610726101538 136172318396059878)))))) (.seq (.seq (.seq (.seq (.w4 95633672587774602 221311691217112370 137713060634239482 133633266794696554) (.w4 305897116610791950 147004775627951074 148834431705747526 270572148674596534)) (.seq (.w4 132649397198196826 96621532291731742 131665553448963942 11196277642301314) (.w4 137856628507344898 305935681196986194 311108260339195425 305896940314891394))) (.seq (.seq (.w4 250447993620860774 250587317950550806 137856413678379962 138138107705757562) (.w4 11188808796278706 272789684384235522 166991947049930482 321800478476669010)) (.seq (.w4 204532389106618170 117451565227249342 87615840584011622 65656037730753358) (.w4 75648717196429122 68617898741273726 148834367280582458 141375022700498590)))) (.seq (.seq (.seq (.w4 154187739064503030 204604689409450682 272539338112049893 281554156721995782) (.w4 88318059100578370 272823630628456346 148552656098755890 138982811817283654)) (.seq (.w4 48492321945096122 241439183635286774 118996937380137394 260861167585920834) (.w4 131660562644540934 11196277642301314 137997365995700226 312793773134783418))) (.seq (.seq (.w4 138138339664138050 222970735247953842 227084436577393502 241438750005988950) (.w4 270435044725820090 137439703087388342 70710213677846 139686271615965242)) (.seq (.w4 147145577550385022 250587317950550150 247913292781003706 147427035507494787) (.seq (.w4 227083710877341150 147145530295782074 137855391497133010 117593737405468498) (.w4 87616092803928154 95780328414973742 123923582803838766 147145530215696686))))))) (.seq (.seq (.seq (.seq (.seq (.w4 256079503190200154 321800478468279038 50352923244043142 496994324123585) (.w4 297035688332038386 105768330757348470 107034946678232114 45815449126110290)) (.seq (.w4 199076284806370355 181874095759233330 237494513747297638 209069763100874514) (.w4 250445949225340754 138275980445686894 138697866668219346 129693204535155590))) (.seq (.seq (.w4 148273595028147982 147289347448442706 116780558171441114 209071090257301341) (.w4 88315413385776374 310541440716441498 147007077832920754 139686001033154646)) (.seq (.w4 132649294118718206 118856040944831758 128426207356062134 146582589011461958) (.w4 306035659248312850 146445609542550934 148696722331999186 256079503094124666)))) (.seq (.seq (.seq (.w4 641759588748958 61152309159723022 185845698061729814 138417293383636754) (.w4 88315413309101878 137997116784052122 132653335677963934 138275980445682958)) (.seq (.w4 138697866668219346 306035659256699782 221311699827495042 147289596490092610) (.w4 276483019009396806 74946764875047946 136735946905815698 95637894480202998))) (.seq (.seq (.w4 138698330431096646 146441851441713246 131664410881232978 256079503208681346) (.w4 321800478468279038 264766900143987590 11188632740103466 266072217032917250)) (.seq (.w4 141093354435714378 94793322589029650 80295764627626614 235807807245850022) (.seq (.w4 67063592998997422 119277381562337098 149682056480230730 86490194080242282) (.w4 120967777672435278 65241955614264470 136728559730363374 88457469428703230)))))) (.seq (.seq (.seq (.seq (.w4 146438428489355102 148834423115288702 132508363461824346 136449700349022082) (.w4 321800478468279038 256079503066336954 247913584844800082 123647613951975423)) (.seq (.w4 288164240187791670 250587588541878366 99016637984214686 247918906309152590) (.w4 123647613951971423 147004539367397686 137855391586914390 288202757664214866))) (.seq (.seq (.w4 127158681050877745 192745344044830450 137997065253751286 136730694137619386) (.w4 276308228890893190 101546274874399110 138278793662761110 101584848105053138)) (.seq (.w4 136873033636322989 250587317950550078 238312186630579130 69884596224461390) (.seq (.w4 255935269459662998 109286420115165506 65658236710750190 119700873920580486) (.w4 149682056338149150 237922859616112794 148552905191395882 148834431705747526))))) (.seq (.seq (.seq (.w4 136308464484815134 331934552644067326 83250693398269182 113367287521282710) (.w4 65235732241124718 136729208078931050 148417502041935462 247458950847598430)) (.seq (.w4 65234735914620590 89724106738963562 2893912718118750 250587317960249174) (.w4 137855391476944542 166848465305669458 237959474148740994 148551294526102133))) (.seq (.seq (.w4 92682908726038662 70023147664509554 148834358692616342 247913258598338386) (.w4 141938170227366039 310403533645619594 38915094538683766 70383777284106)) (.seq (.w4 11188984670126406 221452798139112618 232431189812121230 128010110954311218) (.seq (.w4 109988393768127854 65375730940185542 198654596319874354 148412150510460134) (.w4 131667567674462338 99012987172363782 3903351230290 0))))))))
def a18 : List (Nat × Nat) := [(2182,3579024160510886158341),(1997,3579024160510684831749),(1334,510093261013245705652051869754),(1310,2576168105446425338857883364212741),(1311,68791747735890797765179835512424480773),(992,7379359690517901451269),(357,347127064490122612296643751811484754378783),(1047,631409872783547158489712549917),(2047,631411989473881385029088542778),(1690,5172527017770036387223082205814813),(1454,151729304089142403527811219),(908,78813595602589978644228085765118080831585315887838541331116008980901245651786847575222139328362562800366658336702468)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136729736384548401 123922573405789062 123962357795196166 138424677517697545) (.w4 45814212387347566 247918906414010202 95496713528771558 118997744795847342)) (.seq (.w4 260297513285782978 137855391479434162 237919990591721298 250446623438737198) (.w4 138275980447915118 135601641924402130 247913584844148274 254809398706278182))) (.seq (.seq (.w4 65939621549117254 241578044277590702 201048027001064082 95634372557999398) (.w4 70723910166449566 136171957508048734 306040529845028670 146582580351803042)) (.seq (.w4 132508363366928470 321800478468279038 136733730679099482 135604729836278406) (.w4 147426713206852862 256079503083903878 137997009393749606 166848465133970362)))) (.seq (.seq (.seq (.w4 256079503086915678 190738384375975718 232435158302268902 65374588483997246) (.w4 95774775021864778 123642404111059606 224978287677086006 147285048005562214)) (.seq (.w4 147427610863278698 146301105365781246 137862190415286358 256079503086918534) (.w4 23574729904392959 219208660420075342 36523334635946366 216810325169870942))) (.seq (.seq (.w4 137995802507939650 256079503208681122 250587317951333682 219237875018048442) (.w4 137430434678511497 41736785015414038 263821911780957914 132792509802152006)) (.seq (.w4 250587317950550086 131804920830698426 303190424866987526 119247957752480434) (.seq (.w4 149539862839627074 318848895496428958 266068415863262466 310963696290301090) (.w4 148412154815516462 139685975367946074 256079503208681122 137855318431305578)))))) (.seq (.seq (.seq (.seq (.w4 219206203998015314 328838856124046731 312931405272129514 280845882173104890) (.w4 250587317950686054 132649319998623394 321800478468279030 148273164462168966)) (.seq (.w4 92964483546550386 148834423064955466 147289347448442706 161183275484646742) (.w4 319548798914200282 38352264849594746 241575901031498326 36387884423647038))) (.seq (.seq (.w4 136167559512395594 65516219397247830 173182541240539282 87330856475757414) (.w4 65375705175493938 107040440047830846 68478402506329822 147004775624149750)) (.seq (.w4 148693646972227710 154186171395673986 138838960577649614 96623933073984254) (.w4 247918906309152590 120162750441396310 238627294209318165 137716071339459046)))) (.seq (.seq (.seq (.w4 137292428647400106 107036166579493242 132508556639145694 46803029804388174) (.w4 131388266055798618 173923916947981326 213291295114988049 138416382901947678)) (.seq (.w4 149397407431332002 307863344115557490 42856066457210710 775230877008542) (.w4 13440848897441806 277189181351330166 266067887618332690 250587317958545474))) (.seq (.seq (.w4 270431106241728158 99013060281703374 321800478468278970 173854103404485510) (.w4 18789174142371190 492604960212038 13440849188683782 216814559783485814)) (.seq (.w4 139689604510715714 138845785280679586 266068196856892158 216848851068063570) (.seq (.w4 92819485451945925 146300821974747722 131386011264290642 182331311277905999) (.w4 30752818444050154 71152622441542 56372607770103614 147708149613659146))))))) (.seq (.seq (.seq (.seq (.seq (.w4 215124004848208542 111115943030362990 70723253011418062 245940751679162206) (.w4 147285868324922074 132648095758230266 148552887994882066 139686499259060294)) (.seq (.w4 250447065916837538 99013060086799470 137855318572470106 129975299018659926) (.w4 138001227089383262 277857677101704122 130259235011764870 247918906309156234))) (.seq (.seq (.w4 99017075960385410 274939078144335243 138277603947912586 131667486241004498) (.w4 290132245690223359 140953003514731894 10492938225125046 41737897611435962)) (.seq (.w4 35115397184160170 63544580165410602 232291135168480951 136728812905501322) (.w4 280567826059560630 147004775629791018 131667567674462286 137151699746885302)))) (.seq (.seq (.seq (.w4 137862190415284990 140991344673488978 52425983599124833 138416382925145886) (.w4 95497474891256662 75507657575696914 149678890986440806 307865341067203210)) (.seq (.w4 147004775572118590 138279072834195526 2889162345618386 140951543379857238) (.w4 137996128969624314 144509781882119098 134061230412865309 252836854236775138))) (.seq (.seq (.w4 250587317860896606 256608399419188154 65375919975504498 307867819319433666) (.w4 146864042444132418 137156329730019450 321800478461202190 52011668697357190)) (.seq (.w4 253960907302314434 261991607260224462 136726927390089626 140951543379857418) (.seq (.w4 138278797862043730 98872348447284178 321800478432104250 311913761281871694) (.w4 41447931482673170 4018768808968618 105065385187711950 65374562749191974)))))) (.seq (.seq (.seq (.seq (.w4 187821782680801058 261984099568650374 312512233648623426 148693629794196430) (.w4 139689604510716038 137996128969624314 140952681377637306 221275782239162218)) (.seq (.w4 155305809178465742 166991324278491242 76775038003120622 146582627596963906) (.w4 137997649398796366 147289347276481466 96198270739778526 35123235465403562))) (.seq (.seq (.w4 138705202357011734 201047679053665630 270854392544036994 95633436255129042) (.w4 221311691217112370 146582580351803898 148834431705747534 14993037316525726)) (.seq (.w4 140949859647819566 137997292870111082 250587317914242894 20445920386819002) (.seq (.w4 261569502126215206 286902718031266366 258042187176677614 63550894049141142) (.w4 138705202215322598 133915983048543902 206254961759424226 98872322686125210))))) (.seq (.seq (.seq (.w4 99013030106959674 247918906414010202 105174496761679618 275496582204558782) (.w4 135603832173956310 139686164412829522 247913322854420570 117452418839053466)) (.seq (.w4 105345547054812078 137997314342850642 137539248705446842 156855063983098458) (.w4 138278793649786338 125088008660392914 102669060846456645 105768352226419042))) (.seq (.seq (.w4 140530571945512418 314061089250416634 136868489497484442 76774638634866230) (.w4 134620134346657446 174165543245648174 105907878488250666 65515394721843078)) (.seq (.w4 306040422517901118 147004775590595806 148693646972489798 98872348448067230) (.seq (.w4 137856581151690554 41451491855110234 138841331290015518 247918906414010202) (.w4 221313826017282747 5260421698510 0 0))))))))
def a19 : List (Nat × Nat) := [(2178,1544935106024730534955319920848021409342967250426993565725),(703,7379359690517901467677),(429,343041848378113982512953042073347474726916),(1648,42041724006830952357050500095285551134),(1001,61662596160074539835170845),(294,76774390504888064400531485),(1465,596749668410784244171030011934),(884,628946385116964651574432604172),(686,628950011894423495461956722700),(1224,15074654324576486997237583415859030626301791438952840085854867568774717452)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 75787921371894561 55101456298348350 70375258129786 305195585238929198) (.w4 138698192818734542 124486532610329274 146864042444132418 132508363461824346)) (.seq (.w4 99013008595685250 147285988784017234 247913322854420190 105732838137859810) (.w4 191479587266830866 95493622209386642 75789132552670362 76775566375979110))) (.seq (.seq (.w4 124486309214621486 140953089395852442 146582580351799146 250587635787829326) (.w4 99013008595685022 247913292958076754 152076775628115879 2467121800613678)) (.seq (.w4 247913292661063738 41486676194692994 252838181440528813 138558022401040815) (.w4 78471235700410 134618343488558138 109286420136662238 113508454504664630)))) (.seq (.seq (.seq (.w4 65375730940184394 118997199384808766 155734193647062814 4020276382605866) (.w4 89723432457018646 312515373367889510 76779943027612722 146582558878934038)) (.seq (.w4 250587317960642682 321800478467623674 247913301385482086 322504372222200571) (.w4 137438152483218082 250451897644683490 35115268342615734 250587317949366698))) (.seq (.seq (.w4 166818629172798394 98872258420874870 137152945285697366 35118304881478398) (.w4 268985597518090086 117027179462206654 280567826059565674 138697866493239082)) (.seq (.w4 250587317950550138 247912107375141818 96019417410637734 252702954543059034) (.seq (.w4 140952758597259042 137997314345078586 132508363459339194 92116442197036879) (.w4 188522068509793114 241722453905706814 117026483703325338 131804852000592158)))))) (.seq (.seq (.seq (.seq (.w4 65235453055666966 321800478466968778 186979654478568326 292100839617790554) (.w4 23158693569692842 2463647095128066 99863021313524138 250587317950549666)) (.seq (.w4 18930229541807034 133915927321448258 11612532878908119 187005975128511682) (.w4 38360906440708033 296885733843468886 33995669196839006 21076527664005658))) (.seq (.seq (.w4 83109612304931021 65234370727977466 324755385885460290 21044306833510238) (.w4 133919096904162822 132508883056005186 137430735176928974 11160823760624518)) (.seq (.w4 219480433341433590 138282835097355254 131667486241004498 138380881804329926) (.w4 65237600652559826 68330780271251262 21470101405894790 138278793660924082)))) (.seq (.seq (.seq (.w4 138137888832166866 261955285810351930 43427468990681322 131667554661237066) (.w4 24422161167745990 250587317864562770 138138159246812090 271134994576153478)) (.seq (.w4 65235002197348634 75648704304580418 131949656858234670 137151729784658886) (.w4 141090725795791542 137437534113959858 148412163405975618 321803914442510162))) (.seq (.seq (.w4 241755864456698758 231870687989664757 147287818292762050 108019649494191062) (.w4 65520054743141306 123499141104863050 75648704311658602 110692128638571030)) (.seq (.w4 129134292891799618 247918906309151506 247492908948884750 87190333846133890) (.seq (.w4 313073822114711870 136733704891862878 19360443653230494 501800394628374) (.w4 10485284343185410 141375112800174162 148412154815516502 131667567674462342))))))) (.seq (.seq (.seq (.seq (.seq (.w4 137997048108483526 9226558390477754 133356146996219706 296221435767230134) (.w4 146304966538237981 137996150460321862 29316930523571130 29911292593505986)) (.seq (.w4 136875554748700546 321800478594893974 147282063008406406 178104981594087007) (.w4 273527481468918994 180921174550056774 132367754669662822 123505295971523022))) (.seq (.seq (.w4 120967777799180034 118855976515209434 118440043416587594 135603832166222290) (.w4 154178955866345538 99716558626688802 270430672619638610 133356146996219706)) (.seq (.w4 133919285878394702 55380391968874722 139408404487668042 2472395815584482) (.w4 250587317950549806 270431291026121658 70499981369991 259599726882529726)))) (.seq (.seq (.seq (.w4 303962036182519742 211605816821092289 38915094538683766 492604843688058) (.w4 11188984670126082 240451774951883971 159816267814736870 18508321948631878)) (.seq (.w4 74807593598986 290835490725364090 151649297496613258 261984129566576850) (.w4 304917202705645870 325746346532865286 230321008112764098 228772912752696934))) (.seq (.seq (.w4 131381711784576922 133919869999456902 270427365470965850 132648125932441402) (.w4 147004775620877014 138278793661583430 131667486241004498 137853407202840246)) (.seq (.w4 229585405684551462 138423675944641122 136587706114313918 60307102662333314) (.seq (.w4 145175145479480386 141941528885137442 70933568095930 325743980116124042) (.w4 133352814051004242 241720868983210950 247918906414010202 270431106236354650)))))) (.seq (.seq (.seq (.seq (.w4 231836891969159430 221319151575304630 138387212594253890 19357252441677030) (.w4 42862560411189306 231869137636499746 132648671302322074 321803914442510162)) (.seq (.w4 147285872644394678 360096600231574 326585531489124678 11892341445565510) (.w4 231443153935598666 137856456730546022 23996383043492742 326585531724140354))) (.seq (.seq (.w4 775235211697222 231443153946214414 241720869065396046 231486236876807046) (.w4 70383796560525 141800941776732490 270427365410672510 138698192914416582)) (.seq (.w4 321803914442513110 320220034652642182 138000170533849878 137402037385241530) (.seq (.w4 164178528780097862 5981998287232322 263109088815284238 138982524048053250) (.w4 132508363364962370 138698192914416582 138275039847848662 136726545398832082))))) (.seq (.seq (.seq (.w4 291506778225711538 24282978696765982 311665261887423002 143764776964787942) (.w4 136446032327282666 250587317835992802 99860311189160006 23154695125929810)) (.seq (.w4 21462808424154430 775931176355190 38636647598719314 241720868951359502) (.w4 47260177427926906 144754049706695957 38634315543938366 492604831892066))) (.seq (.seq (.w4 137852724189921606 139404569102454630 233520119819734842 72239408153482) (.w4 297731468863406098 261987484179308826 306315463626785046 131664105931867454)) (.seq (.w4 45814259411783350 14992629396344678 2472726722318170 139443232388484910) (.seq (.w4 19351407077694741 310819063297016126 2467160219918994 138000170533454250) (.w4 45814259411783326 250587318047149926 26360159072887738 24614146))))))))
def a20 : List (Nat × Nat) := [(2155,77077691898001489510162577),(979,900800743471423517),(1328,146091433479706870494389313541),(149,236860953523611852203901943537693683343389),(173,33233681636640990023065996503361355780),(1777,4503207500849531141580656520462365),(2159,968616509305326490084797561037439164582717731823390162949),(304,1747212552287498504525396703900891517261383706466049982468),(1717,77078355985288990814478365),(1647,42373889014054674886267494318417797265),(1644,77076658875827010280988701),(187,27771876460644332734281620934890868348973433880588)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 19353605844173385 302093673762200854 11613542176325646 24418274332705086) (.w4 131664131823698182 45814259411783350 138416924099153842 138281959044620070)) (.seq (.w4 138133933167287250 330910624970381746 117027750861015506 321800478468804198) (.w4 107459906748783494 131949656858234670 110690779896290246 129691199817452310))) (.seq (.seq (.w4 2893680657501438 241720869156097878 137997636512190546 247918906414010202) (.w4 261982957247044311 138138159157937302 152071063321775962 321805804227337166)) (.seq (.w4 80998613253856134 236231101894690742 116181556270405466 197673630095180778) (.w4 82268786740762474 105626721384336258 103795888440412338 119700861057042242)))) (.seq (.seq (.seq (.w4 240176686660259126 107599133683159370 136729208050360750 147285868506455862) (.w4 137434342917604502 253970334950559334 146444733473299474 148693629792096382)) (.seq (.w4 250587317950550150 133352814159274938 28641965669846862 63269526182888342) (.w4 633862033048490 23999931812749582 253961835095988058 250587317865484514))) (.seq (.seq (.w4 284505091203727898 151933495415214014 41310539774889914 321805804227333966) (.w4 151828208598981510 65516696071641297 198938059898686378 253118363590266162)) (.seq (.w4 89722491872546450 137157897516420910 256075998391504606 250450076728099990) (.seq (.w4 146864033855639634 250587317950550146 41345844355736506 137290143614966981) (.w4 99293027486994250 4158050252554374 134062278229692206 270572067067727546)))))) (.seq (.seq (.seq (.seq (.w4 131245273607901014 75807250943650 24285529817551098 250587317944385962) (.w4 134053495015678906 137853462930850966 139548785514319722 326727535152828338)) (.seq (.w4 70388083655762 23996083225431870 270427365214723282 132646343472645062) (.w4 241720873363899386 244215369971604358 4437454983725658 134056462719320198))) (.seq (.seq (.w4 139545465408913946 139865444765732742 137293686962984793 21044440026253806) (.w4 138001364660719406 132646343379461050 241720873363899386 135183495671946118)) (.seq (.w4 152497978841702434 143487360644226326 301534971545194434 250587317950940958) (.w4 41310543911265210 138841739216355866 137290152434539222 123081897063324550)))) (.seq (.seq (.seq (.w4 138138339612235922 9785230695796650 135185455218888550 152352985013625766) (.w4 146864042444132418 321803914442510162 18930452881540038 241720873363899386)) (.seq (.w4 247913275500859042 296048042609839886 291967914676650254 174031106402356206) (.w4 43137549913753354 60728571989918790 70379519148958 23152031946702870))) (.seq (.seq (.w4 146445368916902566 18933240222126150 241720873363899386 89442863612763658) (.w4 41316273403529350 188522067448273798 217400528800518 138424204020879998)) (.seq (.w4 135464516253976062 89442863612763430 131669740927649926 241720873267170998) (.seq (.w4 18933240228944774 262237138636050254 40180598044165202 234828494402552078) (.w4 2463647078750686 146586106510901674 33997924113911642 18933240228941538))))))) (.seq (.seq (.seq (.seq (.seq (.w4 241720873363899386 138388149012601734 137713588805768934 250587318063141334) (.w4 131804894863363770 137995450320359230 299388726113674170 160653485839942834)) (.seq (.w4 501465349293246 143345515204118162 32441900344875838 138140581576638466) (.w4 134053495126429530 162622457706775066 76775029477409450 137997580785618734))) (.seq (.seq (.w4 151371163846255546 35821739045100838 247916462473547598 138418057994211855) (.w4 137995450363217402 76036167430251450 99300032648120142 258887303595101866)) (.seq (.w4 147005269546568182 154181962327593038 137853462930853562 131241730353336170) (.w4 76775029477409450 270575833869389614 41316273403531334 59188924056574854)))) (.seq (.seq (.seq (.w4 245381302225274518 212100528013914 137290152334000790 261987007205673454) (.w4 146586106524540206 33992121679417170 137853462930850966 270575387173130090)) (.seq (.w4 59325981877509415 13158961634023478 262549970230641970 138275160015576586) (.w4 33992173219027922 247916462473547598 325742459710374427 131660266121012334))) (.seq (.seq (.w4 280807121115874246 135320707938589562 150099810666353922 64106585273077598) (.w4 196821396874530602 152638892252008462 62845059143507274 21180998452184150)) (.seq (.w4 148412154923122746 137431418076729170 138276010419225114 59181907301964754) (.seq (.w4 131660201732022486 137853407303765866 21223742082194950 141380082157166153) (.w4 134056475655471706 35966681072075926 138841717751746382 321803914442513110)))))) (.seq (.seq (.seq (.seq (.w4 181344910583896966 13583102813344870 492600537318494 218073741112181678) (.w4 134053495017243226 35958709847000214 138841717751746382 321803914442513110)) (.seq (.w4 131386770119826310 41310543911264702 138838960372646426 138275173144009430) (.w4 21181587150150610 247913271435398990 45248913030160831 303930601460404206))) (.seq (.seq (.w4 21181582573641986 138278768006594822 33992121679420370 247916462473547598) (.w4 76775029477376603 2463526796335742 41314018716880722 25688780310676058)) (.seq (.w4 76778594255703902 131808223729356626 130261992464220891 25688764431011678) (.seq (.w4 18789075482644158 145456620219465742 31886982085287766 132511992604593842) (.w4 21184030725309382 321800478357524290 59325066993012590 6122430838017894))))) (.seq (.seq (.seq (.w4 138847331230745182 152352984972597974 145171343137804110 2472254313533478) (.w4 139018107849477814 138419427993395781 76775566412553066 21323539943984942)) (.seq (.w4 321092590465515846 137853407312023386 41310544013758314 137430803864293026) (.w4 152358151715881498 21364479571464430 268316023828718129 134617364256982370))) (.seq (.seq (.w4 107037154398768990 250587317960509574 134059834394087246 21184030809588886) (.w4 321800478357524290 21329295199375222 226380225300044651 132786612807995230)) (.seq (.w4 233559249981214566 61299776986222622 297730175963170186 21329265133289542) (.seq (.w4 250587317950549846 137853407202059194 247909663539004566 21361567596872282) (.w4 281835906480539017 138275233128185938 19897298 0))))))))
def a21 : List (Nat × Nat) := [(173,631411989473881395475254501488),(1717,1148527866007625757),(293,927851484266471453),(134,900800742733226013),(150,900806796758065181),(182,4198966403825304243302422609797165),(151,18270409715705051454236638094824674570438342582279)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 33995669322400349 21361567596875598 222580527698215265 33010940572140106) (.w4 297730175958844006 133911808265364014 250587317958545474 33992173042738106)) (.seq (.w4 152348908945736854 138839338431090434 21322324569692886 314059876807053134) (.w4 138417662761836158 75794046186492554 221319151575304630 135180163727691866))) (.seq (.seq (.w4 146582580351795806 132511992604594254 241720873363902158 21184030809588886) (.w4 321800478357524290 42019315417848710 274650782758273082 138417662946117406)) (.seq (.w4 226384515839628414 309694842514638954 146441481967966354 138279064243998802) (.w4 133352814051007442 241720873363899334 321800478432628386 18933386239084446)))) (.seq (.seq (.seq (.w4 263496358538451846 137290701939217302 88176209142808634 76774638751516446) (.w4 166990662912117150 87470662063562258 146444110758217542 138279064243998802)) (.seq (.w4 133352814051007442 131808034580401998 68619346144463630 41307030633382490) (.w4 247913301385478750 55100232363575755 324475581540532226 247911042348156074))) (.seq (.seq (.w4 217201408529862326 97323106463189574 137576544993347802 119706715274808198) (.w4 146304494137183862 99576478272262214 41309714879678366 137993685133494738)) (.seq (.w4 136734748615576790 138838183087243818 138278789261236950 138136535917468626) (.seq (.w4 65237947495193478 258047817819431446 271275733004782034 131667567674461998) (.w4 138841739214655158 137996146144516822 137430803835462586 147282376455291418)))))) (.seq (.seq (.seq (.seq (.w4 88172687373045590 108723431497826859 229056891675545322 213712691591059018) (.w4 72553497485969618 65233829516217198 75226491846592626 88315116947311086)) (.seq (.w4 147004784172663338 146864042443477118 154185565820751958 321800478432628386) (.w4 18933386239084446 88214786540242070 200064337904735577 67768332708285746))) (.seq (.seq (.w4 250587635787829314 138418582124826450 103620045132992342 97323626163014534) (.w4 93242818894958198 305337194512582278 87194216410973170 133352298595419966)) (.seq (.w4 74806701781486558 71358871048270 184581388541040770 147286005787599382) (.w4 321800478432628566 131801235645859742 41313829567922778 247913292690034334)))) (.seq (.seq (.seq (.w4 65515970362376263 19351480016904802 307024463940747534 25966846267035454) (.w4 88176088780181294 146582563164196954 137856439448964766 99575795473387370)) (.seq (.w4 21183086093733714 41314018434813762 39903988252246622 217514678232188015) (.w4 39907768863491186 42996662087786374 70383777939578 261990906974896458))) (.seq (.seq (.w4 133916025917341778 146438007403384754 321803914442510466 138841739214655134) (.w4 41310544019528406 34023934325228058 148975349629913501 146442542950191702)) (.seq (.w4 137432852609175622 169983267445739346 236090257123382125 185146795400434274) (.seq (.w4 92258609927100562 72552848938306938 83390138074728410 65656046275987338) (.w4 75789832632207166 75648704311658610 14990838297333550 33992130277212578))))))) (.seq (.seq (.seq (.seq (.seq (.w4 21185014327084958 41311157986594626 132508552331205334 148552905188773962) (.w4 147145526010384446 250587317950550150 132543547831428026 243833215521851353)) (.seq (.w4 247918906309157562 102075381451788378 201610508898471402 242986252284139110) (.w4 85359676939242366 245237068532748398 146584255318657002 137158760665910942))) (.seq (.seq (.w4 88876172847947270 67487712464932690 250587317835992878 132511739303633850) (.w4 149115962670356075 83395146033989938 241014943900305586 180783465158479086)) (.seq (.w4 146582563172714366 270431269627956902 138275039850465758 137997151269755858) (.w4 261953812636574650 152075877874729074 146444999819076038 138138159238292410)))) (.seq (.seq (.seq (.w4 312550342974183018 135607371317054761 24846645925419151 136449305019876858) (.w4 115763332837379958 270854018854096734 65798411566517434 135181538085898054)) (.seq (.w4 146582563322269978 250587317950550138 138138030394254266 247913279917068002) (.w4 265506260600130747 99293379767505526 123220775779240306 73256188526398498))) (.seq (.seq (.w4 65233829534435650 118856448961743750 146441834247949642 146864042445574226) (.w4 321800478573269126 154185484205890278 149678882407780490 208649065730904226)) (.seq (.w4 34276808998191422 285490227948093442 135464000929074814 135603849393147166) (.seq (.w4 136729182219338146 242287233521746346 141380627624169142 201892142687653802) (.w4 312511684080242382 166743302870860794 41594406815080833 100984235412619970)))))) (.seq (.seq (.seq (.seq (.w4 139260034639924410 330244706418232998 136729182222749490 242287233521746346) (.w4 141099152647458486 133354931475910574 35821855048273634 301781448099303234)) (.seq (.w4 24841436134573494 138278806469150202 141093522116516818 53874839380889518) (.w4 46374215782962033 180637277389651974 35821996509562366 246087051371905587))) (.seq (.seq (.w4 138560290063846102 148411849795897102 321803914442510162 247526763007253382) (.w4 261842764983894929 56789305292816902 48345223536122378 18515825336327034)) (.seq (.w4 32723388081570262 351863048306702 49611487257101702 288450083099443478) (.seq (.w4 268317664474497586 151649293146988438 166711550179348686 131945933093143546) (.w4 137158760670888250 88876172847947270 250587317835992878 321800478463302374))))) (.seq (.seq (.seq (.w4 138138154951839666 137439694478055018 288020937595526022 279435552427279862) (.w4 34271169760133826 202458227964841822 104078514518036762 75648704301827902)) (.seq (.w4 137435244897047086 137289757168439418 88883976803787946 250587317835992878) (.w4 321800478463302374 133354931475910574 330285237897599878 236094749670706193))) (.seq (.seq (.w4 146723068873739974 99579420338884734 298617331802509138 102812968058167861) (.w4 88883371214443542 321800478463302374 230602606455266182 93383521885692470)) (.seq (.w4 298578745703207958 92258124680468898 102951686888950202 104078729271512578) (.seq (.w4 65374554119538510 75648704311658610 68338128830007386 136729182397080242) (.w4 15024184423681842 0 0 0))))))))
def a22 : List (Nat × Nat) := [(283,7018253503107469567517137320763403),(941,109961028149277),(1284,507615868855126280672856137873),(1571,675201303767534836653444653029550149992616),(1508,1940337714492055666116915181821335136161308683),(814,20828706736797060181413012564590300367170486648843),(717,45400727115964431216753990007237190948268326354974),(140,2430954110355131152902566232816902139575246862),(2121,43119182719835334939756934478921245306456764473470),(106,54736039378047725804264725622941504007118498120413351900138348041410141462552)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 131949648126476713 148693685627195474 250587317950550150 242283604376495034) (.w4 138665638131863222 285773584180648346 64110627009403298 124345421481706654)) (.seq (.w4 65658262515026998 75934706155718466 180779599581087846 146864055314877198) (.w4 137997649398796410 247918906414010202 133352814154026654 312791157498384038))) (.seq (.seq (.w4 313918878410118163 138000754621354578 68472797667730362 130256777297896122) (.w4 280845783520582366 138423314979163394 138138159406850266 180781489271544026)) (.seq (.w4 250587317960511610 321800478421880486 134056501595806598 250834906707600058) (.w4 136454544822699170 82406320112835547 103662499786462854 65375730940184954)))) (.seq (.seq (.seq (.w4 181766097717234994 146441580833607286 97604134967775362 116608574986981202) (.w4 45251931329632998 42012096795845046 138143154291546266 774058379254746)) (.seq (.w4 263820352591954290 137149779810000458 131667567674462278 137995793957981862) (.w4 134056501595808698 247914602750747322 230743095869741211 295487077862020842))) (.seq (.seq (.w4 138699756213309254 45670588628799870 149256601212752634 67909465312926114) (.w4 65233829534436506 75648704311658306 131803696598026330 146442873646553242)) (.seq (.w4 148834375870648402 131945413508403034 247918906309151174 312793773129800422) (.seq (.w4 46373004825760787 205407942801162558 285775465410396430 131659999852175346) (.w4 34270972262813618 297274339311945350 137152807973231326 136728812905635630)))))) (.seq (.seq (.seq (.seq (.w4 138278793653716414 132649109606439890 138139361833329338 205555671531363206) (.w4 88035828080774126 117171524940402514 62707601857553082 9219403097119706)) (.seq (.w4 250587317958545210 137995793957981862 132511739303633850 141093646662176482) (.w4 158691179849227227 154750998318486266 330951589191162842 117172310710619766))) (.seq (.seq (.w4 148412154815516510 133352788391956614 242289406774938054 136454540668898998) (.w4 273706796192568338 110273936234191257 65796779526393306 214418779810629518)) (.seq (.w4 146582563183338278 250587640083058810 312793773088378526 132511739201915606) (.w4 316631730311991122 82409240582234905 136734126011256970 88035368570392642)))) (.seq (.seq (.seq (.w4 246083709695627046 64114647066152806 138275851594827026 138142196684364754) (.w4 242289131912108934 35967977250066102 273670245963730746 250587317950549846)) (.seq (.w4 134056484421182394 273704747491599034 116605164628156273 241580131613481562) (.w4 65232923500940594 67486892281368378 138278591732582298 88035347095559122))) (.seq (.seq (.w4 242287152088289106 136454540650155702 313958503837275154 176282970599133585) (.w4 158295991157851934 17666783403382373 185563613368485654 131101490982885458)) (.seq (.w4 202879074568444070 306039511803824422 115056747265198246 65234430856071346) (.seq (.w4 119700861006973830 106894097567386934 11331302842765150 13159373920731158) (.w4 263815400590482650 46804524473847654 146441542087934974 138278793663025222))))))) (.seq (.seq (.seq (.seq (.seq (.w4 242283604445305810 312793158948949686 273668132905489426 36001178524127022) (.w4 138700348959167533 137995063749185374 247918906414010202 353610310329018)) (.seq (.w4 31315794170414674 242843874167559914 101827693975242006 171210773301759846) (.w4 106893698146178094 250587317950942446 76635739408763334 65235453236679698))) (.seq (.seq (.w4 138002652930710290 273668541021103034 283906275142212326 172057104989881542) (.w4 51307690299825922 171495044317908990 45811098338926522 131945413411540770)) (.seq (.w4 321803914442507434 129977754805181318 139264698019711602 282258832006643990) (.w4 26251731439918698 57917808067418766 38915227678606882 70375187087370)))) (.seq (.seq (.seq (.w4 48485548695160170 131664458243442006 42013282135379622 285771703029141338) (.w4 65235453236677890 321800478373387026 136730513874554970 134060809347080922)) (.seq (.w4 221282843165401786 65656037706635682 146582563106261098 314197407266150819) (.w4 62565031537089846 70375222871418 272821100838326198 136449086039459158))) (.seq (.seq (.w4 180779642529582814 243829689403646430 158259329286210730 147288827527368434) (.w4 146863613036142178 131805144229414814 117168170304736014 138278609133309742)) (.seq (.w4 8979580767247314 9506379884728133 216390479217626942 8940934450318990) (.seq (.w4 158259329283850578 154743151347175730 97605006769853566 117165241369694054) (.w4 65235057926283742 76639003667271474 35962450604394398 147285868517592878)))))) (.seq (.seq (.seq (.seq (.w4 146864055360495202 321803914442510162 132511739195366278 180822033854172838) (.w4 203267164739804637 144928850437414070 139127238666425189 242283797501120186)) (.seq (.w4 138143390510419638 138275980450137362 131245273775938514 144752937310395891) (.w4 174308780500651970 39337753691885590 492729398395978 131950662003916822))) (.seq (.seq (.w4 45811433425669858 138138339719057210 138845179580581138 132511739364054034) (.w4 4898193604939602 84660284436711833 85219691192715702 306040422325487430)) (.seq (.w4 68470847823616622 146441451924164398 250587317960511558 117589214587195066) (.seq (.w4 116603987799384762 321800478460156646 145179834534828934 290697704007340050) (.w4 497247740823074 138706688510197898 45670695845957462 250587317947273210))))) (.seq (.seq (.seq (.w4 312793158949479354 143946831968669546 141520660660953449 180188286743547934) (.w4 303650230015557970 26257125001760414 26286744034410582 137290220933943317)) (.seq (.w4 55239792866562490 3307676770705918 211121301161158 48485548695158786) (.w4 298156692099634066 134056484312916266 46518406391992314 138138339719057210))) (.seq (.seq (.w4 242289131936878442 250587317950549686 306003864807744442 146445699832679994) (.w4 137995793972924486 312791157602198458 211360963987326 144189875694797026)) (.seq (.w4 258433537073418170 11470498443628426 492591950922106 141660895626986702) (.seq (.w4 78885138340839626 130958249529253466 67491028107989586 42011585657898906) (.w4 134616827262734054 131949042651173114 99716601538088634 176309169991519502))))))))
def a23 : List (Nat × Nat) := [(937,900800743538434077),(367,41875225441450620460009593477907324945),(1124,10871926183082459371424859201708049),(923,9087145975358580322350733624418368),(1284,7379485840241238433821),(1640,631418336445083311524227047571),(1029,7464827993182616002014516706115628),(1022,495228911642679530537603260445),(2122,21270203795973691911458267283081920543),(2118,11693128267951996189692021209773094874741570011165),(1942,39548752123414676174874058302434730129),(1006,113748764758666367299382495945722758715382824448475144),(1252,57676183284707699677404481560853356148496283198429030702728759164258916491293)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 147288827621871417 312794584884514646 321800478463302374 54259482729487238) (.w4 251431854556123150 26812155882970350 211121275470918 13479752723267966)) (.seq (.w4 325709226142538561 13159365330796866 245520725298189498 132225277693202874) (.w4 136728559501647450 250587317947008170 99716601579638438 137148963856649486))) (.seq (.seq (.w4 138841747910105506 132511739364054034 176281270049640274 143345553700851431) (.w4 260583489263436750 38493324466787670 492978529960258 48626294727966726)) (.seq (.w4 134202311259653474 230884035101135762 138278793653194842 242283604445305810) (.w4 312793158948949686 143911647596580714 137718764165960595 7248206217288682)))) (.seq (.seq (.seq (.w4 65235831155392714 31603672898273642 175152483768274718 301398718158282002) (.w4 133490536469963066 10485271576642998 2187699839115114 302093227071184150)) (.seq (.w4 70375198754034 146579560898561382 132508363356967042 138841120832556730) (.w4 133916034756056082 16818411301572526 55240982475375126 41591954621136910))) (.seq (.seq (.w4 247918906414010202 16858693808492538 219060673141082997 147145521666005082) (.w4 247913284368142162 135180962663145867 65375224178870170 103092201064964430)) (.seq (.w4 239328099712700390 208646176207607890 302097247190847282 33710861279497814) (.seq (.w4 147145517408256974 132511739195363462 138840575538171618 133916034593264658) (.w4 774419117179142 353331971563958 141090751825773774 131945786952847610)))))) (.seq (.seq (.seq (.seq (.w4 250587317986198686 179198674835022778 281690272709542670 268457736175814850) (.w4 257909442628489270 2608013665837390 33148344999543082 303641154760016650)) (.seq (.w4 26812177322018090 9227490275295766 133352814051004502 312793158949605030) (.w4 141375198783280146 138279961794383786 301009869104552914 84236560309229485))) (.seq (.seq (.w4 70440158794944142 298580407798140722 131380788367660666 163609973944945654) (.w4 108863120959277630 66359884048174078 65797544010910574 149817051427309386)) (.seq (.w4 75930196536266910 269026754955511906 300971304357399626 143909461414577310) (.w4 250587317958283022 88035347095817886 137996150440139494 180781540887176122)))) (.seq (.seq (.seq (.w4 152599014718380934 29204216696476902 164452096593166706 7115436056051774) (.w4 24422139683865582 138278896728474898 133212123807554514 137714757011705650)) (.seq (.w4 129692556995004998 99722056193480206 242282272874106730 247918906309152438) (.w4 77479154950507079 227649886318562634 93241410105052126 97041622905325574))) (.seq (.seq (.w4 131667567682195522 198654553351589542 312793111807068614 180781540906569318) (.w4 102429273035181906 497011517621721 131097290388869842 191482718209512794)) (.seq (.w4 113508020718871034 45810333840901950 138700980330630450 326021946072570230) (.seq (.w4 148412154815516502 131667567674462338 312793094524967654 138841923995504230) (.w4 247918906309153810 143204747496954183 77339421471638802 235946719330238538))))))) (.seq (.seq (.seq (.seq (.seq (.w4 309836701041365714 134620151650126234 264663381829029734 223706784102944930) (.w4 104782751724146970 124345421481969882 65656643312356406 119277016490116926)) (.seq (.w4 146300250651692338 131664462422806650 154181966622822094 88037361422109458) (.w4 138419277733239526 45672439688138578 9228126163373914 227646974098870074))) (.seq (.seq (.w4 143913627576504170 115761597495614342 240881606704564518 146444303868035766) (.w4 312793116014612550 99716554437102022 138841923995504230 247918906309153810)) (.seq (.w4 154039695861258567 148412154815521326 137995794125754042 164353767740744634) (.w4 251853366924347921 164315585492096450 138700993333896242 227646961223140286)))) (.seq (.seq (.seq (.w4 146441748366691942 154181962430615622 117595992092117778 312796633622974314) (.w4 257481419107241979 309840209991503250 265083287793113514 214138120874168642)) (.seq (.w4 149538153616707430 154044007994167446 120967777615941038 87893071960542114) (.w4 109990141870803842 65656643321138062 119277016490116926 146300250651692338))) (.seq (.seq (.w4 148834431706927174 88035347206311770 321800478432760094 136595278123178886) (.w4 126178427732528015 203897974025948214 219059990415215001 121114300574014958)) (.seq (.w4 77619140828400498 97607669495433318 64670858155855714 138279150189350750) (.seq (.w4 88035347095559122 99717215759833830 117593737405468498 197071717277180602) (.w4 85501174607710934 65515308855791458 104219299200567094 307867956772014374)))))) (.seq (.seq (.seq (.seq (.w4 148412154815516346 88040844764450650 137996150440139494 132684435643638714) (.w4 138700327445008221 132649646406836782 138279055653931918 132511739372444626)) (.seq (.w4 312793773129273038 143911647596580714 138698768440527759 250587318051212526) (.w4 32408856005125050 35395820078956546 137715787746312958 192327448063315598))) (.seq (.seq (.w4 191482718209509670 109989858404671994 65374554164104134 309559104397577522) (.w4 102390747007881030 45811098344425254 148693685626802022 133352788391956314)) (.seq (.w4 136589320976010918 230884035101134558 137998624347197530 104079420876334010) (.w4 242289131912105978 103796518789418678 195840735606937218 105345779171268246)))) (.seq (.seq (.seq (.w4 235492592018984706 129975079911885794 113507926378088258 221314255312324422) (.w4 64954579380806138 230883897957224286 143908250206015578 154183435508058898)) (.seq (.w4 146582558876967610 138278793663156354 131667486241004498 312828278897056486) (.w4 163053440551551141 296928481646019574 74992303676081 163044408182379806))) (.seq (.seq (.w4 136868283330790246 76635765157203734 166992548484943402 296889917383445578) (.w4 89020651254252726 147006321812507098 250587317958807622 136595278141656742)) (.seq (.w4 137997151269751510 136449086147732410 25263674368888511 138000106110487003) (.seq (.w4 132758902860358586 88739214931069718 234402459668776758 75789686662042258) (.w4 85219691040542002 306040422325487430 137997645101862978 128467963172425562))))))))
def a24 : List (Nat × Nat) := [(1017,37220980300307160338794113637709750298),(1167,42540083078346090237629038554084696176),(1448,90060389637757998278132491579179630739),(2222,900816142607015965),(2109,236860953564181623171362425899540889706513),(630,1940364939740007309631048895095118290961539089),(1924,10060709065788001520805597016121456),(912,57903085252637233956501850109808303275219733739492752136557871876847958229021)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137434184035012161 147285950060503738 134056501595802866 235946698002435651) (.w4 49191929213164430 33708967092355394 70375187349514 134478868577325706)) (.seq (.w4 5840788308820142 238065345183680630 126032424521110042 65235749425319570) (.w4 110693550236832278 25265087264394006 148834375870648402 312793262028164946))) (.seq (.seq (.w4 116605168915386154 154182009573022438 117307911453085478 138557352338066870) (.w4 321803914442508086 99863020152003462 247918906309152570 84658411852178319)) (.seq (.w4 85254334269819054 235529235557584385 97605607937871234 33004437826342275) (.w4 159673142444890674 70164834290960534 126173196338797742 103093364934641482)))) (.seq (.seq (.seq (.w4 132367810536999782 265082562079563098 65235023562870326 138279055653800310) (.w4 136308752279608274 117308821968849622 134476729643109814 321800478439577670)) (.seq (.w4 9221520393706214 137434330237961206 12844897719755450 11761508337260638) (.w4 492600573231490 159673142348022698 258327699480842054 78324262926092646))) (.seq (.seq (.w4 103373680270444922 133353312281103218 136308344270687910 116610829673630422) (.w4 154182009573022438 137431246161776290 28468180561371834 235947251789399666)) (.seq (.w4 157386897945854802 235914091497719958 135745505880638206 250587317976112302) (.seq (.w4 321800478430793506 132511739181341574 237637162526088367 211778805090293634) (.w4 147145521783181125 147183794332176210 132368098217891713 65657206074313250)))))) (.seq (.seq (.seq (.seq (.w4 136875090955931158 99435238271289974 320248436106135926 67486892192632558) (.w4 138557352345799134 138279124373538614 312793262028168146 97605534972972842)) (.seq (.w4 116608574986981202 105346715294046950 42471456383896838 227366216578566297) (.w4 238339853724486142 131527066409571594 146582558878928962 131667567684292730))) (.seq (.seq (.w4 134056952464608974 136309306333270302 137997151269751510 137149771185071034) (.w4 133074861116165954 163471860568985287 231306260579555874 260012911316108190)) (.seq (.w4 204421315831205618 221736716896767790 146441834261057330 148412163405582398) (.w4 131945465048010886 134056952633036610 120262952017004358 69315448611997554)))) (.seq (.seq (.seq (.w4 120967524207757478 119277025085165110 118995541534249566 132511739163643682) (.w4 118854799740702522 247918906309152550 99438468059533919 148128790070890314)) (.seq (.w4 114778686814228206 65374953597505026 198654226952035562 42436577091717602) (.w4 135181572457565622 136590274513276482 321800478430793818 132511739181341574))) (.seq (.seq (.w4 177402393833410115 195275625242367054 99293783503871510 84656732519470694) (.w4 85360450029816914 122936191187355454 118855203436563486 192460514744012106)) (.seq (.w4 146582627568916866 147289428891603066 242282302879107798 247918906309151314) (.seq (.w4 65515848895008882 146582563241658674 132929330290002227 97608459784750918) (.w4 247918906309155558 205268154510641431 148834367282153750 89020019856052314))))))) (.seq (.seq (.seq (.seq (.seq (.w4 247918906309155558 103656292402432990 270993686790343558 105345577207928158) (.w4 148693629792229698 136308752388788358 137995824007809750 99328744665326522)) (.seq (.w4 132932822084686493 92960141296077078 97605942996308038 138000501201505522) (.w4 92995557689336762 205270744343054641 97605942996308038 106897516274978034))) (.seq (.seq (.w4 102107347850139339 100559518999579494 65375730958928770 65516932335732918) (.w4 205269193950565726 97605942994210930 138000501201505522 102076876268446650)) (.seq (.w4 150665496613816414 78324262804461206 119699228955183482 218641561780161846) (.w4 229760892652817658 138558773952186962 47078646271905630 146441275920679930)))) (.seq (.seq (.seq (.w4 138279124375507014 312793262029478866 97605607987416874 116608574986981202) (.w4 256181574051764966 105062530130578586 242284128268127142 312651377756244903)) (.seq (.w4 116603987851680550 149119012045262650 103656791629434370 154325384159366022) (.w4 89020926141598630 247918906309155558 209492271966559250 65375168316379794))) (.seq (.seq (.w4 154323206704794934 136311973463788454 146582558878928962 242287152088289106) (.w4 136595278137855670 174450149347069731 148693629792096382 137151729818734726)) (.seq (.w4 321800478573141102 62698891676982150 261983154566799782 136735049137986850) (.seq (.w4 137997580666741166 303786509618450242 321803914442513358 303821079641529222) (.w4 220469065936604465 148557689808428142 133353312281104446 250587317864697946)))))) (.seq (.seq (.seq (.seq (.w4 242282302899684302 247918906309152438 298443780708278715 254707235373128326) (.w4 142076296277726161 254668731018318730 44543606226486994 774066960793642)) (.seq (.w4 11892667805925390 148689476432888138 11647073028607646 32299595085841305) (.w4 97042696576638122 137715809394951146 193446016480907450 99856626135404078))) (.seq (.seq (.w4 146864042444132154 133352788391956314 198654536370163522 132511739155648362) (.w4 127762020939140946 3765009137336649 11334060064578493 6545206129531830)) (.seq (.w4 137714593863110470 166990933549713538 127722318064848562 131101142967193402) (.seq (.w4 306882218773385586 76213256502187330 113507174606638134 260436717310510910) (.w4 198654596319874354 134056029137341406 138558773961105850 64670840976117598))))) (.seq (.seq (.seq (.w4 138698192817948430 146441851441712930 148412163405582418 138278793663156354) (.w4 242283604445305810 312793262028164790 267299835635637126 35686026425733378)) (.seq (.w4 137148762142612782 298859335874187054 146582563161446098 141380352745737894) (.w4 117033321307901870 63547213106324134 137997151269751266 138276555975495458))) (.seq (.seq (.w4 136593298333440978 62698891716825210 9225003498545390 137718716937080634) (.w4 163614384818950906 105626725678257242 65656643278670146 118856448961742654)) (.seq (.w4 149397411811233078 312090085842948510 138841756491909602 34271517652485926) (.seq (.w4 148834423115288642 132511739195363154 136595278141656742 138135238669045682) (.w4 321803914442510114 25269488543046534 138279055644893314 8323))))))))
def a25 : List (Nat × Nat) := [(2275,77076658875827010281807902),(605,23386869886714391657946859658254030401676167585808),(936,1513232331691884809971554779952298154307798504575371788659312405241885),(669,9087150927118737454865182379614272),(1835,380154116710800411217221393069931813963697122984542233),(1504,68849515949016951574610313158960976535696796199100432),(1045,131782249512002148071792692),(1175,112412111665218353171814423279551669950504921851004756353263428645948481683485),(1458,344405803063959162010930892773500573024300),(745,137524647119145588747296812),(736,42540427859502916334882451354039771180),(2158,42540468503560864290325278687958097949),(1809,214757429142829547836436376537044170480768633156192430298622951428),(968,7564065870969152430109),(1057,7379359729555933192221),(2080,2497961165880519043033706488080288972800262173)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 131951216009224321 247913301539622722 56092506987470979 6551918923154214) (.seq (.w4 137571416737252094 133210904001056574 94227925479918994 231165527521823198) (.w4 64107908202565474 118997293978292062 203860246991014938 138279111491260574))) (.seq (.w4 312793262027906002 138138154951839530 321800478430793506 138701500140031714) (.seq (.w4 132511739303628934 89021183811555479 64115132337164090 238061294940655794) (.w4 119136596835244658 135181538049592842 246084057783800090 146582563160396062)))) (.seq (.seq (.w4 250587317960511610 312793262028164766 97605607978897194 132511739211353958) (.seq (.w4 148872644192440146 261992358667165905 250450076578679266 136308473114202246) (.w4 138000754658053930 137434201316336570 261951819771749050 312090021415420018))) (.seq (.w4 138000754658057166 247918631430726586 66645026076331954 230746076542076742) (.seq (.w4 5562629217652890 136728812941937134 131244406137622330 146864042443477074) (.w4 242282302896803650 138138159415103314 168642701679598470 48632041536295178))))) (.seq (.seq (.seq (.w4 131246424527668310 261983124502020158 133356417534726210 141093646498074278) (.seq (.w4 89020677185801954 321800478463302374 247918631430718458 9782945780240019) (.w4 281835623099467142 239465440004874998 183876258048708414 148410960749725590))) (.seq (.w4 135604738587430722 89025985599571218 151367380065000166 268320048329330490) (.seq (.w4 152493378774572950 321803914442510466 138138150647697270 41737445413985158) (.w4 131241957888819274 45673620803227302 321803914442510166 126314499745094534)))) (.seq (.seq (.w4 118439991891660086 116325807234554722 138702973228751146 265791609551785714) (.seq (.w4 146437436129485258 138279064243998802 136589759103310802 138841103836059150) (.w4 135604785831415442 137997151269751266 151226960511706042 137149771426468043))) (.seq (.w4 105485988227520966 107458683925497662 138279111492964142 312793262028168146) (.seq (.w4 131241944985571086 242282302899167910 247918906309152438 133489849164665035) (.w4 219489164812943362 65376748866175990 167271497920616902 106190998506379678)))))) (.seq (.seq (.seq (.seq (.w4 65241221171186614 146440636012500690 133352788296798278 135610115723169446) (.seq (.w4 250587317864566698 312089385614249214 137997151269751266 261982901154292666) (.w4 247913301379977418 120830270071805035 35258969356569202 134620555171008314))) (.seq (.w4 153479580682227434 5284895025202518 1196451232423690 24708145970348038) (.seq (.w4 136733580294429998 9500379613959274 138841103668682006 146446880848547474) (.w4 312793262028165190 132511739155648298 45673620807683922 321803914442510166)))) (.seq (.seq (.w4 19640465742994310 34273892982791446 9790058220134559 239750656046334222) (.seq (.w4 148693625379300138 34270671526236082 70709138785926 151371163974440654) (.w4 200203267048145458 76774385109633518 132511739155648158 134054250849832882))) (.seq (.w4 131942973860940782 35827498577629018 138700963331247938 129693832633323126) (.seq (.w4 247918906309152682 53974048860965871 295909775835471126 107457257813509426) (.w4 35819484234583778 129693570640973670 138138159157940138 250587317950550146))))) (.seq (.seq (.seq (.w4 312793262028170170 32409345527716742 58767253709586434 138278815042044878) (.seq (.w4 136589802230062034 148692710657560334 19633169659271910 133391520464965442) (.w4 178949367902176997 177650059848124146 4020830540731278 89020599636133166))) (.seq (.w4 26670353319795430 250587317867189154 90811679562212282 326304357352672682) (.seq (.w4 7529861630465934 33712995750446302 152630126106444890 144615777496408246) (.w4 274231327574265874 146582580454163798 312793262027903054 116464358358322958)))) (.seq (.seq (.w4 242282565007507726 6689242033622710 176837953381794110 250587317949236578) (.seq (.w4 106894149168604090 136692586004945870 144609854672540190 135181924810036550) (.w4 65516481458803054 46796630197606742 250445622595620594 147004775665304310))) (.seq (.w4 146864042443477118 131667567674462330 136595278141656742 133916214936276750) (.seq (.w4 130252835608792302 148697151653219238 247918906309152438 238911821861455202) (.w4 262405053518512174 106895377553622778 135605043472048310 290992885470)))))))
def a26 : List (Nat × Nat) := [(2080,61662596160083889375109149),(970,900800748236267549),(1056,8892249487813015724061),(947,41875570423159778472817291604873273348),(969,10425475487314911870466473199001606),(344,702382852375035922667749656446784424165380),(67,7831854605344988951891932798667228827884922723536753055093164529746153914036473872388)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 43 then (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x2810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc62e8c4717ee2e4c5538a8e151a2a3053f0a7814ee290c5080a0d134026744cd896b12b820ac3eb87250b6c14f829d050c0a0a1304260045107920ec819e8313025800f000c0014 else 0x2890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca051409) else (if page < 3 then 0x2910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca251449 else (if page < 4 then 0x2990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca451489 else 0x2a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c9))) else (if page < 7 then (if page < 6 then 0x2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca851509 else 0x2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a) else (if page < 8 then 0x2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a else (if page < 9 then 0x2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bdc57b4af615eb2bd457a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca else 0x2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c else 0x2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c) else (if page < 13 then 0x2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc else (if page < 14 then 0x2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c38b86970c else 0x2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d))) else (if page < 18 then (if page < 16 then 0x2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d else (if page < 17 then 0x3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd else 0x3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d)) else (if page < 19 then 0x3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d else (if page < 20 then 0x3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d else 0x3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd))))) else (if page < 32 then (if page < 26 then (if page < 23 then (if page < 22 then 0x3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d else 0x3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d) else (if page < 24 then 0x339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd99993330665cccb19953328664ccc919913320663ccc7198d else (if page < 25 then 0x341a6830d059a0a34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce799ce else 0x349c6934d261a4b34946924d241a47348c6914d221a4334846904d201a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e))) else (if page < 29 then (if page < 27 then 0x351c6a34d461a8b35146a24d441a87350c6a14d421a8335046a04d401a7f34fc69f4d3e1a7b34f469e4d3c1a7734ec69d4d3a1a7334e469c4d381a6f34dc69b4d361a6b34d469a4d341a6734cc6994d321a6334c46984d301a5f34bc6974d2e1a5b34b46964d2c1a5734ac6954d2a1a5334a46944d281a4f else (if page < 28 then 0x359c6b34d661acb35946b24d641ac7358c6b14d621ac335846b04d601abf357c6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f353c6a74d4e1a9b35346a64d4c1a97352c6a54d4a1a9335246a44d481a8f else 0x361c6c34d861b0b36146c24d841b07360c6c14d821b0336046c04d801aff35fc6bf4d7e1afb35f46be4d7c1af735ec6bd4d7a1af335e46bc4d781aef35dc6bb4d761aeb35d46ba4d741ae735cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb35b46b64d6c1ad735ac6b54d6a1ad335a46b44d681acf)) else (if page < 30 then 0x369c6d34da61b4b36946d24da41b47368c6d14da21b4336846d04da01b3f367c6cf4d9e1b3b36746ce4d9c1b37366c6cd4d9a1b3336646cc4d981b2f365c6cb4d961b2b36546ca4d941b27364c6c94d921b2336446c84d901b1f363c6c74d8e1b1b36346c64d8c1b17362c6c54d8a1b1336246c44d881b0f else (if page < 31 then 0x371e6e38dc69b8c37166e28dc49b88370e6e18dc29b8437066e08dc09b8036fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c36d66da8db41b6736cc6d94db21b6336c46d84db01b5f36bc6d74dae1b5b36b46d64dac1b5736ac6d54daa1b5336a46d44da81b4f else 0x37a26f40de79bce379a6f30de59bca37906f1cde31bc537886f0cde11bc137806efcddf1bbd37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcc9b98372e6e58dca9b9437266e48dc89b90)))) else (if page < 37 then (if page < 34 then (if page < 33 then 0x38227040e079c0e381a7030e059c0a38127020e039c06380a7010e019c0238027000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda37b26f60deb9bd637aa6f50de99bd2 else 0x38a27140e279c4e389a7130e259c4a38927120e239c46388a7110e219c4238827100e1f9c3e387a70f0e1d9c3a387270e0e1b9c36386a70d0e199c32386270c0e179c2e385a70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a38327060e0b9c16382a7050e099c12) else (if page < 35 then 0x39227240e479c8e391a7230e459c8a39127220e439c86390a7210e419c8239027200e3f9c7e38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d271a0e339c6638ca7190e319c6238c27180e2f9c5e38ba7170e2d9c5a38b27160e2b9c5638aa7150e299c52 else (if page < 36 then 0x39a27340e679cce399a7330e659cca39927320e639cc6398a7310e619cc239827300e5f9cbe397a72f0e5d9cba397272e0e5b9cb6396a72d0e599cb2396272c0e579cae395a72b0e559caa395272a0e539ca6394a7290e519ca239427280e4f9c9e393a7270e4d9c9a39327260e4b9c96392a7250e499c92 else 0x3a247444e881d0f3a1c7434e861d0b3a147424e841d073a0c7414e821d033a047404e801cff39fc73f4e7e1cfb39f473e4e7c1cf739ec73d4e7a1cf339e473c4e781cef39dc73b4e761ceb39d473a4e741ce739cc7394e721ce339c47384e701cdf39bc7374e6e1cdb39b47364e6c1cd639aa7350e699cd2))) else (if page < 40 then (if page < 38 then 0x3aa47544ea81d4f3a9c7534ea61d4b3a947524ea41d473a8c7514ea21d433a847504ea01d3f3a7c74f4e9e1d3b3a7474e4e9c1d373a6c74d4e9a1d333a6474c4e981d2f3a5c74b4e961d2b3a5474a4e941d273a4c7494e921d233a447484e901d1f3a3c7474e8e1d1b3a347464e8c1d173a2c7454e8a1d13 else (if page < 39 then 0x3b267648ec89d903b1e7638ec69d8c3b167628ec49d883b0e7618ec29d843b067608ec01d7f3afc75f4ebe1d7b3af475e4ebc1d773aec75d4eba1d733ae475c4eb81d6f3adc75b4eb61d6b3ad475a4eb41d673acc7594eb21d633ac47584eb01d5f3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d53 else 0x3ba8774cee91dd13ba0773cee71dcd3b98772cee51dc93b90771cee31dc53b88770cee11dc13b8076fcedf1dbd3b7876ecedd1db93b7076dcedb1db53b6876cced91db13b6076bced71dad3b5876aced51da93b50769ced31da53b467688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d94)) else (if page < 41 then 0x3c28784cf091e113c20783cf071e0d3c18782cf051e093c10781cf031e053c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df53be877ccef91df13be077bcef71ded3bd877acef51de93bd0779cef31de53bc8778cef11de13bc0777ceef1ddd3bb8776ceed1dd93bb0775ceeb1dd5 else (if page < 42 then 0x3ca8794cf291e513ca0793cf271e4d3c98792cf251e493c90791cf231e453c88790cf211e413c8078fcf1f1e3d3c7878ecf1d1e393c7078dcf1b1e353c6878ccf191e313c6078bcf171e2d3c5878acf151e293c50789cf131e253c48788cf111e213c40787cf0f1e1d3c38786cf0d1e193c30785cf0b1e15 else 0x3d327a60f4b9e963d2a7a50f499e923d227a40f479e8e3d1a7a30f459e8a3d127a20f439e863d0a7a10f419e823d027a00f3f9e7e3cfa79f0f3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf361e6b3cd0799cf331e653cc8798cf311e613cc0797cf2f1e5d3cb8796cf2d1e593cb0795cf2b1e55)))))) else (if page < 65 then (if page < 54 then (if page < 48 then (if page < 45 then (if page < 44 then 0x3db87b6cf6d1ed83dae7b58f6a9ed43da67b48f689ed03d9e7b38f669ecc3d967b28f649ec83d8c7b14f621ec33d847b04f601ebf3d7a7af0f5d9eba3d727ae0f5b9eb63d6a7ad0f599eb23d627ac0f579eae3d5a7ab0f559eaa3d527aa0f539ea63d4a7a90f519ea23d427a80f4f9e9e3d3a7a70f4d9e9a else 0x3e3a7c70f8d9f1a3e327c60f8b9f163e2a7c50f899f123e227c40f879f0e3e1a7c30f859f0a3e127c20f839f063e0a7c10f819f023e027c00f7f9efe3dfa7bf0f7d9efa3df27be0f7b9ef63dea7bd0f799ef23de27bc0f779eee3dda7bb0f759eea3dd27ba0f739ee63dca7b90f719ee23dc27b7cf6f1edd) else (if page < 46 then 0x3ebc7d74fae1f5b3eb47d64fac1f573eac7d54faa1f533ea47d44fa81f4f3e9c7d34fa61f4b3e947d24fa41f473e8c7d14fa21f433e847d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2a3e527ca0f939f263e4a7c90f919f223e427c80f8f9f1e else (if page < 47 then 0x3f3c7e74fce1f9b3f347e64fcc1f973f2c7e54fca1f933f247e44fc81f8f3f1c7e34fc61f8b3f147e24fc41f873f0c7e14fc21f833f047e04fc01f7f3efc7df4fbe1f7b3ef47de4fbc1f773eec7dd4fba1f733ee47dc4fb81f6f3edc7db4fb61f6b3ed47da4fb41f673ecc7d94fb21f633ec47d84fb01f5f else 0x3fbc7f74fee1fdb3fb47f64fec1fd73fac7f54fea1fd33fa47f44fe81fcf3f9c7f34fe61fcb3f947f24fe41fc73f8c7f14fe21fc33f847f04fe01fbf3f7c7ef4fde1fbb3f747ee4fdc1fb73f6c7ed4fda1fb33f647ec4fd81faf3f5c7eb4fd61fab3f547ea4fd41fa73f4c7e94fd21fa33f447e84fd01f9f))) else (if page < 51 then (if page < 49 then 0x403c807500e201b4034806500c2017402c805500a201340248045008200f401c8035006200b401480250042007400c80150022003400480050001fff3ffc7ff4ffe1ffb3ff47fe4ffc1ff73fec7fd4ffa1ff33fe47fc4ff81fef3fdc7fb4ff61feb3fd47fa4ff41fe73fcc7f94ff21fe33fc47f84ff01fdf else (if page < 50 then 0x40be817902ea05c40b6816902ca05840ae815902aa05440a68149028a050409e8139026a04c40968129024a048408e8119022a04440868105020203f407c80f501e203b407480e501c2037406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c8095012202340448085010201f else 0x414e829905220a341448285050209f413c827504e209b4134826504c2097412a82510492091411a8231045a08a41128221043a086410a8211041a0824102820103fa07e40fa81f103da07a40f281e103ba07640ea81d1038a07040de81b9036a06c40d681a9034a06840ce8199032a06440c68189030a060)) else (if page < 52 then 0x41da83b1075a0ea41d283a1073a0e641ca8391071a0e141c0837d06f20dd41b8836d06d20d941b0835d06b20d541a8834d06920d141a0833d06720cd4198832d06520c94190831d06320c54188830d060a0c0417e82f505e20bb417482e505ba0b6416a82d1059a0b2416282c1057a0ae415a82a9054a0a8 else (if page < 53 then 0x425e84b9096a12c425684a9094a128424e8499092a12442468489090a120423e847908ea11c4236846908ca118422e845908a211242228441087a10e421a8431085a10a42128421083a106420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee else 0x42e685c90b8a17042de85b90b6a16c42d685a90b4a16842ce85990b2a16342c285810afa15e42ba85710ada15a42b085590aaa15442a685490a8a150429e85390a6a14c429685290a4a148428e85190a2a144428685090a0a140427e84f909ea13c427684e909ca138426e84d909aa134426684c9098a130)))) else (if page < 59 then (if page < 56 then (if page < 55 then 0x437886ed0dd21b9437086dd0db21b5436886cd0d921b1436086bd0d721ad435886ad0d521a94350869d0d321a54348868d0d121a14340867d0cf219d4338866d0cd21994330865d0cb21954328864d0c92191431e86390c6a189430e86150c22183430486050bea17c42f685e90bca17842ee85d90baa174 else 0x43fc87f50fe21fb43f487e50fc21f743ec87d50fa21f343e487c50f821ef43dc87b50f621eb43d487a50f421e643ca87910f1a1e243c287810efa1de43ba876d0ed21d943b0875d0eb21d543a8874d0e921d143a0873d0e721cd4398872d0e521c94390871d0e321c54388870d0e121c1438086fd0df21bd) else (if page < 57 then 0x447c88f511e223b447488e511c2237446c88d511a2233446488c5118222f445c88b5116222b445488a51142227444c8895112222344448885110221f443c887510e221b4434886510c2217442c885510a221344248845108220f441c8835106220b441488251042207440c881510222034404880510021ff else (if page < 58 then 0x44fc89f513e227b44f489e513c227744ec89d513a227344e489c5138226f44dc89b5136226b44d489a5134226744cc8995132226344c48985130225f44bc897512e225b44b4896512c225744ac895512a225344a48945128224f449c8935126224b449489251242247448c8915122224344848905120223f else 0x457e8af915ea2bc45768ae915ca2b8456e8ad915aa2b445668ac9158a2b0455e8ab9156a2ac45568aa9154a2a8454e8a99152a2a445468a89150a2a0453e8a7914ea29c45368a6914ca298452c8a5514a229345248a45148228f451c8a35146228b45148a251442287450c8a15142228345048a05140227f))) else (if page < 62 then (if page < 60 then 0x45fe8bf917ea2fc45f68be917ca2f845ee8bd917aa2f445e68bc9178a2f045de8bb9176a2ec45d68ba9174a2e845ce8b99172a2e445c68b89170a2e045be8b7916ea2dc45b68b6916ca2d845ae8b5916aa2d445a68b49168a2d0459e8b39166a2cc45968b29164a2c8458e8b19162a2c445868b09160a2c0 else (if page < 61 then 0x467e8cf919ea33c46768ce919ca338466e8cd919aa33446668cc9198a330465e8cb9196a32c46568ca9194a328464e8c99192a32446468c89190a320463e8c7918ea31c46368c6918ca318462e8c5918aa31446268c49188a310461e8c39186a30c46168c29184a308460e8c19182a30446068c09180a300 else 0x46fe8df91bea37c46f68de91bca37846ee8dd91baa37446e68dc91b8a37046de8db91b6a36c46d68da91b4a36846ce8d991b2a36446c68d891b0a36046be8d791aea35c46b68d691aca35846ae8d591aaa35446a68d491a8a350469e8d391a6a34c46968d291a4a348468e8d191a2a34446868d091a0a340)) else (if page < 63 then 0x477e8ef91dea3bc47768ee91dca3b8476e8ed91daa3b447668ec91d8a3b0475e8eb91d6a3ac47568ea91d4a3a8474e8e991d2a3a447468e891d0a3a0473e8e791cea39c47368e691cca398472e8e591caa39447268e491c8a390471e8e391c6a38c47168e291c4a388470e8e191c2a38447068e091c0a380 else (if page < 64 then 0x48008ffd1ff23fd47f88fed1fd23f947f08fdd1fb23f547e88fcd1f923f147e08fbd1f723ed47d88fad1f523e947d08f9d1f323e547c88f8d1f123e147be8f791eea3dc47b68f691eca3d847ae8f591eaa3d447a68f491e8a3d0479e8f391e6a3cc47968f291e4a3c8478e8f191e2a3c447868f091e0a3c0 else 0x48869109220a440487e90f921ea43c487690e921ca438486e90d921aa434486690c9218a430485e90b9216a42c485690a1213a4264848908d21124214840907d20f241d4838906d20d24194830905d20b24154828904d20924114820903d207240d4818902d20524094810901d20324054808900d2012401))))) else (if page < 76 then (if page < 70 then (if page < 67 then (if page < 66 then 0x4932926124ba496492a9251249a492491a9231245a488490e9219242a48449069209240a48048fe91f923ea47c48f691e923ca47848e691c9238a47048de91b5235a46a48d291a1233a46548c8918d231245f48bc917522e245a48b2916122ba45648aa9141227a44d48969129224a448488e9119222a444 else 0x49d493a527424e749cc939527224e349c4938527024df49bc937526e24db49b4936526c24d749ac935526a24d349a29341267a4ce499a9331265a4c94990931926224c34984930526024bf497c92f525e24bb497492e525c24b7496c92d125924af495c92a9253a4a549489289250a49f493a927124da49a) else (if page < 68 then 0x4a5694a9294a5284a4e9499292a5244a469489290a5204a3e947928ea51c4a36946928ca5174a2c945528a25134a249445288250f4a1c9435286250b4a14942528425074a0c941528225034a04940528024ff49fc93f527e24fb49f493e527c24f749ec93d527a24f349e493c527824ef49dc93b527624eb else (if page < 69 then 0x4ad695a92b4a5684ace95992b2a5644ac695892b0a5604abe95792aea55c4ab695692aca5584aae95592aaa5544aa695492a8a5504a9e95392a6a54c4a9695292a4a5484a8e95192a2a5444a8695092a0a5404a7e94f929ea53c4a7694e929ca5384a6e94d929aa5344a6694c9298a5304a5e94b9296a52c else 0x4b5696a92d4a5a84b4e96992d2a5a44b4696892d0a5a04b3e96792cea59c4b3696692cca5984b2e96592caa5944b2696492c8a5904b1e96392c6a58c4b1696292c4a5884b0e96192c2a5844b0696092c0a5804afe95f92bea57c4af695e92bca5784aee95d92baa5744ae695c92b8a5704ade95b92b6a56c))) else (if page < 73 then (if page < 71 then 0x4bd697a92f4a5e84bce97992f2a5e44bc697892f0a5e04bbe97792eea5dc4bb697692eca5d84bae97592eaa5d44ba697492e8a5d04b9e97392e6a5cc4b9697292e4a5c84b8e97192e2a5c44b8697092e0a5c04b7e96f92dea5bc4b7696e92dca5b84b6e96d92daa5b44b6696c92d8a5b04b5e96b92d6a5ac else (if page < 72 then 0x4c5698a9314a6284c4e9899312a6244c469889310a6204c3e987930ea61c4c36986930ca6184c2e985930aa6144c269849308a6104c1e9839306a60c4c169829304a6084c0e9819302a6044c069809300a6004bfe97f92fea5fc4bf697e92fca5f84bee97d92faa5f44be697c92f8a5f04bde97b92f6a5ec else 0x4cd899ad33526694cd0999d33326654cc8998d33126614cc0997932ea65c4cb6996932ca6584cae995932aa6544ca69949328a6504c9e9939326a64c4c969929324a6484c8e9919322a6444c869909320a6404c7e98f931ea63c4c7698e931ca6384c6e98d931aa6344c6698c9318a6304c5e98b9316a62c)) else (if page < 74 then 0x4d589aad35526a94d509a9d35326a54d489a8d35126a14d409a7d34f269d4d389a6d34d26994d309a5d34b26954d289a4d34926914d209a3d347268d4d189a2d34526894d109a1d34326854d089a0d34126814d0099fd33f267d4cf899ed33d26794cf099dd33b26754ce899cd33926714ce099bd337266d else (if page < 75 then 0x4dd89bad37526e94dd09b9d37326e54dc89b8d37126e14dc09b7d36f26dd4db89b6d36d26d94db09b5d36b26d54da89b4d36926d14da09b3d36726cd4d989b2d36526c94d909b1d36326c54d889b0d36126c14d809afd35f26bd4d789aed35d26b94d709add35b26b54d689acd35926b14d609abd35726ad else 0x4e589cad39527294e509c9d39327254e489c8d39127214e409c7d38f271d4e389c6d38d27194e309c5d38b27154e289c4d38927114e209c3d387270d4e189c2d38527094e109c1d38327054e089c0d38127014e009bfd37f26fd4df89bed37d26f94df09bdd37b26f54de89bcd37926f14de09bbd37726ed)))) else (if page < 81 then (if page < 78 then (if page < 77 then 0x4ede9db93b6a76c4ed69da93b4a7684ece9d993b2a7644ec69d853b0275f4ebc9d753ae275b4eb49d653ac27574eac9d513a9a7524ea29d413a7a74e4e9a9d313a5a74a4e929d213a3a7464e8a9d0d3a127414e809cfd39f273d4e789ced39d27394e709cdd39b27354e689ccd39927314e609cbd397272d else 0x4f609ebd3d727ad4f589ead3d527a94f509e9d3d327a54f489e8d3d127a14f409e7d3cf279d4f389e6d3cd27994f309e5d3cb27954f289e4d3c927914f209e3d3c7278d4f189e2d3c527894f109e1d3c327854f089e0d3c127814f009dfd3bf277c4ef69de93bca7784eee9dd93baa7744ee69dc93b8a770) else (if page < 79 then 0x4fe49fc53f827ef4fdc9fb53f627eb4fd49fa53f427e74fcc9f953f227e34fc49f853f027df4fbc9f753ee27db4fb49f653ec27d74fac9f513e9a7d24fa29f413e7a7ce4f9a9f313e5a7ca4f929f213e3a7c64f8a9f113e1a7c24f829f013dfa7be4f7a9ef13dda7ba4f729ee13dba7b64f689ecd3d927b1 else (if page < 80 then 0x5084a105420283f507ca0f541e283b5070a0d541a28335064a0bd416a82b5054a0a541428265046a08140fa81e503aa07140d28195030a05d40aa8145026a049408a810501ea039406a80c5016a029404a808500ea019402a8045006a009400a7ff4ffc9ff53fe27fb4ff49fe53fc27f74fec9fd53fa27f3 else 0x511aa231445a88a5110a219442a8845106a205440287e50f8a1ed43d287950f0a1dd43b287550e8a1c9438a87050dea1b9436a86c50d6a1a9434a86850cea199432a86450c6a18142fa85e50baa17142da85a50b2a16142ba85550a6a149428a850509ea139426a84c5096a129424a848508ea119422a844))) else (if page < 84 then (if page < 82 then 0x51c0a37d46f28dd51b6a36546c28d751aaa34d46928d151a0a33d466a8cc5196a329464a8c8518ea31946228c25182a2fd45f28bd5178a2e945ca8b8516ea2d945aa8b45164a2c545828ac5156a2a9454a8a8514ea299452a8a45146a289450a8a05136a26944ca898512ea25944aa8945122a241447a88e else (if page < 83 then 0x5262a4c1497a92e525aa4b14952929524ea49549229235244a48548fa91e523aa47148da91a5232a46148b29155228a449487290d5216a429483a9055208a40d48129015200a3fd47f28fd51f8a3ed47d28f851eca3d1479a8f251e2a3c1477a8ed51d8a3ad47528e951d0a39d47328e551c8a38d47128e1 else 0x5864c04d7cbadfa63d2b97984b2ac35eb6bd9d8d8b1035ca6b8918702d425cd4cafd692322c5484ae9d712b1ba56b6aab57812fc555f8cc29528aa8352e6a59d4b2a96352c0a57d4aea95852a8a54d4a8a94e5298a52d4a529495290a51d4a329445286a50549fa93e527aa4f149ca938526ea4d5499a932)) else (if page < 85 then 0x5d52bec157831826306cac1817b1c064a0a79971faaa658fabd51884ae855898ad998f6301c65aab8715d7b2005f9cc8955dcabda6462c2d94eeb1855dbcb8f5618aa176476cbe995932c35b8ec07d6fe32806338c8558c3af9462acc21d67daf285778c5198c52b185dfacab58492b67541eb1e97f73184 else (if page < 86 then 0x63e2c38991facb15974be0d7342de65f62c3f16372d79585ccad1907327f5ef2b9816e52dbf642ec86d6eb2d6c5c6aad016bd2fb55fe8b5f957630405602bc0591e2f8a6082adf9929af7f63a0acd97782eef633cc95d509b1b76494b40d96232c254e0c6917a432d965deb9ed76bafa253ceb65d70f2dea else 0x150a2b295b34b6116f8ad9b)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10705 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-10705)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 6, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5510) : wantedMask i=outRhs i := by
  by_cases he0_43 : i<2752
  · by_cases he0_21 : i<1344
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
        · by_cases he15_18 : i<1152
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
    · by_cases he21_32 : i<2048
      · by_cases he21_26 : i<1664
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
            · by_cases he24_25 : i<1600
              · have h := outPg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · have h := outPg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
        · by_cases he26_29 : i<1856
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
          · by_cases he29_30 : i<1920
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
      · by_cases he32_37 : i<2368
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
            · by_cases he35_36 : i<2304
              · have h := outPg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · have h := outPg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
        · by_cases he37_40 : i<2560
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
          · by_cases he40_41 : i<2624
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
  · by_cases he43_65 : i<4160
    · by_cases he43_54 : i<3456
      · by_cases he43_48 : i<3072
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
      · by_cases he54_59 : i<3776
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
        · by_cases he59_62 : i<3968
          · by_cases he59_60 : i<3840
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
    · by_cases he65_76 : i<4864
      · by_cases he65_70 : i<4480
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
      · by_cases he76_81 : i<5184
        · by_cases he76_78 : i<4992
          · by_cases he76_77 : i<4928
            · have h := outPg76 ⟨i-4864,by omega⟩
              rw [show 4864+(i-4864)=i by omega] at h
              exact h
            · have h := outPg77 ⟨i-4928,by omega⟩
              rw [show 4928+(i-4928)=i by omega] at h
              exact h
          · by_cases he78_79 : i<5056
            · have h := outPg78 ⟨i-4992,by omega⟩
              rw [show 4992+(i-4992)=i by omega] at h
              exact h
            · by_cases he79_80 : i<5120
              · have h := outPg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
              · have h := outPg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
        · by_cases he81_84 : i<5376
          · by_cases he81_82 : i<5248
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1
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
