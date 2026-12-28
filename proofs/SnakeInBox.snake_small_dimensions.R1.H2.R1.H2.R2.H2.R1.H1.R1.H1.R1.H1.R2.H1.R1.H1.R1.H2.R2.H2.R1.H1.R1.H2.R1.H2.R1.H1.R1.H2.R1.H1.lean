import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 42).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3680d903600d703580d403480ce03340ca03200c602bc0ad02ac0aa02a00a502840a0027409b026809502500930248091024008b0224088021408001b806c019c0620174054013404b0128049012004701180450110043010003f00f803d00f003b009001b006801900600160050013 else (if page < 2 then 0x644190063818d063018b061018205e017705d017305b816c05a8168059816405781570548151053c14d052014704d813304c413004bc12e04b412c049c12604901230488110043410c04281090420104040c10104000ff03d40f303c00e803980e303880e103800df03780dd03700db else 0x91c23a08e023408c8230089821b085c21608502130848211083820c082c20407e41f607d41f307c81f007bc1ee07b41ec07ac1ea07a41e507901e307881e107801da07501cf072c1ca07241c8071c1c607141c207041c006fc1be06f41af06b81ad06941a4068c1990660197064c192)) else (if page < 4 then 0xccc3320cc43300cbc32e0c9c3250c903130c182e10b802df0b6c2d70b542d40b482d10b402ce0afc2be0aec2b60ad42b40acc2ac0aac2aa0aa42a80a9c2a20a842a00a7c29e0a742980a5c2950a502930a482910a1c27109b426c09982650984260096c25a0964258094824f0934248 else (if page < 5 then 0x103440c102c40a10244080fec3db0f603d60f503d30f3c3ce0f343cc0f083c10f003bc0ee83b90ed43b40ecc3ac0eac3aa0ea439d0e643960e283890e203870e183790de03770dd83750dcc3720dc036d0da83670d983620d843600d783520d443500d3c34e0d343400cf833d0cdc335 else 0x13004bf12f84bd12ec4ba12e44b612c84b012b44ab129c4a61250492124048e122048311f847c11ec47a11e447811d847511d047311c8465118045a11604561144450113c44d113044a111044210f443b10e843910e043710d843510d043310c843110c042f10b442c10ac41b1060416))) else (if page < 9 then (if page < 7 then 0x159c56615945641588560157c55e157454e1534546150454014fc53e14f453c14ec53a14e453814dc52c14a8527149452414685141444510143c50d143050b142850914205071414504140c4f113b84ed13b04eb13a84e913a04e713984e513904e313884cf132c4ca13184c413084c1 else (if page < 8 then 0x1894624186060d180460017fc5fe17f45fc17ec5fa17e45f817dc5f417cc5f217b45ea17a05e4177c5de17645d717545d117405cf17285c817085bb16d85b516d05b316c85b116b45ac16a85a916a059d16585941644590163c587160c58015f857c15ec57815dc57615b456c15ac569 else 0x1ba06e71b986e51b906e21b806d51b386cc1b2c6c51b106c31b006bc1aec6ba1ad86b31ac86b11aa86a81a986a41a886961a546941a4c6921a1068319f067119a86691998660197c65e195865519506531948651193464c192c64a1924647190463318c863118c062f18b862918a0627)) else (if page < 10 then 0x1f007be1ef47bc1eec7ba1ee47b51ecc79e1e587951e507911e4078f1e3878a1e247881e187841e0877f1dd07701da87661d847601d7c75b1d607561d5474f1d1c7431d0073d1cec7381cd07331cc87301cbc72e1ca87291ca07271c987251c907221c846f21bc46ef1bb86ed1ba86e9 else (if page < 11 then 0x215c85621508532144850213c848211c846211483620d483420ac82a20a4827209882520908232088821208081f20708192054813204880e203080b201c7fc1fd87f51fcc7f01fbc7ed1fb07ea1f907dd1f607d71f587d41f4c7d21f447d01f347cc1f2c7ca1f247c81f1c7c51f107c3 else 0x24048fa23e48f823c88f123c08ef23b48ec23ac8ea23a48e823908e323888e123808dd236c8da23648d8235c8d623548d4234c8d223388cd23308cb22f08bb22e88b622b48ac22ac8aa22a48a8224088f223888c222c88a22248872210883220888121d087321c887121c086f2180858)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x26a09a5268099f267899d267099b266899826589952650993262097e25f497c25ec97725d497025b496b25a8966259095e257495c2568959256095725589552550951254094f253494124f893d24f093924e092f24b892c24ac92a247891d247091b2468919246091624509132448907 else (if page < 14 then 0x290ca422904a4028f8a3d28f0a3b28e8a3828dca3328c4a3028bca2e28b0a2b28a8a2928a0a22286ca122844a10283ca0e2834a0c2828a08281ca0627bc9ed27b09e8279c9e627909e327889e127809df27789dd276c9d727589d527509d127389cd27309c926e49b626c89b026ac9aa else 0x2aacaa92a9caa52a8caa12a74a9b2a54a932a3ca8e2a34a8c2a2ca8a2a24a882a1ca862a14a842a0ca8129fca7e29f4a7c29e4a7829dca7529cca7229c4a7029bca6d29b0a6a29a4a68299ca662990a632988a612980a5f296ca5a2964a582944a50293ca4e2934a48291ca462914a44)) else (if page < 16 then 0x2c94b242c8cb222c84b202c7cb1e2c74b1c2c68b172c58b152c50b132c48b102c3cb0e2c34b092c1cb052c0cb012c00aff2bf8afd2be8af82bdcaf62bd4af32bc4aef2bb4ae92b9cae52b8cae12b7cadd2b6cad52b40acf2b38acd2b30ac82b1cac62b0cabf2adcab52accab12abcaad else (if page < 17 then 0x2f84bdf2f74bdb2f64bd32f24bc72f0cbb32ec4baf2eb4bab2e84b9f2e74b9b2e64b972e54b932e3cb8d2e1cb852e0cb812decb792ddcb752dccb712db4b692d9cb602d78b572d4cb4d2d2cb452cfcb3c2ce8b392ce0b372cd8b352cccb322cc4b302cbcb2d2cb0b2b2ca8b292ca0b26 else 0x33c0cec33accea3398ce53358cc532acc9f3274c97324cc8f3234c8b3224c85320cc8131fcc7d31ecc7931dcc7531ccc6f31b4c6b31a4c673194c61317cc5d3164c573154c51313cc4b3124c47310cc3f30f4c3b30e4c3530a0c26304cc113034c053004bfb2fe4bf72fb4be92f9cbe3))) else (if page < 21 then (if page < 19 then 0x36d4db136b8dad36b0dab36a8da936a0da73698da53688da13664d973654d933644d8f360cd7c35e8d7835d8d7435ccd7235bcd6e35a4d68359cd663590d61357cd5d356cd5a3564d58355cd543548d4f3514d443508d3f34f4d3634b8d2a345cd14344cd073414d0033fccf933e0cf7 else (if page < 20 then 0x3ab4eab3a7ce9d3a6ce993a4ce913a2ce853a0ce7f39f4e7b39bce6d39a4e5b3964e4738b0e283858e143848e0e3830dfa37e0de4378cde23780ddf3778ddd3770ddb3760dd73758dd53750dd33744dd0373cdcd3730dcb3728dc93720dc73714dc33704dc036fcdbc36ecdba36dcdb6 else 0x3d24f483d1cf463d10f433d08f403cfcf3e3cf0f393ce0f373cd8f353cd0f333cc4f303cbcf2d3cb0f2b3ca8f293ca0f253c90f233c6cf193c58f143c40f0a3c20f043c0cf023bf0efb3be8ef93be0ef53bd0ef33bc0eef3bb8eec3ba4eda3b5cec73b14ebf3af4eb93adceb53acceb1)) else (if page < 22 then 0x3fb0feb3fa8fe93f78fda3f64fd33f48fd13f40fcc3f28fc73f18fc53f0cfc03ef8fb53eccfae3eb4fa63e94fa43e8cfa03e78f9a3e64f983e5cf963e48f913e18f823dfcf7e3df4f7b3de8f743dc8f713dc0f6f3db8f6d3db0f6b3da8f683d94f623d84f5d3d6cf563d4cf513d34f4b else (if page < 23 then 0x41210474119045410103e40f503c40ed03940e103740cd03140c102f40b902d40b102940a10274099024408d0224085020407d01d407101b4069019406101740590154051013404901140350094021007401500340050003ffcffd3fe8ff93fe0ff73fd8ff53fccff23fc4ff03fb8fed else 0x42e90b642cd0b042b90ad42a90a9429d0a642950a342890a14281092424108f423508c422d08a4225088421d086420507f41f907d41f107a41e507841dd07541d106d41ad06a41a50664195064418d061418105f417905d416d05a4165058415d0564149050413d04e413504b4129049))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then 0x493924c4909241490123948e1237488521f4875211483d20d48011ff47f91fc47d91f047bd1ec47a11e147751d3473d1c7470d1ba46d51af469d1a54665197462d18945f917b45d516c457d1584535141450113b44d113144b5124445d10a43f90f243990dc43590cf43190c543050bc else (if page < 26 then 0x4dcd3724da93664d893584d5134b4d1d3464cfd33b4ce53374cc132c4ca93284c8931f4c7931d4c593144c493094c193044bfd2f84bd92e74b952d74b592d54b2d2c64b112c24ae52b44ac92b04a9d2a34a892a14a612954a4d28d4a192854a1127c49d127249c126449892604961250 else 0x50bd42e50b542a50a54285095424508d4225085420507d41e507541c506d41950594155051413504140f5025408501d4065015404500d40250054004ffd3fe4ff53fc4fed3fa4fe53f84fd53f44fc53f04fbd3ee4fb53ec4fad3e84ee93b64ec53ab4e9139c4e4d38d4e293824dfd37d)) else (if page < 28 then 0x52514925245490523948c522d48a5221487521948552114835209481520147e51f547b51e547851dd47551d147251c546951a14675199465519145f517945d517145b5169459516145751594555151453513d44c512d44a5125448511943f50f543c50ed43a50e543850d943550d1433 else (if page < 29 then 0x53c94f153c14ef53b94ed53b14eb53a54e7538d4e253854e0537d4de53754dc536d4da53654d8535d4d653554d4534d4d253454d0533d4ce53354c953214c753154c152ed4ba52d94b552d14b252c54b052bd4ae52b54ac52a94a8529d4a652954a452894a1528149f527949d5269497 else 0x55ad56a55a15655591563558955e5575556554d550553d54d552d546550d542550553f54f953c54e953154c152a54a5527549952554915235489521548151f547951d547151a5465518545d5165455514544d5125445510543d50e543150b54295095421507541950553d94f553d14f3))) else (if page < 33 then (if page < 31 then 0x58dd63658d563158bd62c58a96285885620587961c5865614584d60d583160a5825607580960057fd5fe57f55f657d55f257c55ec57a95e757915e357815de57715da57655d0573d5cc57195c557055b756c95af56a55a6569159c5669595564d5925631585560557855d157355bd56c else (if page < 32 then 0x5b156c45b0d6c15b016bf5af96bd5af16bb5ae96b85ad96b55ad16b05ab96ad5aa16965a4d6925a4568e5a3568c5a216865a156835a0567e59f567b59e967859d567359c967159c166f59a96665985660597565c596165759596555949650593d64e592d64a5915644590163e58f5638 else 0x5cdd7355cd17335cbd72d5cad72a5ca57265c917225c8571d5c717185c557145c497115c4170f5c3970d5c3170b5c257085c1d7055c097015c016fe5bf56fc5bed6fa5be56f85bdd6f55bd16f25bb96e65b956e45b8d6e25b7d6de5b6d6da5b496d15b416cf5b316cb5b296c85b1d6c6)) else (if page < 34 then 0x5f657d85f5d7d65f417cd5f317ca5f217c75f057c05efd7be5ef57b95edd7b65ed57b45ecd7ad5ea57a85e817985e5d7945e4978d5e3178b5e257885e0d7825e057805dfd77e5df17795de17735dc57705dbd76d5d917625d697595d597505d3d74e5d317485d1d7455d0d7425cf973c else (if page < 35 then 0x6221887620987d61e987961c987161b986461898616171859615d8566155854614584f612d846610d842610183f60f983b60e983960d583460cd83260bd82e60b582c60a9826608181f60798176059814603180b60097fe5fe57f75fd97f55fcd7f25fc17eb5f9d7e45f8d7de5f757dc else 0x65219476515942650594064fd93e64ad92a64a59266495920647591964619126445910643190b6425908641190364018fe63f58fc63ed8f963e18f163c18ec63a98e763958e063798d563518cd63218c763198c4630d8bf62f98b762d18b262c18ac62a98a8627589a6265897625588a)))) else (if page < 42 then (if page < 39 then (if page < 37 then 0x67399cb67299c867199c467099c066fd9be66ed9ba66e59b866dd9b566c99b166c19ad66b19ab66a99a666959a0667d99e667599c6669998665199166399896619984660d982660197f65f197965d997465c996f65b996b65a5968659d9666595964658d961656d9576551953654594f else (if page < 38 then 0x6ac5aad6aa9aa86a95aa26a75a9a6a65a956a35a8b6a0da8269f9a7869c9a6a699da666989a616981a5b6945a4f6921a466915a4368dda3168b1a2b6899a256855a14683da0d682da0a6825a08681da0268059fd67c59ef67b99ed67b19eb67919e367859de67759dc67659d867519cf else 0x6dddb6e6da9b696d95b646d8db616d81b5f6d75b5c6d6db5a6d65b586d59b546d49b516d41b496d21b426d05b3f6cf9b3a6ce5b386cb9b2c6c69b156c39b0b6c1db006bf1afa6be5af86bddaf36bc1aef6bb1ae76b95adb6b65ad86b35ac96b1dac66b11ac16afdabd6aedaba6ae5ab7)) else (if page < 40 then 0x7045c087001bfe6fe1bf16fb9beb6fa9be86f9dbe66f95be36f85be06f71bdb6f65bd86f55bd46f4dbd06f3dbcd6f31bcb6f29bc96f21bc76f0dbc26f05bc06efdbbc6eedbba6ee5bb46ecdbae6e9dba66e91ba26e7db9a6e61b966e55b946e49b916e2db8a6e21b876dfdb7e6de9b78 else (if page < 41 then 0x739dce57391cdf7379cdd7369cd97361cd67355cd47345ccf7339ccd732dcc77319cc472f5cbb72e5cb872ddcb672d5cb472c9cb172b1ca57285c9d7235c8b7225c7671c1c6e71b5c6a71a5c5c7161c547149c507139c4d712dc467111c3e70edc3a70d5c2e7091c22707dc1b7069c19 else 0x7585d5b755dd567551d537549d517541d4f7539d4d752dd4a7525d48751dd45750dd427505d4074fdd3e74f5d3c74e9d3374c1d2f74b9d2b74a1d277499d257489d1f7479d1c746dd157451d127445d0f7439d0d7431d0b741dd067411d037409d0173f9cfa73ddcf473c1ceb73a9ce9))) else (if page < 45 then (if page < 43 then 0x77f1dfa77d5df177c1dec77adde977a1de77799de57791de37785ddd7771dd97761dd77751dd37749dd07731dc5770ddc27705dc076fddbe76f5dba76e5db876d9db576c1daf76b5dab76a9da976a1da57691da37685d9c7669d987655d947641d8f7635d88760dd7e75edd7975ddd73 else (if page < 44 then 0x79d9e7479cde7279c1e6e79b5e6c79ade6a79a5e68799de637989e617981e5d796de597961e577959e54794de4e7935e4b7929e48791de467915e44790de427905e3f78f5e3c78ede3a78e1e3778d9e3478c5e2e78b5e2c789de26788de1b7865e187859e157851e107835e0677fddfd else 0x7c05f007bfdefe7bf5efc7bedef57bd1ef37bc9ef17bbdeed7bb1eeb7ba1ee77b95ee47b8dee27b85ede7b75edb7b61ed77b25ec57b09ec17afdebe7af5ebc7ac5ead7aadea67a95ea47a8dea27a85ea07a7de9e7a75e977a55e937a45e907a39e897a1de867a11e827a05e8079ede78)) else (if page < 47 then (if page < 46 then 0x7df9f7c7dedf797de1f737dc9f717db1f6b7da9f687d9df647d8df607d75f5c7d6df597d61f577d51f517d3df4e7d2df487d1df467d11f407cfdf3e7cf5f3c7cedf3a7cd5f347cb1f2a7c9df247c8df227c81f1f7c79f1d7c6df197c55f147c4df127c45f0f7c39f0d7c31f097c19f05 else 0x7f99fe57f91fe37f89fe17f81fdf7f79fdc7f69fd97f61fd77f55fd47f4dfd27f45fd07f3dfce7f31fca7f19fc57f11fbf7ef9fbb7ed9fb57ec1faf7eb5fac7ea9fa97e91fa37e89fa17e81f9f7e79f9b7e69f997e51f937e49f917e41f8f7e39f8d7e31f8b7e29f897e19f857e0df81) else (if page < 48 then 0x8152053814a04d8132049811a04380fa03d80ea03980da03580ce03280c603080ba02c80ae02a809e0258092022808201e807601b806a019805e0168056011804200d803200b802a0098022007801200280060007ff9ffb7fe5ff87fddff57fcdff27fbdfee7fb5feb7fa9fe97fa1fe7 else 0x20e381fa07c81ee07a81e607881de07681d207381ca07181c206f81ba06c81aa062818205e816e0598162055))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<3097 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 64, refAt (2752+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg44 : ∀ i : Fin 64, refAt (2816+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg45 : ∀ i : Fin 64, refAt (2880+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg46 : ∀ i : Fin 64, refAt (2944+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg47 : ∀ i : Fin 64, refAt (3008+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg48 : ∀ i : Fin 25, refAt (3072+i.val)<8420 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<3097) : refAt i<8420 := by
  by_cases he0_24 : i<1536
  · by_cases he0_12 : i<768
    · by_cases he0_6 : i<384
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
        · by_cases he3_4 : i<256
          · have h := inPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := inPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := inPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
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
        · by_cases he9_10 : i<640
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
    · by_cases he12_18 : i<1152
      · by_cases he12_15 : i<960
        · by_cases he12_13 : i<832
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
        · by_cases he15_16 : i<1024
          · have h := inPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases he16_17 : i<1088
            · have h := inPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := inPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
      · by_cases he18_21 : i<1344
        · by_cases he18_19 : i<1216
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
  · by_cases he24_36 : i<2304
    · by_cases he24_30 : i<1920
      · by_cases he24_27 : i<1728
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
      · by_cases he30_33 : i<2112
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
        · by_cases he33_34 : i<2176
          · have h := inPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases he34_35 : i<2240
            · have h := inPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := inPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
    · by_cases he36_42 : i<2688
      · by_cases he36_39 : i<2496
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
        · by_cases he39_40 : i<2560
          · have h := inPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases he40_41 : i<2624
            · have h := inPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := inPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
      · by_cases he42_45 : i<2880
        · by_cases he42_43 : i<2752
          · have h := inPg42 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases he43_44 : i<2816
            · have h := inPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := inPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
        · by_cases he45_47 : i<3008
          · by_cases he45_46 : i<2944
            · have h := inPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := inPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases he47_48 : i<3072
            · have h := inPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := inPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 3366, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<3097) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 3366, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 435840373079740205 308436438722219021 107878830712366518 310679854583712798) (.w4 335345349428583942 112810968929342269 373027747432173230 21042094970309394)) (.seq (.w4 372883994882804962 265790862137306758 103937644084271826 62849521542827670) (.seq (.w4 130823069832125602 239612804722789190 75933147117596758 419092611861123242) (.w4 265790862207953253 272680728666769082 132225904036519170 60319137125696782)))) (.seq (.seq (.w4 116038555260487286 372897094375637006 265924049073144950 241585904136166786) (.seq (.w4 33434016458681322 249742682535299826 62852077128061710 172757807834804326) (.w4 168400279879885810 173460446969794730 130823069832123114 239753623999548230))) (.seq (.w4 378661987774867978 216993578483358795 266318345639631997 378654419900279306) (.seq (.w4 6731770684670147 25517568215556189 378654982316730890 214601041179083471) (.w4 241541018611417369 378654394107406858 6168820730724523 10038063699142209))))) (.seq (.seq (.seq (.w4 378654509855910410 9546520454398231 25368227907698961 378662592998648330) (.w4 280747660767698559 274763170466569877 378662623295678986 277088486067052187)) (.seq (.w4 281377841009204893 378662644776675850 274414473785810607 277155802257891053) (.seq (.w4 378662610413005322 276103323647647375 279266757209038473 378662563170331146) (.w4 274555211274296931 283207711825665957 378663074275109386 285251260399263807)))) (.seq (.seq (.w4 286585523215343629 378662923954399754 287080847749586867 283348522328465385) (.seq (.w4 378662863821842954 289754860030828411 282081988012482633 378663246072752650) (.w4 297636159386067167 292918834745385089 378663181658335754 295384359570284707))) (.seq (.w4 295733580217524349 378663254675401226 298762059293958375 300659675777802629) (.seq (.w4 378663413593778698 299325009247904123 298548497488355609 378663301922662922) (.w4 297776896874553619 300237390298292545 378663340578941450 301858284040659255)))))) (.seq (.seq (.seq (.seq (.w4 303474313875759389 378663520970582538 304110083856441823 306852241229554161) (.w4 378663606873074186 307769258557088303 304881877737873869 378663718540388874)) (.seq (.w4 306502621160710807 315859466254098953 378663855989565962 314102445538976535) (.seq (.w4 316281987956810537 378663894644664842 317198670285677371 314311620170162945) (.w4 378663830218320394 315791295400813311 321490013760333273 378663916124350986)))) (.seq (.seq (.w4 321702269917242191 317830160458261345 378663971955517962 322828169825133443) (.seq (.w4 317689607653499917 378664117984274954 321420794940269579 319519057563165581) (.w4 378663946187287050 321280057451783019 321067174230041489 378663941893761546))) (.seq (.w4 317480145262650215 330637267603628893 378664362809469450 336761181185287407) (.seq (.w4 327822994577892633 378664337037044234 331553894111290583 333311653544535225) (.w4 378664474481109514 349427555149063511 336408037202142541 378664564678306314))))) (.seq (.seq (.seq (.w4 327191031968212395 338800308216210517 378664255442889226 347738705287226507) (.seq (.w4 339926637619783141 378664599041321482 340561093374420427 344008222350583453) (.w4 378664800908585482 348020180264199815 340771148449261109 378664659171650058))) (.seq (.w4 345064693005985283 347526668149401253 378664624818203146 346331330402362851) (.seq (.w4 346682058535675385 378665019954407946 349990505103009619 352311832947795705) (.w4 378664878225730058 354494104734574287 357659943404644169 378665041439468042)))) (.seq (.seq (.w4 350412717568468839 349074844945819361 78615151531895306 434391435468540442) (.seq (.w4 308437297584870206 60590819584583094 75932455851859462 62844526357844802) (.w4 90146147394957371 57354510170262178 173155561252002798 95774775365803506))) (.seq (.w4 81559708906758070 109004524124440266 58768615589088270 248195854307362926) (.seq (.w4 71427447396961094 82403025645667958 288587397528881690 633961035531510) (.w4 434390267385676922 257908759720308830 81816931346617010 363322641702915114))))))) (.seq (.seq (.seq (.seq (.seq (.w4 82404198576100158 21041618430005974 98593982941822994 62852545089571722) (.w4 136731609105898658 171636679636881030 283951169638019131 44692959541266726)) (.seq (.w4 40323272541798998 131386706974279346 257911328316923462 150101670417996966) (.seq (.w4 64992847661043502 58762881765814285 363457877406321574 107885651015179338) (.w4 323774844797520926 248051315798118570 173467817094089542 257909322456832670)))) (.seq (.seq (.w4 60315455535026866 173178156170415670 58907321276240702 430165522737989254) (.seq (.w4 45952566317490186 493077297562870 40322517027323922 241585904136159758) (.w4 131381617522322410 33434016512285626 64957843504967738 435800945097387654))) (.seq (.w4 130818594650402910 48919529556089742 258050055728599874 150101670418001766) (.seq (.w4 418073957113464942 243946505278664626 353198825746430 37652567422469438) (.w4 123641901586124098 133497382614413298 35536329935493774 131100765163431626))))) (.seq (.seq (.seq (.w4 170368001771645114 381894505769405262 114633001701805550 396254372127508154) (.w4 239330633981433802 19892449335120678 2604375856054858 369374581400207366)) (.seq (.w4 431293810640621214 323770661486930030 214280125442233010 35536329866812050) (.seq (.w4 171629927587713830 169659117757050975 163192833892359194 131522389399118134) (.w4 170367868907880554 79729739329898770 60027504514762426 214279361057064614)))) (.seq (.seq (.w4 150104410609097362 243969855846393931 40041170541943506 131661069295353866) (.seq (.w4 435658184794121638 48495259975881486 362191927139308334 124344536732216350) (.w4 72834981077781874 60589320597211410 35538060553946814 381899148628000874))) (.seq (.w4 214138627929482954 172481095793973902 258190797450585074 75932455707153130) (.seq (.w4 265373128306691566 83249645709110730 331370425779163950 75931704336649898) (.w4 123474549436649642 421446507096772034 245518466448041858 101549672254213842)))))) (.seq (.seq (.seq (.seq (.w4 132092245444336642 24007691552796762 63263436050469590 60028260765215622) (.w4 93242251905409658 131386144203152266 44543430116320458 125480761868360470)) (.seq (.w4 132092013533530222 412760455532584102 400050324687884829 430450785822780278) (.seq (.w4 400084508064031730 173321414617410377 109003025217563754 245518466448041398) (.w4 252275046926982026 20899884549082774 239753756780593166 132092013533540442)))) (.seq (.seq (.w4 418178471950884006 63407218676662954 310539100252079878 412443804776737898) (.seq (.w4 243969795421569618 435522270439345814 258052065706708650 125469788143424178) (.w4 361040133948119946 265790862156172518 265363779393363462 83259511249513950))) (.seq (.w4 75932455851856686 413183372310023662 211121571440533 239613448766685778) (.seq (.w4 276765250175736478 298445794925423486 23997187405194354 236651566442548834) (.w4 328313255277959758 328275369248631193 123641948817920830 125471544715971162))))) (.seq (.seq (.seq (.w4 412444345014781690 363881755361510754 404270202948594559 8797065871305862) (.seq (.w4 169667707538189182 364162024369758498 133494646757590518 239612796007026310) (.w4 356144093600225950 150100360421640302 69042369487803150 71995671576250202))) (.seq (.w4 101544415135205958 104783232699800386 243978772198497111 493932019000458) (.seq (.w4 418202075880030214 239607053781500586 246510237803059870 246232191077130118) (.w4 356141503632968710 102388380657586958 339681123215154126 109144969605615054)))) (.seq (.seq (.w4 60590437294213142 257911328235267970 125469788143424178 435515256656305034) (.seq (.w4 101836180746735286 239613066654060334 326556176681867210 25126806528789046) (.w4 128008264399791210 171638032305291790 169663025881616074 288585980231755782))) (.seq (.w4 44686641548692946 60870829896565398 109285999045576370 265931603920620570) (.seq (.w4 332082175004969998 249742682535300046 214274743947043954 258050055728601922) (.w4 305765546 0 0 0))))))))
def a0 : List (Nat × Nat) := [(2382,7068244336985348755809672905938553776677415282740108195078726145203372128),(3097,191584050508059072483915870485773710985535116801032326),(1810,4908882930626186094853228325421140),(1541,5783698),(1823,1161947396230397956),(1892,401136703612784008418465726468),(48,84025878873764902746644486),(47,84025878873778097288830982),(2071,10256777044238889312262),(181,92489392754849420289663010),(179,92489392754851619447136290),(1524,89610868801540),(70,85234952285346520375713802),(1716,1522279352254513236),(42,83421342167986188962668548),(43,83421342167972994554699780),(2448,10182981059645284720644),(71,85234952141231332299857930),(69,85234952285361913672728603),(67,85234952285361913672720394),(68,85234952285361913538502666),(180,92489392754851619312918562),(1951,705098961886539129324040568619183632384011),(1994,48966882747163047201128452),(1957,45365016840330807578945551684977573895),(1952,5780803687473921227126012203253767),(1958,314474553448762054457375866887),(1968,1094393401819840516),(1959,384633069616002366354540541332245862746531554945761291),(1999,6856147738399651824594389188132869),(1963,705090987329741951453310412913937320345610),(1949,1282544268706666753132218449954),(1979,18963766376411095646213),(1969,10506748722843258803974797919666218),(1955,10404369013426366930954),(1961,185825116241993),(1954,12470571013659006066772),(1984,436964432404815115757499973765172306804796),(1944,10425440812600920118571245785759758),(1950,156560099876087988832452619),(2025,82513799388180557294993439),(2012,675982965502010597880772165663),(2063,2576170587371575792604141700210722),(2026,82513910118193942913163296),(2051,155351174033945464037269538),(2036,11289920813158069854242),(2028,85406671539639518185709641027228549146),(2039,18963766376411095998498),(2042,6105287573672501555145653581086731),(2013,940936588811575940590605090876),(2014,483243166613061693017487155335956620017726),(2058,10425440808671099539092102638223371),(2066,2609360072441978652929759299067121811058868235),(2004,18963766361566682038283),(2103,58988670803805222527221420760129683470),(2114,483223892523067553810019642727760373317643),(2080,12470571013658871758879),(2081,85405495192081340670963585137823432738),(2088,705128207701468450353491220569739961319431),(2098,705087995755514478111181856707068406366219),(2079,7728152694819198496013603373187104),(2101,50348688831203269353346674868307443726),(2105,85407077187842774963631258996658257931),(2122,154159102633103523805436888228510807765841162899914760),(2145,23202765913204505221594182742881737657698000060421),(2136,73672178286602),(2142,513468637676904482),(2126,85406103664369449261674439198940282894),(2118,412443498932285515503604576162285642825762),(2121,190084183192610475001480296574381915963953078287319045),(2116,1272640143855646388328944066594),(2115,7180809885547255259931495623213090),(2128,10425440810485041666318912284885003),(2133,1272675507961352341293919445026),(2125,277689354772605499058667900475459613343755),(2144,18963878970800900620322),(2119,84024808962627871260729350),(2156,599231895866448325389876535330),(2167,10404369013426501148682),(2160,316951038064029605763828228130),(2172,683387635040201422722537005060),(2180,155351653856492152212963335),(2187,3150941048712012753881617326371887998712706414645063442446),(2186,12153940330548445005973039594261020621995192294776914154225698),(2163,1272675508035139317588757651490),(2166,1272651327268028053238740959242),(2213,461453796570430796465405918673536542916642),(2177,11289920815357227327522),(2178,10256777050288418005015),(2244,179608139456204866206793266625822930620537726268719115),(2245,10709345027334150793586570407641102),(2231,1272636817464733830455578869771),(2250,2535583481616345071144952347860997),(2247,63145185571179971717973460792186994715),(2254,33898234841782765105606655867678236679),(2253,277694339823884411745129675327324702212103),(2240,18963766376411096014882),(2233,211460091753239414724320935331365729793702858707519759903701196834),(2239,307043587670827071507836600396),(2243,699662751974778552455499755703899309695010),(2422,2576175539132138794012911862038557),(2284,10425473007504016460916819004506123),(2259,7484763779575378450926235552423968),(2285,155355933510110155681054749),(2264,154159193976959942037294109685830583747890800247291915),(2258,34458149400179218926116870),(2272,4649092969715261456457),(2293,4178490849580777772910759347625989),(2307,943348999768054046502747897873),(2257,174245675670388461825035203491882090987527),(2306,115154907198239988410613792),(2283,20462450343207732677120954826100819847309665976334),(2275,155355933501090861798408221),(2270,58988630234034254992961082670312931340),(2266,705098961886539132346650292584185839501324),(2282,20771499851685399059793245323309301771),(2276,554005431363117090),(2281,10182981059645553156100),(2265,58988630206797759928269532188316508172),(2255,10466099725527521404456143845269511),(2263,86071650620915420838684601038844174347),(2349,370254135038484045839323379257845200592910),(2363,3033121874235261303515737528717646353389436934),(2392,10425549759787079429345917448437774),(2374,33897849475990321532310336732401901575),(2329,750230051703232235886997045310),(2357,19111340329000772427810),(2355,156560099975179826025365538),(2350,675953951282339846781048979487),(2368,21269960407055123139517818018161893388),(2389,13061028953604900904970),(2482,729601832002830340),(2387,734111479413972998),(2390,734112579865141252),(2410,19111380865794324258850),(2324,50347086498561660164291377382415646779),(2325,50347106803254184523098646277851168827),(2407,18963766376960113598498),(2338,157769025767764060604555298),(2470,87733469589189871115670728247662059546),(2425,34458555228541691630034978),(2415,2555888177768071633081286139273227),(2418,88065492614592794648040311631949045772),(2419,705103946491528279355272955128115358031914),(2471,58988914180341065364125900569099608075),(2444,10256777031044749778950),(2465,1252017190694215686),(2472,88064153975552304213716016483893624843),(2445,1058303802950842188836665383825417196558090381043053894560670957125646),(2421,1272636817464657254966248980491),(2432,10425475487315022627513001721831458),(2451,750230354119154580281386238014),(2473,277691182907312713992280441126768840081415),(2469,878975815493759358654223040526),(2424,3306347239948338995246087113400337),(2460,734112578925617156),(2430,3306347236622280128593937851301905),(2463,15712536553064167692435853226783041832372700020747),(2516,12470512457517732904989),(2486,155351580060496011723399202),(2494,314474553448708011261982048290),(2503,18943669397950817673844307641009053703),(2483,18692368809988),(2518,2341843272087772423375630805215121212092126660394857283614),(2514,19554062176320548446213),(2541,710549795476758397755567069372327513473058),(2521,34458555228543890653290503),(2489,5976918237774684403127610971368122427273199650),(2488,1434568488775517656529271600034388546161240596322432819212),(2690,7200483215653227565871038747213828),(3085,42207552918415791026529714943784648734),(723,1563313835490935684445280919308416379753483568000390463518),(880,862823206820036802639883237841511103626600699555169530239558850707535),(3094,12806728254381050433951159635522688628567441206385216231694366),(2935,12806666940341836470828072478483779201643895810464729427992606),(2930,50014738944699744206940044484531208197),(2120,20771662170395440044235824698390495237),(2783,318523239229075951031158073806362784276485),(2332,1174414090700269411349590585482663884712098272557338085825116114934582565137012726629698598742431048954789904)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 75932455707157617 248198130711334610 101836180746734406 108978609468018478) (.w4 106335433923167922 435524765846014858 125470578508761926 150100703962411062)) (.seq (.w4 426940281717854954 426975182607164402 394416817599486741 238772489872803226) (.w4 333455405792304282 343475846964513194 257486517390091818 257628856574871162))) (.seq (.seq (.w4 48350605311808498 434147876627487362 130114464741791193 280113273657695378) (.w4 394708463097154142 425949668815218214 91985196589459926 166423358088877470)) (.seq (.w4 429606893440411906 304063362968389190 209353398724403282 238768431229373966) (.w4 259175985638612118 418065096860043362 81705978390193866 60448600299866810)))) (.seq (.seq (.seq (.w4 59885633189251462 362189788207712618 261281000466746206 279582831215323750) (.w4 393577203113204358 238487527544391006 131670401554689894 425948092596945846)) (.seq (.w4 187113005815770206 238768431438835634 418065096708529302 81705978390193866) (.w4 60027504526297786 191756303571945126 109153577017617438 157845066853582522))) (.seq (.seq (.w4 214139899170331258 426931159025524490 371595153813866594 314061415424132506) (.w4 33436627610962498 65666929847773518 397385297284771818 208936812384563250)) (.seq (.w4 114634380175290334 97041446817696998 59885671809877674 349388788817921718) (.seq (.w4 157842945439110978 255943880941834230 214139954987342994 426931159025524490) (.w4 140778526085548130 383449283619660706 343474086028712678 24281251993166274)))))) (.seq (.seq (.seq (.seq (.w4 371621772691181158 126175021904242278 75513571926019798 300263437900645786) (.w4 141661144725784850 71576577097673694 238627697974773434 48347543000259738)) (.seq (.w4 102397486023249942 130683289947014850 255935243838626698 257342777615128518) (.w4 51724985102536735 80714274853029314 43841503955322310 492592032711526))) (.seq (.seq (.w4 40044078423937058 108587822363903094 301538493697565798 263253481417415682) (.w4 145181678163927458 18375105030325598 359236762252280758 97745310619478042)) (.seq (.w4 109144106279962842 60307871380605202 60167129550489274 266353670598887094) (.w4 135041835722811922 238628265092517778 257768572100221570 130682048905287622)))) (.seq (.seq (.seq (.w4 200168174053034082 303221433394605778 249040086309606622 301534082545949610) (.w4 272688128728574246 212028596309531258 14707426402966930 279580516308156422)) (.seq (.w4 60590819560197762 257343344571647670 303261393940061290 58195980120040429) (.w4 432556685676315870 276064909451002998 249742682535305870 102397546146636202))) (.seq (.seq (.w4 60307871414553306 60167129606194890 261289860983359174 158827751217108870) (.w4 126175021751675866 238628265092517590 259035209495419522 130682048905287622)) (.seq (.w4 395018044491237474 359099400323411657 255939096434909818 130682048905287622) (.seq (.w4 316846230437305226 400332525154271754 331652429333467390 12033508480982062) (.w4 96619831354786662 495070214032146 44545255514375850 243977874345757398))))))) (.seq (.seq (.seq (.seq (.seq (.w4 132085554008105338 75512197417081858 238908430098565958 351074511650495646) (.w4 151652505862740610 424080216660057234 29884476005747286 44543700680246118)) (.seq (.w4 238762633165087098 76526569817575030 44685555141253909 9359955684818962) (.w4 45501140187680374 40328542466671898 301538493678814518 351070633288735790))) (.seq (.seq (.w4 257487097105947266 323321413249598390 30751894972990102 314058039607492614) (.w4 314478890548006454 153053953848839306 130253565544705138 90286790643756822)) (.seq (.w4 116039899610155222 289153281119431014 238624481314933462 279582882795297410) (.w4 159389833484242562 83254090817279950 75517716662784418 426933022949448850)))) (.seq (.seq (.seq (.w4 29874511928438378 503917803933306 33425714248091322 155306805558576370) (.w4 387669720569813782 257486521580326570 214418191569329306 257343357453277830)) (.seq (.w4 59181898465713723 212053328330778 133076879530722130 8518327081700986) (.w4 372040570539155518 425533035401646398 122102993343553082 72694028843552110))) (.seq (.seq (.w4 104791294399940274 214418410470838702 249886963416109490 255942081413323638) (.w4 257486521580330130 279581555650665626 101544402220030598 426933022949452762)) (.seq (.w4 108546767916969642 97610847807146962 248192865086286810 420325537887095622) (.seq (.w4 435207553444818538 192180908339694706 257346308223602970 130682048905288862) (.w4 426931450955368546 395020797723618986 184861368951448837 188241400923630190)))))) (.seq (.seq (.seq (.seq (.w4 126175236468715218 405822445915442702 200486206655900270 129690336580276818) (.w4 238628265181126722 126179020487989890 258890688222924302 82414668406824134)) (.seq (.w4 345586767609927238 300263437895534134 133638154616773778 249042589982068378) (.w4 75513473135619878 130682048905287622 23996732012795223 421693164032826558))) (.seq (.seq (.w4 177971017422932262 192184301213258282 249178925155687570 255938821698558886) (.w4 238910418635130978 51582043081641602 167553084609070430 493515418837806)) (.seq (.w4 243968996607198450 257345788490097018 167309555754932866 21893138429706893) (.seq (.w4 180500821760213898 167273778659269230 130263418304137822 126597449086735702) (.w4 60315258924502698 60027478764488366 104928965295809146 71573334562778918))))) (.seq (.seq (.seq (.w4 60730083894036578 60448600301575050 238910418635136258 47754361844338306) (.w4 47922654852884802 180356566928261126 424682971336611742 255939444308250282)) (.seq (.w4 258893896463752338 238910418635136198 126175236452322946 31877601633542491) (.w4 407650874525680566 60308502761516754 252275386243418842 154851926779829182))) (.seq (.seq (.w4 73961568392776094 433543673341479330 247494417613261398 286582576663433650) (.w4 29907620414161790 33425713986340450 266213079038759230 30752921637560346)) (.seq (.w4 635833459999458 351082775361163518 159249323817764190 257343125433423822) (.seq (.w4 257627830299466366 214139997956021406 75509650602270474 192216088161881814) (.w4 177541816912912629 167875586 0 0))))))))
def a1 : List (Nat × Nat) := [(3033,4564052244712061833840779883708446),(3052,21270224108097786105101789194359160843),(2441,62477894483407271795928352165819523145),(1362,345764273507736440120237177660809847242782),(996,190085919595640047589524336284029863557813007276032016),(2551,2854801675767790175855382263156315782665470025),(543,21103969169341064328195550461189963787),(1803,175111007507383108651833493736525075377447718116147211),(2844,38882495052247919945274656451526410251),(2806,345764273507662160090991712872903375061022),(1970,2596457948432082999775933042556957),(2134,866192787521723813961243464754577355621951297678521584672699050221598),(1281,8669385452572272936835797736721657373201765953637149538685508768749682699),(1365,12907278351808343133716236437477800925056546541903988497178654),(1280,519993664674607811263611712260872335646755)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 57320843079914505 244678615532766142 180223555851322662 43841503913772242) (.w4 432556689787913638 266066873915606134 61158863522831758 103937884583036586)) (.seq (.w4 59885663396105878 255936987595350362 258894467594001554 238908421517286594) (.w4 426931450955368546 133642299197697642 192225051759021570 356280901115519789))) (.seq (.seq (.w4 91984818584884506 184578150310021414 164464573473565294 104927402040427762) (.w4 265371845317562010 81701443055066114 50456097078845858 60589329141399970)) (.seq (.w4 60448587347332758 261289809667629506 177264744425531130 126599235732967706) (.w4 257346307980201474 257627830299466366 238910418635136158 140252477096267394)))) (.seq (.seq (.seq (.w4 418073536476943690 122233451941964762 192778016167768098 278732814152174617) (.w4 316874473112415554 155304838471943774 82403734482785638 637989503174266)) (.seq (.w4 351078549242323394 238768431236056710 259175985638612118 75509650640148422) (.w4 238908430007077702 257343361553210526 153061560000222215 58899603126030762))) (.seq (.seq (.w4 290412367767864146 155307836350071734 433272188490420354 122093101923894902) (.w4 60307862744139794 243971419009910002 132085562598039930 238768431233571842)) (.seq (.w4 101548632881044630 151652269647666030 48351193705158606 257343357310800306) (.seq (.w4 15554136159853503 340795834510942242 129694266437996146 369939030228536886) (.w4 86767606025760486 433262198433843270 433685411572822058 130683290128814398)))))) (.seq (.seq (.seq (.seq (.w4 247212946931255394 214421416998280058 266208157067319942 340487994056973706) (.w4 237355125248304538 50607228134293514 238910753701954970 257627830299466366)) (.seq (.w4 18367262330133694 118011310191248042 372042855513137042 122656421317517914) (.w4 72692778954984126 92545144600070174 247067759697004294 338659828170824566))) (.seq (.seq (.w4 20618061627852022 314056617945662314 335733816134008898 9367523443413418) (.w4 214136042367943338 249884270452088586 290412827397264390 257627254773846450)) (.seq (.w4 18374095719308438 238904191067559886 100002512372997278 351810763784390338) (.seq (.w4 66087540172852237 75507696259501082 289992056914676006 73537178135103702) (.w4 82403734400863374 289149145130930430 180359951180438462 75513516088698846))))) (.seq (.seq (.seq (.w4 420325537887095622 192189094353514090 103937884394269659 308046751934259762) (.w4 308014952242549017 191759107913618774 75518691525602922 396259576676462250)) (.seq (.w4 143802916183158771 98027459874465781 60026396413856790 73959820090607698) (.w4 143776558052219762 133492769849543270 420325267243865418 214139366594387050))) (.seq (.seq (.w4 426931159025524490 174879439831733579 168677957982817810 435939697176714386) (.w4 263253481555568102 130683290206806434 101544415214244538 60448600333692342)) (.seq (.w4 261280983286352602 214139899170328754 174871669244795526 283943069175057902) (.seq (.w4 60589526759583658 349383132071528118 150383153953578242 214137940584508854) (.w4 238909697120869534 420360451937087334 56506709313126997 32451542432419430))))))) (.seq (.seq (.seq (.seq (.seq (.w4 244957552044212738 426962430690532154 182185153296532237 27948054602785470) (.w4 58194962172806714 93803290665617010 245383295156293246 26355958614529734)) (.seq (.w4 161919298549515062 84373844466401294 130396072594183558 93803793077176814) (.w4 245383295156164094 205130148611165882 30752698132895231 18367215068456390))) (.seq (.seq (.w4 245383295049335734 56507658535078507 38211669101970454 198053972103994162) (.w4 115617339272404018 82686699895723710 37372046282132998 108442313246839970)) (.seq (.w4 109145467784595818 60026405022927370 61015961119164090 106475578661209766) (.w4 131526855924060770 384010210587771890 214283488671509142 263538993755658898)))) (.seq (.seq (.seq (.w4 417927528911412514 75372804371453546 190494411894887202 243694329493000142) (.w4 417967983086607122 55804185859262009 417642514675467878 66783269245231866)) (.seq (.w4 377822623094867642 245242553372847650 133638455093694138 90285827348729346) (.w4 79027774112205458 357127490657001698 132649066388195378 106475471378778210))) (.seq (.seq (.w4 279968095017305890 66641114217645746 129690328083535074 241297449774164706) (.w4 133632549671606990 64250561216190406 238485977073387494 126740570087294270)) (.seq (.w4 126177641742802398 214280675312996774 109112784282393234 421863982420264634) (.seq (.w4 57609692417960342 212439873684690 423272009927558710 204846663836833278) (.w4 209072816817903342 245101811586243274 133632549566880570 48347177886093734)))))) (.seq (.seq (.seq (.seq (.w4 192325987785578370 359233764078032575 214230861940330 52708042716677826) (.w4 259035256699690242 248056126313274474 211741026742639486 192322629138192274)) (.seq (.w4 245101811586243274 133638455146912570 37336871302925838 35540229583601734) (.w4 214283488671509142 247635618862013074 243832064545722434 146480394593963706))) (.seq (.seq (.w4 57632630748153449 417644219860986746 293660278081523302 210897164364095714) (.w4 382316507633878714 377822623199201058 132652566983683618 263398260623738978)) (.seq (.w4 93813697375940275 426927284775621886 167833468836054698 382748516919346854) (.seq (.w4 382319806184363970 258185226761345810 34552785532722322 24007692563055198) (.w4 34593721971967298 78885396004019989 263398260724401910 417611128208039202))))) (.seq (.seq (.seq (.w4 210899140044456918 94929687731608210 97040540547883234 315044202827679426) (.w4 239331913815889858 214274786739817218 421864471907731554 210730885800856530)) (.seq (.w4 129409673575868622 128012236844761098 82825736378715230 378515177991636826) (.w4 129550303309930798 245242549076826894 262412612868709706 167974150440655631))) (.seq (.seq (.w4 127860083380135658 35537940273889298 38211669375387186 245242549076826770) (.w4 56226337395154090 31878795658331762 187544864619430838 244961035544760966)) (.seq (.w4 48910325438552886 66781765789097438 60590952732100378 61011567437088438) (.seq (.w4 37056581863546114 367537074021008958 184271254354593094 377680738777636274) (.w4 82413960870827606 35536291298088198 5383 0))))))))
def a2 : List (Nat × Nat) := [(1974,21376401831320971331791191411765671128902572195851),(2499,8377261630466613135181622753239116),(2188,42539859949558738509365619446959046729),(3068,104913069377598719521852152651751664473572639951739869209394462816),(2986,557135283778327860576267010078),(666,187856970570377067311311983138790323634187),(265,343038523766656435563862503161081178439692),(2969,557135284442464716813618380830),(2997,2698708710706683972620625666857206601294282782),(1455,23478202550556203277457646968296323197672832090128),(1040,2810220603474926144753848597754308795736645648),(2988,104502195498359227360391323176872244773784681745276096543154094086),(1494,6957769208535532911415306214318027912711089382524517165269482182604873775),(245,41873278325173888018321694626169462789),(1819,319898991989768431336340795033332130889867),(1520,23021159922642559809987172560398683740817416626181),(2719,866180857312308790635972549846173355553017511989519655246572751667206),(1731,142241017813925695659888016867798199592602643746885243033919059964912853462688492028491040885719609761808),(2490,326704970154421671804099763939883518107660),(1345,373490816446217628615031162096258746230940189104377535660450319260717584667243167170750621344801034095886363337122420464411309997477902426423307)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 239334761208026373 114215908732637866 111678695333496974 60589320597473130) (.w4 251288630202664646 383587998241725410 421867040530181886 243829191468452818)) (.seq (.w4 258186785961479866 126175026119381058 262272360536674006 37343494270033186) (.w4 35540229609947206 214283488671509142 192886588453624466 132652524050132694))) (.seq (.seq (.w4 126737958826608738 1173959707925674 211147044363718 2604195484860982) (.w4 129549590665308010 47225280931371722 37330935573184618 369370608436576326)) (.seq (.w4 72834615908439222 59885650334517522 349388788481984182 205834931346675654) (.w4 421866452119394058 146445210221878034 133634095749600958 34556122919307362)))) (.seq (.seq (.seq (.w4 247633965287803814 95211133585097687 356702284591859386 128576836130380750) (.w4 64249762484127842 916526020921082 391603051358520878 23996796580074098)) (.seq (.w4 132652566983542082 208224981833027286 311078175281060734 120973352494107778) (.w4 60032070238406626 66641230440498866 245248214085345158 126737958772477626))) (.seq (.seq (.w4 247633441273879434 259603269547427618 635081829058150 245096043272929286) (.w4 311143612257082170 72561593473632321 32445060549552586 130394251661486474)) (.seq (.w4 207518872126168182 103347920308870014 93101011903122794 391181882883245746) (.seq (.w4 98598028937207686 430589517555632102 241441700421109498 248057702467312442) (.w4 133634112947817286 48910127835580514 269027562569536822 60738064091230159)))))) (.seq (.seq (.seq (.seq (.w4 72130189779339118 198796772576265990 131523162184811418 47367658908753014) (.w4 208227447179385650 55497174268058494 58055186756994618 131522384819720818)) (.seq (.w4 322365284114695094 60027023484071634 272688360768736386 132652566983678770) (.w4 208224213071633886 247633303799400742 33437198905281899 103091964775706694))) (.seq (.seq (.w4 57775687527107614 59883807794071210 313641466438944438 75513146711414726) (.w4 358784614674931166 182748502677849346 131250908530546130 86907407270880486)) (.seq (.w4 61152476754021234 266213078916204202 424677215856428742 75509710737448194) (.seq (.w4 247633960964922250 66642931167440679 261427867117236010 313640710713061158) (.w4 63405925830298578 430597763967420710 101547928459740526 247635180872208006))))) (.seq (.seq (.seq (.w4 75509710645702358 126597221338258910 417926223235714578 37343494413823658) (.w4 421020746971938886 158260390144446726 214417697564466046 154182722741277138)) (.seq (.w4 258190776128445254 133634095749600958 417922276312559210 57636019463820991) (.w4 241442525035693674 421904015775570742 245242548901713813 90427472053317583))) (.seq (.seq (.w4 430598004709599730 275363274942257838 211735492232758 206537115450552022) (.w4 47507112194939514 268708791137146082 118715668563701614 60589320597474334)) (.seq (.w4 377812907878583138 58905122327571050 114214083350300294 127867518150056782) (.seq (.w4 48347285139566174 296191006044260186 66924088171370370 369789711362895542) (.w4 262272352244935266 206540315321769278 75509710704024186 145034833094843870))))))) (.seq (.seq (.seq (.seq (.seq (.w4 206541664031774043 145035851053599558 256324020884017574 420770895844418186) (.w4 33426117721267721 427078377583087262 102247634357783582 420741157802551794)) (.seq (.w4 66228655724501834 64249203984117342 66925076182802586 48912816347880082) (.w4 408643373095790862 132652571278777142 257346376825768034 428171370583498058))) (.seq (.seq (.w4 429080914888306562 149111444113523749 160511421292162750 351216945606499142) (.w4 427952403389160618 10907161791243833 355021011039355446 23997191658340866)) (.seq (.w4 3737397029572194 1453394386682866 57501647130658366 245242553175835146) (.w4 122233864478629342 428346741717928630 153336008665272650 427925396626286442)))) (.seq (.seq (.seq (.w4 3730628320235974 214417697562756462 247353688628078334 75513026613025606) (.w4 204849283614449118 417686439658335846 399629168481211921 10349898450020610)) (.seq (.w4 207523708002697322 92539967816178834 198802678489622974 208234284600078054) (.w4 97191362951055978 72834981079223482 60027500239588026 60448578814281402))) (.seq (.seq (.w4 381899148262441970 48913580994799306 382460406128520994 243840444068991354) (.w4 269022013364706106 204849283613662378 417686439658335846 117870951872798165)) (.seq (.w4 60026405048487214 102248897089439418 210901558369790450 246087003899365002) (.seq (.w4 83248245500349614 114775822223607586 60876267367894122 381761722235951050) (.w4 75509710889888750 263820275510222302 263538950862216474 36803186083409247)))))) (.seq (.seq (.seq (.seq (.w4 1478875370956346 131661069295353866 383021827027052290 129549590367240706) (.w4 3731036171339874 214413638706856946 351391153982351102 29625295033402217)) (.seq (.w4 33425713985562054 245664774428102986 96479278549078347 155739102970325398) (.w4 149122091441129766 160090686302531462 158259419505307554 154188636783841034))) (.seq (.seq (.w4 75518133170543482 208057663913008606 431155628560690178 109145467821820618) (.w4 61293025218071238 381899148315264678 424541937415169242 157426552490758114)) (.seq (.w4 75509710898277726 204849283613662686 417686439658335846 424964545190506437) (.seq (.w4 95890383898221438 61161070972045762 72974619034453698 32166962327524754) (.w4 55663817807168390 420744215507571314 101544402326723378 64248581365765918))))) (.seq (.seq (.seq (.w4 276803012457469706 339673241809656781 60872079814240226 248051856955606706) (.w4 283946328983774647 101552463811784494 257346054599282658 60138539150280802)) (.seq (.w4 431721683963938482 75509706586786930 60142297217702782 108586945974439314) (.w4 82404971364557778 399916991505960298 339678138021125818 247632414815357766))) (.seq (.seq (.w4 276799503299845266 98730777975008073 196516592724548478 17675755564376014) (.w4 643950970085978 58337546553591474 102389651757276558 359241941695801218)) (.seq (.w4 425668631814147026 306040001528146738 245518466198613806 248198130822880054) (.seq (.w4 339678138153502062 247632414815357766 132647387203968146 17952285936421794) (.w4 387667478347187074 419610653457583498 419651490112283258 0))))))))
def a3 : List (Nat × Nat) := [(73,2676277280960398653535592505738955247610740747),(245,343042014876607538443002681221274170400773),(2210,63309635625545855066745688445092749357),(1455,42706601653765033719650369728611352606),(2997,1272679131897800908855268982814),(3059,940910599784159812911146696782),(1366,23386858698223021845069916666251555508944336306192),(2989,42207856961426388597778016185048473629),(2522,2676367117166861618289982226352428054997082123),(2967,42207552918424858413114889849964855326),(3019,181107915249374753472735063414940179077032887569334288),(2413,66632746184808431723178095893520990304),(2841,299338922050284450707439162945082751856323213699137552),(1966,105325048284207381433786300992301074000955551607054386468919427088),(2764,23386847570994442630988182273347347128046729650272),(1298,12857061558879072704742414114712935183987122836579755627888656),(2981,1174412971784912318661030314384425377245707018804472333403352136785847442398699952651997663556484886386024477)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 248053871461478037 104783129792680314 60309739757547159 363462893868223102) (.w4 133361575760825670 322648678789876642 322501885308771246 157425246974844162)) (.seq (.w4 247630709703641186 363456412762678227 272686591106419770 263117399750550482) (.w4 371341440283909386 191052633174646458 143062756048444894 192325631415882106))) (.seq (.seq (.w4 75511914216500842 276808282266218086 425662374019278817 208083574498861658) (.w4 207519219783636766 245518466198613806 157422450675617466 208123118033636166)) (.seq (.w4 110138176447515677 322649013788937170 261568651814180022 58764256138304770) (.w4 276766621332346634 143061149508904374 247635185113960826 204849283613666910)))) (.seq (.seq (.seq (.w4 420316557369220574 214243894436759650 145034382184618642 377811958664595234) (.w4 60308975235303510 108449884978089006 132653121051635474 93664627563366498)) (.seq (.w4 209072816966250259 431860286809610039 157426552490758114 132658021558590610) (.w4 424009726442801250 206535363267209181 159005734612439066 412303367842498609))) (.seq (.seq (.w4 245529298442061602 93664627563366498 249184052537564030 432986865365623758) (.w4 143062756048449122 247632462166430074 106893951456456466 132657841045575358)) (.seq (.w4 170052323093196458 133635612106228006 65099234116448170 60448600294231070) (.seq (.w4 384015343313556346 173888470654461642 247635649036885314 258190775896579402) (.w4 137153284622452846 132657836871062262 420360451937082130 417959487739858885)))))) (.seq (.seq (.seq (.seq (.w4 193443684238961041 366554746579525790 70161621793054622 262555970435483378) (.w4 64540652095872302 239189539936343326 201332280883752346 422742453536888438)) (.seq (.w4 55380908207841385 44545122618900494 397523685458247686 332360987046380194) (.w4 106752475190865646 410748164473423966 202459288933440654 41591971743470538))) (.seq (.seq (.w4 319697958992419914 262553088318315698 202316283684138374 82685290215873814) (.w4 109014084838164214 61715422380231542 286899539789022906 262558078988394030)) (.seq (.w4 101273136556612906 417921940983843802 133643072502570262 60307923201863407) (.w4 130394273020580438 55945318483822642 410601628840695282 242291717663826282)))) (.seq (.seq (.seq (.w4 130969214783783594 239051035725077798 239188801258854346 47223232180061534) (.w4 242322765845829222 109706888750499701 306326853921607270 261990847069753002)) (.seq (.w4 64530438460220286 197668596346300207 252842622559003918 353746995200732310) (.w4 126877983616606722 81706803144499082 100419524500327970 60307862801155942))) (.seq (.seq (.w4 62709320945967066 48344768437228694 262835272158746214 101273136556612906) (.w4 417921940983843802 178249833774788202 256928820077467258 202316283684394954)) (.seq (.w4 303337373177290006 165161101243515802 115054913275889398 133069127161941526) (.seq (.w4 357131407645935682 132930541365176702 52003826998380126 197667522570290806) (.w4 404551394189049866 396669837179948714 131381462660487890 202318551597915058))))))) (.seq (.seq (.seq (.seq (.seq (.w4 101273136556609162 417921940983843802 178249833774788202 256923584512202362) (.w4 214280718264114318 420320504242313874 271842153474993903 74522770030528170)) (.seq (.w4 319693221599583526 130534753021757031 245799936889263254 66931200699736570) (.w4 109282674796987810 306322589019079922 262549781228752554 106752475528373118))) (.seq (.seq (.w4 178256782967507038 239330638276795022 301003778785220186 353751208435458541) (.w4 114499380982259594 60309078315568154 262547543596277294 101273136556612906)) (.seq (.w4 417921940983843802 201753368044973674 57324528385465622 306044567029751974) (.w4 58205476292727858 62699261926769886 40186211545448462 241588004457743482)))) (.seq (.seq (.seq (.w4 300974731799758822 125895853242254686 258477297397206514 410048428463429578) (.w4 64530438465325886 190210793973034598 201332272317142650 305589172990975254)) (.seq (.w4 115063692364684278 101268618286139222 60307983072955354 60590557553297070) (.w4 125651413823981238 18226056952487313 72269424093897030 302665376897897522))) (.seq (.seq (.w4 70449573624229514 47649151133092754 106752475268451938 239329538584414302) (.w4 72833688373369486 109151356211234890 289571391699355322 262547637861944158)) (.seq (.w4 61011567468027178 59885633381538814 319697958949297410 342805239483280774) (.seq (.w4 274369509825522521 27796506501513230 181904077739590410 195838283121238586) (.w4 302659952409642890 262835271887030322 64530438465325886 27979571080795082)))))) (.seq (.seq (.seq (.seq (.w4 407790787693183293 251433555537888138 55944004291856362 342343946872750414) (.w4 288024310186575018 342771811585830062 126318065636412978 64530438465325886)) (.seq (.w4 239330277424697046 66786082398083722 103092488808630294 309131729327163282) (.w4 131380290124581918 60730083894042662 61153804041919782 60033805410305734))) (.seq (.seq (.w4 417927992765908646 261989008970818430 353751341451480563 125612080534719342) (.w4 64530438465325886 127441126630035158 60448600338795306 60730083894042662)) (.seq (.w4 61153804041919782 60033805410305734 262840159681185446 410048428730822246) (.seq (.w4 311631818314292502 305622642291313202 353751358764689458 125899826289516426) (.w4 289571215673592762 110270947003014142 74664735919382966 60872698289392426))))) (.seq (.seq (.seq (.w4 60589320597472946 59885663219549886 202463777176749750 262694543111165214) (.w4 106752475528373118 261995588538927198 197784256910798442 125647376342526334)) (.seq (.w4 202874710931609233 43421348699768414 40180567998662262 131387647604229478) (.w4 102388062759100454 213384995474494 60589320597472962 59885663220081102))) (.seq (.seq (.w4 178390975042881206 255938400636050690 262549781118398190 410048428586114350) (.w4 417921940983843802 422753057956502806 129414152882561389 290138808744879374)) (.seq (.w4 185424967418326050 132371684540352186 271843214169934126 262558079244905834) (.seq (.w4 101273136556612906 190208684824923098 239330638258705354 302628862339782234) (.w4 190384735775033290 0 0 0))))))))
def a4 : List (Nat × Nat) := [(1485,927853686847070286),(2986,68009678195596661459779614),(2969,7527172407561751625744),(1721,470636048761073863196059253153620206611760059062483432549388651462457667537444894),(2507,792041003927433847297241612654171817754196606538984185253346999926791),(409,8417757124427216686929014762389649),(3003,2865991522284652215597691789023000771284172830),(1880,862821972239563264368177263187458511547658686431468084500231061307456),(1352,170322377803467433647682580513611881532008713354073241666058264606)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 377114954300460041 61715422412349342 62709320945960626 48345120624546966) (.w4 262551958788839014 101270379134524718 422707015587924954 239189539936343326)) (.seq (.w4 201332280883752346 410051430912820838 378627106199117078 19351991228898038) (.w4 775239467598258 44826086494507606 277745439834180522 348967456847375370))) (.seq (.seq (.w4 181908862420200482 83108010290382514 401747644085898854 262549781117349050) (.w4 101273136556612906 417921940983843802 410749659284575178 239330638276664462)) (.seq (.w4 121785407461070426 353747403101117482 250867899538933426 306327266006473686) (.w4 262553479052992950 106752475444223254 253296364209113182 302664659638486873)))) (.seq (.seq (.seq (.w4 114360004918844242 100419524500327434 271836299209279334 402867217297775646) (.w4 262835271818747234 101273136556612906 417921940983843802 202456682041126506)) (.seq (.w4 264704566477790486 129692119182939285 65946154139036859 302658019656796042) (.w4 74382724032432178 60028101567252366 132516639941397706 101273136503659814))) (.seq (.seq (.w4 417921940983843802 249464501901270154 201328986813695974 78613617939291414) (.w4 57352440096820862 425380851875523818 178248025657517818 258612984144927374)) (.seq (.w4 202462982409752234 40180568012035358 258471692488874706 261988991631955914) (.seq (.w4 60872466524057403 425389656487569178 252836235753097102 40188852950211598) (.w4 131390550970011306 214280713974913970 410048428586110602 64530438465325886)))))) (.seq (.seq (.seq (.seq (.w4 190219615835860582 201332272317142650 66189882050288918 303924674420352694) (.w4 284082530876198582 251153721258615194 306186090610363282 74664736106153874)) (.seq (.w4 250725873568647978 287598906493437618 261280991875892910 262694543110642982) (.w4 75368182841287550 255939198511187754 417932485452048054 422752989239123222))) (.seq (.seq (.w4 73794155708362129 246086999879126438 286330426517399223 367399197116145822) (.w4 327683270515165234 197669841933247350 246644615483164914 83531653198453606)) (.seq (.w4 306042359415772210 253117642294626134 309139241406110738 83952976364636434) (.w4 60307862801155942 262547543569145818 410048428586114350 64530438465325886)))) (.seq (.seq (.seq (.w4 190210536010100326 239046435943289802 202322717366491790 258613022942891478) (.w4 261988978747054026 122937256572004023 306035698133305002 634871633482802)) (.seq (.w4 48208248418666230 71154906059446994 348684740352215802 319691744127561106) (.w4 75368182841290118 133643003782956842 239327910920000798 202322717366491786))) (.seq (.seq (.w4 261988978917838294 251859061243489962 376687639566425058 101268618286139226) (.w4 60307983072955354 100560266239215278 261280991876548682 129692143697108270)) (.seq (.w4 68893013093328150 353751341451511714 67907906272698142 262554033080307258) (.seq (.w4 75368182841285934 376659345182754602 353753819897597350 70446798999986842) (.w4 253125209890563766 102395956923145214 303644496305260434 84093030947687506))))))) (.seq (.seq (.seq (.seq (.seq (.w4 66783269065394250 60026405003003586 61011537357113018 262553758189946534) (.w4 319693221600369942 64530438465325886 412123388361772518 417932485328051306)) (.seq (.w4 422717804867034390 106752862074478631 334044386501504363 68899554038720990) (.w4 73818885027202978 64536159506865666 18508635702724491 132376138398500138))) (.seq (.seq (.w4 353752368238106098 67913369585518562 288167719257054282 100419524763651082) (.w4 68189651790661970 271836299209279334 262694543111161446 410473419935261566)) (.seq (.w4 190209805840615210 258472242345089674 201753333730973642 75377825218243946) (.w4 255943636350742118 384391605145378070 293086500373859934 23299903614820854)))) (.seq (.seq (.seq (.w4 21851882032791570 60309997603196510 129691612068652966 62698570411346094) (.w4 241577369960907898 98870257045022566 201749528399384214 256924134286110058)) (.seq (.w4 239331394172950474 127727081257637466 101273136556612910 417921940983843802) (.w4 422717873584413974 128149730629885990 252701885074835338 77055856071347210))) (.seq (.seq (.w4 74663803888148918 60313665306692638 287598906493437642 59885663219559870) (.w4 289569721144116918 106751684932611822 101273136556612910 420325267417542246)) (.seq (.w4 172058857496817391 422753057811148526 385276521795488785 211632632827758) (.seq (.w4 94929504195776426 74102602035300958 74523826890672178 106757406013458322) (.w4 64678211239479394 214280671001513866 126597745332656786 261990645089505246)))))) (.seq (.seq (.seq (.seq (.w4 379087624139086803 73818532908436098 44545684955146814 132091356658992810) (.w4 102113343764372478 262553431772301330 75508920533065002 142639418270489414)) (.seq (.w4 142920394863611886 261990645101825554 293509799396154323 136167834631472054) (.w4 305900741403674594 48350631041505934 381472993390660627 93383629276513890))) (.seq (.seq (.w4 380486052610641534 258613022799895686 239330638258577050 108721185298522614) (.w4 172235311903215602 140669445417666933 51302793922154362 55804104523722546)) (.seq (.w4 41587942893880738 250877524836680946 271842101775637470 74522340557654870) (.seq (.w4 262553431838233374 75508920533065002 143345210021583686 239051035708952078) (.w4 239192696794191818 126738469904516446 139967815301009390 108762889446559702))))) (.seq (.seq (.seq (.w4 344889556879740781 223452163018674 354880024518922106 48346645234658314) (.w4 143486243935559322 133634095749467666 305900427876049790 239190656595595146)) (.seq (.w4 214280713967967366 261990645104319122 380496128603884563 138982523985407010) (.w4 129692127479531186 130968643596787246 106759141180382502 64678211239479394))) (.seq (.seq (.w4 255935475746412490 379080579568868630 139412295882837998 380488114445681322) (.w4 495542641690710 250732629492042798 252135241500667678 75508920533064998)) (.seq (.w4 239185335282244422 48347680422303690 250626277708730250 305893663602453909) (.seq (.w4 48350631041505934 138990027582771999 172205199877931698 109012796443660210) (.w4 250591393802160198 404452369799253982 0 0))))))))
def a5 : List (Nat × Nat) := [(1799,2854839790217880209988748832975023353608888416),(2862,22016098748182848173738215816190632588076397363247),(2916,347127064895825283707257693972513344807008),(2906,2854842513473736547099554336484669638220800096),(555,139467660708275264301356613062332258867728378888448393165425328135),(3003,4564047298392513818625959931674654),(772,1575595501929740535451440065874618784629372124953531629584),(1223,3529483456753913128845618805334061),(2873,78813107004804822879867905597991160670603633732239344686168686337589474129003524217484511749130364406948654001225735)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 319693221600373989 305900427876043738 214277097426202010 261990645104319122) (.w4 130534585258126567 139975211185934258 397517289184402710 101130075545341542)) (.seq (.w4 261990645104316086 58759427534458078 406813905784344166 255935484342241378) (.w4 18507646592458006 139403104425149366 353754506784476814 114783183628210142))) (.seq (.seq (.w4 60026396446624558 50884249298995278 641030546850454 132083616770235954) (.w4 98870257045019346 108732051575344790 214280666723327154 139967815406393994)) (.seq (.w4 418068519617761238 106759141180382486 108767794131185322 140669445417666933) (.w4 51302793922154362 55804104476536626 44543430149342626 275644436426982558)))) (.seq (.seq (.seq (.w4 239190656590224566 142920394879731006 425097663387577575 129701614145078590) (.w4 379507616255512430 319696919449239622 47221539902785634 212645180837846)) (.seq (.w4 53422811427056166 139409533991191478 264387713789402066 302235837250080398) (.w4 72833834284288390 60026379233725114 132089793129285306 59885637450275838))) (.seq (.seq (.w4 306175846923568822 239331398488501450 143626985719271390 142641651498946294) (.w4 261990846956908138 420315767003618606 126175236483254370 404457257213431310)) (.seq (.w4 29908290410323921 18366527899239242 129701975894459318 270990826278293166) (.seq (.w4 81700334695425638 139543068734717970 132082139619205202 48352606926997174) (.w4 261291458940576206 144471428022740682 134901093938696198 257768610756497294)))))) (.seq (.seq (.seq (.seq (.w4 238627698158279834 418073050970528378 108729466164157742 126737971704565462) (.w4 82132064051375854 63968137028636538 61574495900338394 61011567437088938)) (.seq (.w4 59885633189256466 249465219194232066 294610489110630254 425811933499425282) (.w4 384709878267183786 342343946913784930 142926223060698462 139967815317131242))) (.seq (.seq (.w4 131382441979613006 97187226618764286 250168859214153386 240633916029476142) (.w4 144612178352214013 131385787848396626 126175021751676134 422717873584410326)) (.seq (.w4 60590818787036178 261288490889322494 238483789804969262 327860744965951222) (.seq (.w4 141090962033017274 138982253420023730 132375292390353626 368947283613126522) (.w4 403717973308811514 106759141029915854 116182127506819170 110269666871281738))))) (.seq (.seq (.seq (.w4 60872088359208650 97187226730825406 134904856251139754 239046895548833070) (.w4 20585944923705302 58758509445056110 104079528153252762 47503109362748306)) (.seq (.w4 58770895114178426 58901776483790663 130400973379283486 425805650075782534) (.w4 264387150954955702 403715834341166734 47509564578660866 130960487410238122))) (.seq (.seq (.w4 131382562176175066 60589767318769046 252983351462266550 60027504702328482) (.w4 239328306101028518 261987196157759446 95916509278678227 102817585110386742)) (.seq (.w4 58760381956040782 251436763702568190 108441415435094926 96618779228971062) (.seq (.w4 79730065735091994 252842592320554682 60027504702331930 129553219802695334) (.w4 139967815277685970 319688462602145798 262835254710836482 420325409284099090))))))) (.seq (.seq (.seq (.seq (.seq (.w4 402591337620418154 48344768266307054 240633224632796086 240595115148650557) (.w4 264387150954966750 129560598346795270 143625692933729490 130960585992376202)) (.seq (.w4 60448600301571734 261849817524280318 261280974696155850 134901287309876526) (.w4 75508980741516906 261992590691086062 93391432204529322 418346593279618162))) (.seq (.seq (.w4 139545177593948802 403576024639285494 109144226767252786 60448600301571302) (.w4 102388384703777854 261849791575557826 261280974696155850 261990447647756026)) (.seq (.w4 238909753041158674 140108381153985894 40321309762853498 362446641276067494) (.w4 341081561623759426 50889025367516646 144609000074051602 238488098726940498)))) (.seq (.seq (.seq (.w4 261849813229439802 249461207517694666 404417146530236070 106759141180509202) (.w4 261986951693273186 275321030920449706 294915503485551178 130960487102088518)) (.seq (.w4 14402751069363478 313922297407414118 14849069930192470 44545053594943830) (.w4 258473732871236618 31878323383113674 120549722692296727 109004975152635958))) (.seq (.seq (.w4 271843214105315002 333767773473015282 262694534398676686 120580917024334718) (.w4 252143023929631233 311813252734362494 60590815265237406 387106757717853874)) (.seq (.w4 129552536804198978 245805550474439910 344466614320565826 262694534658729854) (.seq (.w4 125469775218156414 142920893247195750 142644748239580530 261986951685413994) (.w4 120299038583724899 95635364698984361 21888637274227626 120264498111513210)))))) (.seq (.seq (.seq (.seq (.w4 60025249684720306 74522769974953650 344456473905792122 71154906059446994) (.w4 257205647906508438 239331394149751942 64673237571407754 409338813932051562)) (.seq (.w4 418064825986919934 422707350916635926 293367309561531411 305905882783614194) (.w4 142641475651669975 186408433296278858 255937468581877262 214280713967967366))) (.seq (.seq (.w4 356986717895498386 23155356271717782 44546475229128518 99018089845163690) (.w4 106757380233957034 305900741432641322 214280675312999054 94929451641576082)) (.seq (.w4 353751208435451954 66642265302048650 262694534529877682 352868310261630762) (.seq (.w4 190917930004842230 132372943147965254 303642963023570758 64531396387609598) (.w4 214280125410118462 379082069775587986 62703557020816574 129690327872898802))))) (.seq (.seq (.seq (.w4 64530442904872866 494301582003006 305896962162361586 379219303483352995) (.w4 189926892303493682 356986486989591870 494301397850978 255944074417472754)) (.seq (.w4 132084437425791478 60027599277199026 101262592213590454 109284517343595262) (.w4 261990529292640850 380104268838804774 425245680492291061 245658018613232126))) (.seq (.seq (.w4 323943534161501290 186127843111667541 205693893179679734 66932274449684198) (.w4 109293455164903090 306316975496825634 138985964277014966 133634095749467666)) (.seq (.w4 319693200125267594 57643613163948862 64531396213939014 406663513449992047) (.seq (.w4 186383218686894974 21895311647508214 353744383863623346 100277318026991374) (.w4 386996243688654466 0 0 0))))))))
def a6 : List (Nat × Nat) := [(2738,222155972220219206367966866187612039785146430810805229149300842512),(1025,348489357438005352384814343118807018586208),(958,918844285012541456),(1709,57450192552865534888693384382901657844428329003593223048379338416487338852358),(2873,18910095493077217275353784342661399477468488925191),(2053,89688034020608265408383089316470752115456784219957410725531697168),(2750,191585055223520254045263516132780856103551266741960800),(854,1094416071829819797449527779467),(772,37388675423862004899905983420702392350),(1013,41873501439110190773923254447462907963),(1752,856081985522620095597078382896426022466467906309458429842831184601104),(2536,11043650236850173534608498878100325399484933909021691746761913240803205136),(2301,7012983172314203026707058741258637403018752389180372959837222954753957904),(987,12907278351809439282259955394501484458295221984889303837425680),(2700,2854823455002591006108544223713211477128257632),(2749,410079109524456701947721586050688304792719098321150793518948524919989368782609785183861378878763507058414836707411578288540967477968381946347534)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 207806428542741237 253266377057316638 262553479083789054 106759141180382510) (.w4 245660376213293154 214280675313000950 207945701422471826 246685443356824882)) (.seq (.w4 74110058040985433 250453156158446418 114498741033312138 60308047520795674) (.w4 106757401718496814 245660376213293154 199074970612965375 186981321948441335))) (.seq (.seq (.w4 66078159954186806 386970254920843946 239191171928237986 494301566539722) (.w4 305896962162361586 60027599277199026 106757380233961910 357018845189179178)) (.seq (.w4 379221141725980861 379077865901334674 356986486989591830 494799622178370) (.w4 109284019121227458 397244512726223898 132089861844836866 214280671047130110)))) (.seq (.seq (.seq (.w4 319693200125270674 380493135118404414 64531396213933670 246685129709660722) (.w4 66923190474704725 58767786312275114 253269233032563746 75515418642815998)) (.seq (.w4 206252264600307498 190636425196672726 353716222714780950 114499183368805222) (.w4 288161847920364326 246648502334987822 57643613055035954 319693221599583526))) (.seq (.seq (.w4 101262592184486874 114881217462344518 328694691388524234 380104788318825178) (.w4 207945465213430477 18513058530303082 294072452998169198 57324317780155526)) (.seq (.w4 191619886724621834 73820796583616678 256923709128514666 303051972449737870) (.seq (.w4 60872036869676938 43429113990678606 23293418015753846 40322516627554318) (.w4 214276857088514770 239331394172955658 64536155211370122 294108337488596630)))))) (.seq (.seq (.seq (.seq (.w4 422284850353473381 94655845959534326 380486052663724682 48347405381602954) (.w4 261988652298213094 284087868471745642 303644204282616830 74382045426812610)) (.seq (.w4 126743082790095490 261986831164968450 101262927221038378 71145817810476138) (.w4 97040548082323310 115195547735501130 75509706291883198 352452312479762218))) (.seq (.seq (.w4 347272572264320402 21885244587840650 245665281050748774 257205600801594474) (.w4 241577129270641302 239049927762975922 114780090399821462 130959568284747458)) (.seq (.w4 191448917993528618 130544777373615750 255939117724543694 634029754227846) (.seq (.w4 214280713953412218 71154399145433746 352206162511334138 101264632593059498) (.w4 303054764037179178 60872036869676938 342634390094284878 257065322740653074))))) (.seq (.seq (.seq (.w4 239336204513119914 319693221599579786 249460288409111514 94650202291244694) (.w4 418073536473009170 74383673232498855 252701876306650634 406663513329181970)) (.seq (.w4 319693221599579830 101262592184486874 62704230461578054 386115187132935986) (.w4 109143110014536590 39196930535008478 61997923881125562 304909600416137222))) (.seq (.seq (.w4 252135241498172690 101262592213585546 249466533340191558 48345498448105110) (.w4 97503705700177622 413981012110027329 31889631809308214 104222400261195246)) (.seq (.w4 308718278898814618 97472309573260806 190635222630602454 98870256763740326) (.seq (.w4 418064950672035478 106759141179723402 101262592507840610 305900741729782802) (.w4 284784406089207663 61715422412343130 344467687991745354 261990847216950830))))))) (.seq (.seq (.seq (.seq (.seq (.w4 75508920479980846 410749856724748074 22284226375388654 190951413622833670) (.w4 185000465798737929 78180355762749966 245665281278814054 256928390642867306)) (.seq (.w4 40321309762854030 241577124975543250 239049927762975922 59049513593704086) (.w4 244813327049623074 3167583496503854 191478367453516842 51445378160329682))) (.seq (.seq (.w4 211748351837762 40181770549264398 257205647901787258 239054729536412806) (.w4 131386256021723794 198373439462212563 205981845033782538 425250271867115466)) (.seq (.w4 130965537961476682 305896828851921790 261989111845686934 15974741281053802) (.w4 294915525236949626 198404796636791754 214276728381448093 410751695191343670)))) (.seq (.seq (.seq (.w4 186125884740142402 53556667316804714 338122444986589866 47364450742764038) (.w4 165865420179702682 82825062194157270 123508255085496614 347281162219887590)) (.seq (.w4 117871445706875462 96336689923427350 60026405025679878 74382049789150898) (.w4 344465033768536134 98870257008188978 410473402702827158 133501999734262374))) (.seq (.seq (.w4 127727081365376878 262549781383289670 319693221600369942 64541038415514586) (.w4 139026281144060734 261286695766919225 362304589461129282 34453495479995922)) (.seq (.w4 114780022690359109 60307871426087726 247214634692708430 64531396388264822) (.seq (.w4 284089887125113662 60590557560638650 114779395736274614 103092239890062634) (.w4 34418010438181458 364019345678606774 262830517306591018 155165861986733247)))))) (.seq (.seq (.seq (.seq (.w4 152781936032820630 151370721656514818 310260527550927122 129549590670683542) (.w4 153760325496019830 152773363600233771 250172153496409386 91130265316855450)) (.seq (.w4 273243084634820214 287041466935870966 218431337596122 31736911381209066) (.w4 282535316172902714 250168438481948298 261990112536497818 17492451537522274))) (.seq (.seq (.w4 15270655602917390 349807006738219574 151930033631602642 306044300739020718) (.w4 190632134448711514 47498981793671538 66511221568897706 253124093090662162)) (.seq (.w4 333625769076395730 157285411409170706 281837615955117010 74803832727997190) (.seq (.w4 74522340551756294 93663889016954702 303648825683283438 97182463478669906) (.w4 60027023511848974 262830517296375914 238484293478320226 422708364244364798))))) (.seq (.seq (.seq (.w4 369272812236115822 82413071925316529 35685935326006938 18226954315835238) (.w4 356560194146436087 349380894332486198 155164715176362998 247354758078073338)) (.seq (.w4 24000361224805242 152771100034532678 493115085527674 19914820625704294) (.w4 95923544159752486 151930033606698710 66226328002039338 105065064378597466))) (.seq (.seq (.w4 47510170183604994 157278835631129258 63685743242189434 131808382579050886) (.w4 247494413175161810 353747716481950986 60872036855258954 308713498588285006)) (.seq (.w4 309137527571156462 72553141020593174 60308442640091826 114784064252610630) (.seq (.w4 364019345717402622 422707350585282414 261986152680459226 130396209251593898) (.w4 66217428569751874 298859971387392246 138383486 0))))))))
def a7 : List (Nat × Nat) := [(2749,628949709663144271227357036602),(2700,1557195080217875428246079075866035326567386285392918691982),(2502,5363674987345421769239842032739448558890107019),(2914,23295381053671971861729064512947360699327344525328),(1356,3367739229284597655075978007927625557679063054),(987,37388675423862004899883465422565539870),(2586,10912486061109440765572160374751262),(244,1337048088658464687787108475025),(815,2832500928741530463983445824696777853329211422),(638,1094397332409677587876397949082),(1354,195837743067650991745065148988321303913709235846859332975923961920),(253,38882393612964919956464517739624898567),(2623,37388675423862004899770865535001559070),(1055,2055198761470952848720475474814645364251219639143912416728243755046627483786605271148767089054921006730313739)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 133070501571404993 49892884933841302 50736317726786962 258891435367796378) (.w4 429145602211126470 45679706687082186 50455933616324618 243978772220019718)) (.seq (.w4 342205017560122610 258894519329817090 24004918184451222 153901067195060622) (.w4 190640195966410586 100706273919700658 60871392601770758 74812156568340146))) (.seq (.seq (.w4 125470329402492998 114775495916068686 309137587729138642 103093437989593526) (.w4 66500677362846410 364019345510435506 108721679091306350 261995592873216098)) (.seq (.w4 108767794452307246 136906568875446061 173327947384169969 62561848799990302) (.w4 116330883684306482 109287837347678062 113797003232095430 130960276744374590)))) (.seq (.seq (.seq (.w4 136869172467402862 306322447196822706 319693217430048406 14848172476013382) (.w4 424395255493100642 261990645132103338 329963951998345718 52145148614344922)) (.seq (.w4 14576129134233038 423551006816014878 130956965366924186 214280671001390490) (.w4 8092605310245522 47218902706225174 344882379990044282 494129703621422))) (.seq (.seq (.w4 170935015114212594 8135585272497586 81137195817699597 62700958462452218) (.w4 82829228142432982 55807578952500658 53270408826521126 126598660189127998)) (.seq (.w4 101262940130971138 56377469610297126 424395255493100962 261988106930687658) (.seq (.w4 8102963759389802 41600900809295410 396673900236441066 50737584727719942) (.w4 305905882455670798 172756716666291550 121632622583815446 8096475146947914)))))) (.seq (.seq (.seq (.seq (.w4 132087332039758606 52326971938116398 169661556974094165 60872689660134862) (.w4 397234887436863154 250731491612100866 132094238309163522 75937631230434302)) (.seq (.w4 64394897882296046 255936386445938482 352102838656764946 131390748560141465) (.w4 319693221725019214 258612434434726726 397198853856106442 264800910900797434))) (.seq (.seq (.w4 262554080630343346 401780101145238806 33709546972713729 23719431506431614) (.w4 257205600449145890 170364213788219338 62703727620365418 96899811925886414)) (.seq (.w4 636881394666182 241583614708231410 401742773462179378 262690389710801154) (.w4 101273522876654462 418064886075169606 239330638276663946 261986152674038566)))) (.seq (.seq (.seq (.w4 8059273456856746 170368001771504630 255939117817208474 305900234731756170) (.w4 284089414579362446 114915219505220346 60307879979458094 262547818256336738)) (.seq (.w4 66044574554070314 173143891779978998 171212319364032074 130535049415953062) (.w4 96476254793573918 50455748988698638 126173943992098350 397518273694597126))) (.seq (.seq (.w4 172203147037442278 114913754980483754 352056878128629086 262694534398677826) (.w4 101273522876654462 136869172657986374 257205059424956010 255936386279479242)) (.seq (.w4 352102838656764946 411880562838019633 261990846941038910 410468381951466794) (.seq (.w4 101263876380100390 170928490752945595 16964092201339490 69177760525918158) (.w4 284784328626735978 255933439767290674 360324034073144730 275358133791033890))))))) (.seq (.seq (.seq (.seq (.seq (.w4 28785796481351770 108586688410488474 106057137491086346 66642145037847958) (.w4 20619882493970138 219402229055978 47509732354625174 262549781114585770)) (.seq (.w4 245667042187091246 214280675296485878 410464713912294034 101263876380100390) (.w4 261987011812725550 117450657885297770 130535027780685238 56367054176323214))) (.seq (.seq (.w4 633333779858070 46514970446992190 104079321982633306 241581136597031910) (.w4 108589737978571786 109290367149091226 109994642969136594 60307879980239118)) (.seq (.w4 52286010653476718 106050875135559414 106621174084866862 258475141349576174) (.w4 239049163298512014 64392664563653266 262694534505503850 101273522876654462)))) (.seq (.seq (.seq (.w4 418068704342380338 87337787703668394 33711866333170206 311676093788521398) (.w4 168397668420223658 60448600322020142 266313749811764482 239337029339644150)) (.seq (.w4 53270421612993162 90989451559479083 33426182288904962 353614631767678) (.w4 352771449165391918 369370518513725194 82833351402263254 173190401151537866))) (.seq (.seq (.w4 133634095749468990 250731491574753962 261846115273739210 109144888175953246) (.w4 81701060547512342 368241487321043758 239191335122962086 168396985561324170)) (.seq (.w4 262831256131277546 136870298048202862 420325267417533458 311983858373306134) (.seq (.w4 171772769649625773 343755298921190150 169810493760672462 174167952687563442) (.w4 126175021904243010 48352104138346198 250725611563983246 60589320702330266)))))) (.seq (.seq (.seq (.seq (.w4 368239645009313806 303501753051711142 168540587874656718 257625291910221998) (.w4 238486956357524630 262834954060505762 101273522876654462 418068704342380338)) (.seq (.w4 323459453809274538 374432184436334374 353745672303743702 131522363525239326) (.w4 82832174539678950 50456097146081994 342343946881139274 126598660189127998))) (.seq (.seq (.w4 101262940130971138 252701739034546866 81701352665455642 60589921929595934) (.w4 60027684919772854 61011567437088422 48351348241276162 19887733565231850)) (.seq (.w4 3167583726010882 239328052487989094 77903363772089662 129418649916089450) (.w4 95780027827685970 333198780496676674 171640604989262118 211735497353750)))) (.seq (.seq (.seq (.w4 353745470448799286 104083037159887678 48351889535208338 34412667662045998) (.w4 100559368635615402 61152932008888090 131381685988951722 61017413051292698)) (.seq (.w4 301401642892986022 150101825100782850 261988098214531762 75937631230565678) (.w4 92405221981129534 341364093186018818 48625371471752138 252977467403076562))) (.seq (.seq (.w4 301391158943882258 168541270774456702 257766029398577326 311953205179390586) (.w4 136880107657567534 418073536323324946 336860462552557334 169239967339708850)) (.seq (.w4 306044575559783162 123359138242038294 17393859646917210 774066934710698) (.seq (.w4 373314316107842126 354869673867682458 170366803551257258 131383709085012658) (.w4 251290799489094446 79730546731981802 173321397484850638 16223118))))))))
def a8 : List (Nat × Nat) := [(772,4564047292951904894991560734146590),(972,7527172388870053675024),(576,23386713755632553805691285628794095192138058645581),(2854,23386713755632554028807704160001534548359523745888),(816,4471645179404196843579319996198225070531920011),(371,8113478882854064978284284237406224),(2926,42374030983494260618108067970146197600),(2501,4564047292951904804919568186736670),(2616,224501450826246921254513162860373303044671878769950749),(2216,5152289174006839705735863506305054),(123,168704382378400490813295664525796866995684691651075465477171346466696837270046393462220640352669236966903237908348944)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 319689609304285165 60448600333683722 60033762460634606 262831840329533094) (.w4 101270142765967126 418064027149207662 17429091347803886 643435514766737)) (.seq (.w4 27515027255656458 323068069240439226 280283619381019338 94368542634611458) (.w4 123790065070443106 128008835290959282 106612721450294566 78042732053467882))) (.seq (.seq (.w4 61152790240757418 96627721266202310 125469788059928250 261985641493760294) (.w4 11752029491729147 329827063794565126 258475058608052882 14989777702951634)) (.seq (.w4 88456428799230298 102809403435585150 349386100038638734 45530267586070158) (.w4 774771340936778 65373128179122522 170936475359055538 289993496763639886)))) (.seq (.seq (.seq (.w4 82413235092787982 253117813784777430 108445929447037970 61581874749707070) (.w4 66783269065394394 104083037083994810 172759280700169190 287601066862511786)) (.seq (.w4 144328139052625342 239331394172951810 172478991194198186 101262940304252206) (.w4 418068704342380338 106621547480295190 418734477176808098 374723731241111090))) (.seq (.seq (.w4 163331170416527654 81701060559578598 104219286266380706 212955377766042) (.w4 412017774048256434 261283551904204470 170508052177034642 172481082908548254)) (.seq (.w4 352064347032718294 108723886680902462 261995593071537902 401431402560953646) (.seq (.w4 202454869545523762 401915160680537366 66781817557426077 109988196189013682) (.w4 103936806358944818 262835254849510410 106752462492736810 75366898934291270)))))) (.seq (.seq (.seq (.seq (.w4 219719089620730 351495796374832010 131525357037361818 331654430650074038) (.w4 309698875714511566 419477556934290350 99856316820563630 60589346372519658)) (.seq (.w4 130823516372929374 64672773681515314 202452794772228846 401465950000582358) (.w4 190219473900736450 420320504293175022 390195418929737363 103936806622538606))) (.seq (.seq (.w4 201748665269296078 248057835612220574 98447846870813490 141946008470754590) (.w4 202463635593172590 401918893160209686 212736202317653 271693843864948290)) (.seq (.w4 197670842661669794 308710229993652334 214284828596182770 393433549321996630) (.w4 201750309971887802 403853866080215546 202463141663548854 130823065550655114)))) (.seq (.seq (.seq (.w4 127726767647296306 75370729754265390 202032996382476026 420325409151458410) (.w4 103947250917420650 141946008774847970 255933096203327086 100846405877570374)) (.seq (.w4 401923909389987566 221046948037017 165159344959718274 132364340121240062) (.w4 202459074227672678 307446702051104242 365296806488254478 103796966699510270))) (.seq (.seq (.w4 60590527522343958 364019358443964074 131381441216195558 75366894500127094) (.w4 190212155233608190 130968991303143362 248198130839264534 106762284945706630)) (.seq (.w4 408039329987767978 142536240114503410 358671634531158601 434818239461531370) (.seq (.w4 357404872691881474 185993110215535730 82686785735698346 261986831340210490) (.w4 407231836127304586 92818991424014038 60309735450807154 60448600325686958))))))) (.seq (.seq (.seq (.seq (.seq (.w4 254672244272471298 238909752985719770 364019345496549506 142499007289034538) (.w4 420320529924042346 284609219824916078 102951570941616978 309700426122208630)) (.seq (.w4 279162190841710426 130960311072530314 83812251904318742 71568893445213206) (.w4 60590987057367850 205414067521783478 248059167267425894 64539247399733090))) (.seq (.seq (.w4 418065057884089502 202041491698682842 68752282961293038 308716367510841262) (.w4 306180674719786250 66501540822981910 64539247399734294 422711211833493598)) (.seq (.w4 74663421662801514 262835233166657210 394247159208160938 360785935306785450) (.w4 303509591594046430 100563204167502730 248198534377703098 60027577852169862)))) (.seq (.seq (.seq (.w4 75377189353498730 418073609281933266 205454375791299546 129694253470517077) (.w4 156679890726889794 133632038629739426 44543430144101918 109994054591519510)) (.seq (.w4 74525273996461406 151227218260733246 247353680127531978 248198577515599566) (.w4 407231784716143410 364019345535993698 142499007289034538 106762143511549550))) (.seq (.seq (.w4 17774377874824494 15553053699670042 132369597368697646 306043050847704126) (.w4 249183306162972590 100846405610179494 100559119662128330 261280991876548682)) (.seq (.w4 66509598071397314 75366894595802794 318391203338324954 50600184388060058) (.seq (.w4 345582348032083718 204708133741994594 194008193262195879 284647559829193518) (.w4 68752369912848290 185996099303059526 204991971087033718 124626858014742218)))))) (.seq (.seq (.seq (.seq (.w4 248057840026717910 259035248150256258 83811388750503110 74663421664758642) (.w4 61011567446263950 178814750935686082 129696886466486318 364019345496549506)) (.seq (.w4 124352654315685982 60590557877313910 205414385349363382 142498676296190938) (.w4 422712620839409262 66192888527400094 249179633763944354 333627637422164594))) (.seq (.seq (.w4 250031231524347622 124343652259799414 60308197844781130 261280991876155066) (.w4 66501540823112998 64539247399734294 202033013258661022 262830517625630446)) (.seq (.w4 401917350999830186 60314249462490889 247214003332521798 64534407289969526) (.w4 418066874717767774 100845984825413258 202076675925421806 324477501390925025)))) (.seq (.seq (.seq (.w4 48355145245207270 353463389857688319 39619155884055230 635082062767878) (.w4 57809630644076550 140671077509171445 131520156034083582 271705667848310338)) (.seq (.w4 81700012606302074 102248909935281858 137856362260926090 64672773715201782) (.w4 143342152067648238 63125146675119598 261987088843475138 103936806620661507))) (.seq (.seq (.w4 139402245358820302 126597749796439534 262549781118389762 137855447309949834) (.w4 380769305705252190 143204507211729646 139967815214630702 57923377490402582)) (.seq (.w4 55528324685700950 31880960323953738 143483757071107566 131522380703276082) (.seq (.w4 278739450049138462 60589389361646378 63133388816976730 132094053634868150) (.w4 127721244311628358 130823065550655114 64706364620737330 0))))))))
def a9 : List (Nat × Nat) := [(464,36641758378685551275584742259021316329274700748783971571511511493940990836748),(86,1786163117668947987300367777029148019418347582049929231287670540435460),(3003,557134679315418053261679656990),(2852,2698708710706379746370721920238357526993944592),(1012,4198966401406419518832895341363216),(903,2452268254679728885825624171511541528513598818472824406032),(1435,4564017582390962045864963155165214),(2751,2119552259505696594076689339503122246092467174846902905695856961979729436979095929851071319744538),(410,10519117496388719147429273543929163614817045742119416783827613417310797840),(459,258733660693203596312479283782030311274773687720091690617169389948007719352021999674305265680)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 142920394874488621 413842967656344878 64712055483338486 139401455404519197) (.w4 33426783821573410 72834818102464434 60451130101270202 103938713339366926)) (.seq (.w4 395409947263437542 142920893247463798 134768774830559218 130960603172245386) (.w4 248198130839264534 75508920329244294 17956144084455399 198656653667795894))) (.seq (.seq (.w4 305900926143895318 396989301223132886 185004460362504137 132091468176894806) (.w4 186689251474058071 33435038401368630 305896923356408662 132086000557428438)) (.seq (.w4 331651888062729906 100568104799375002 73820731891714838 396952364485773962) (.w4 100847750163271270 66791403699898106 390619203275392698 27631550899367058)))) (.seq (.seq (.seq (.w4 15552327850460782 33426727856702246 384149333335283094 128145398370866714) (.w4 94929684374817154 348404386500511578 261990855520224962 61153026507606090)) (.seq (.w4 95352266231974754 117174900556113834 126175021728597674 306045146849553426) (.w4 375700694465579826 75508782852802410 387278754084891486 28641644711576981))) (.seq (.seq (.w4 196686577812964610 208649689654957138 126738186705119998 307445082849742398) (.w4 85641766115805994 66219885295241114 60879596171763482 74669232898902878)) (.seq (.w4 102529126509120474 85782405071842142 306044571553434262 76352056733797170) (.seq (.w4 102247634335771062 117174900555321318 126175021728597674 33145441971514387) (.w4 189931032475403758 191623460045264190 131521272449412114 132373669019977774)))))) (.seq (.seq (.seq (.seq (.w4 94930345824692138 307452212708581318 375710203749664602 85783075037317482) (.w4 99856316811774074 60026396413855594 101967434997630650 262835254707161946)) (.seq (.w4 75508920329244294 62842293165164330 132085996262067926 95389203235941214) (.w4 207810830878059073 100846405681878542 98455208286292954 132086000557035222))) (.seq (.seq (.w4 57327272544374422 33426783465309394 44549116805840910 390206328201216682) (.w4 393159835490262198 106757380121101662 131387655937263002 391297401349672618)) (.seq (.w4 199219620653379530 75513657950410538 390620766665772758 131387655937262154) (.w4 326980369171287722 189936864894060014 393156021496910970 39197097792711526)))) (.seq (.seq (.seq (.w4 301823481639797722 250446369977075686 401457716724173462 248057818552405642) (.w4 143202363737968262 126175236473692662 191201892010199703 100846405606247062)) (.seq (.w4 95387837132770266 182608680371170145 207664226608157874 305900926143895318) (.w4 407792508750499498 53419761751889082 130823490562632534 371762106602294066))) (.seq (.seq (.w4 100566317909216286 98449869666846394 290247798659680042 403987434945981158) (.w4 25123439131952002 208367553249482134 390340498642774694 74665268684196826)) (.seq (.w4 102388380676329022 261984752346668334 100566317909216050 182608860475231882) (.seq (.w4 102247634375223622 15280966795497446 59040752928753074 186975339068200346) (.w4 182618803427153702 286193013663935898 262830384148981422 64531215998977786))))))) (.seq (.seq (.seq (.seq (.seq (.w4 102247634343104486 407757262001605594 189504821269038698 307024674328352022) (.w4 128426941876475206 280147207285581778 69176489296865230 286193687691593642)) (.seq (.w4 308717063396199274 84805682149795082 76352705324459694 61153769531181130) (.w4 129691444558759618 102248897089309538 375710203749664602 339677571162909534))) (.seq (.seq (.w4 262549781372939410 130823065550920982 98455208276069170 95362273550468858) (.w4 66466189889308770 380495149288984006 191201891832245070 261985838961592982)) (.seq (.w4 64530442760293170 31748708652257254 186413145039242734 179235537419709118) (.w4 60448600301575446 60872088546909134 248057844321027774 195555769111450599)))) (.seq (.seq (.seq (.w4 261986831206126730 164030515866801087 261986831437599930 262553427543527046) (.w4 261281000466746206 53410897116601646 324472047178257595 53415574324974490)) (.seq (.w4 261986831206122422 262553427543527046 261281000466746206 325707160422260014) (.w4 314337186697773466 33425885793026946 179375003598132414 261986831429866430))) (.seq (.seq (.w4 262553427543527046 261281000466746206 301393362370764078 291408760564325262) (.w4 33002947483082530 196681372285218614 208649689666360514 418066178965967854)) (.seq (.w4 132086125237571210 179268290886443382 31737933595094305 184442317674583314) (.seq (.w4 179234596815312194 431997760206868018 133634108830719942 103946178157291682) (.w4 301401398391540454 262549781372935118 130823069832125718 103093248977210162)))))) (.seq (.seq (.seq (.seq (.w4 60589767310772210 60730083894036150 371760105212550402 95360757349551126) (.w4 262830517306591018 422717873584410598 279162761068123758 262690389721948042)) (.seq (.w4 66191758794623794 308715285279868834 275924532795745546 388514227008769606) (.w4 432001350694151278 71567291415603638 60589518210402826 261290256120874666))) (.seq (.seq (.w4 100846431502011030 143202363714374618 420325267567220334 17952939977116311) (.w4 388225059591489006 425246071570366470 252554155200291362 100702335251982090)) (.seq (.w4 375710070423095814 108862287693022558 74522783005738850 364026750337746602) (.seq (.w4 250168524294132098 95357145456515954 262835254829715082 100842402809847082) (.w4 143202363714374618 420325267567220334 281693665959250583 247353680157154894))))) (.seq (.seq (.seq (.w4 95353477411319282 130968991248353066 422708123850448150 202030969175477210) (.w4 58196276485722087 493601313719518 365288383753948998 133634095676595878)) (.seq (.w4 137434166822374282 301401398152859486 130968686454451502 106756959323364646) (.w4 60590656515147874 255939143668926134 24278765397249899 408210444461473806))) (.seq (.seq (.w4 382184686406015766 136453415282871902 93106865896360474 60590248491814846) (.w4 59885633178633910 257486517390090690 257769757671493510 291115514042980998)) (.seq (.w4 258893896372520286 146582322758753434 51581073580658551 9360797497361234) (.seq (.w4 139263719750959626 634111147705978 304074057432637522 126738581608665142) (.w4 128945678 0 0 0))))))))
def a10 : List (Nat × Nat) := [(1017,4563973012922659430194856558329886),(986,12756554350373192576571309472095901446229052731046564789993488),(989,19435451910114175474848026542082800974216837014256160208273424),(983,3229273442665372861736239375005217917692889717544974370288742746527248444143845314019524117397515)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 238624489695416157 258894472007064194 296467807874391238 138454981895462046) (.w4 340804458789405005 95916865485602882 320533235431182106 265090211307654354)) (.seq (.w4 259171162395053622 60448600340236986 138557884850310446 132511636233593066) (.w4 238770922524944531 14425937335393434 211464876007270 115791839441521882))) (.seq (.seq (.w4 115760851299150941 128434110293151410 130960560180895950 100559884163292462) (.w4 257769757402271586 278734759759518342 248479635758451674 109150776392224838)) (.seq (.w4 100840714712843962 110561741907077267 91980828537196454 378093781540208646) (.w4 289993862072049734 33425714007310578 255942274578066546 76352520639940882)))) (.seq (.seq (.seq (.w4 140534085202413226 136452285907542250 249179736879472370 104783533615946662) (.w4 60448600333688886 420315586505410658 257627254773853934 143208252433567586)) (.seq (.w4 290835048462461075 275918773061355962 399626875017563750 96620613065181782) (.w4 252414530110163466 296465312769445766 140530855553735838 18375911405752162))) (.seq (.seq (.w4 634257278174134 48345120670032322 146588808258326582 278739449889885090) (.w4 140535429608050526 100851168736251746 202030968883457774 257486521580329606)) (.seq (.w4 259175985638743194 261280991876549662 143208205191028014 223568310130216811) (.seq (.w4 255515672743712930 224834883102775442 225820024047212670 226664431798392942) (.w4 227790314526414938 228916197254305870 229760600710518846 230605017051371566)))))) (.seq (.seq (.seq (.seq (.w4 231449433392486438 218079762841671710 43424612793260294 233138266116653466) (.w4 216525744687482078 499318069467626 232716568990122002 40322516887871262)) (.seq (.w4 267337557350488058 215688625602371526 378235863352023558 238205464100932326) (.w4 395128631300135486 408077592782384102 261986831429868042 202030968883449478))) (.seq (.seq (.w4 248057105555594438 228494886742071734 257627057227504790 100846311210294570) (.w4 214842341032537838 238909671311350942 74663421665024022 103092054965160154)) (.seq (.w4 84796164298574930 102388384703776910 262835233166919362 214875330714087082) (.w4 337421025351370797 284784328700529678 83254894013653538 375705281667213442)))) (.seq (.seq (.seq (.w4 114632563442911018 66783269065394250 60448578813626026 261986831429868802) (.w4 422708123863948590 202030969175477210 138877087005351018 289299138074970181)) (.seq (.w4 247212946787871310 286589942617152378 29908470793569722 33425713986339658) (.w4 30752921873354478 429601202656838370 351071140294762946 126738250886221574))) (.seq (.seq (.w4 75509740691590670 257627830299466366 238908430107221182 135639849780321438) (.w4 91277463557050129 90290806490730154 289288181555727414 247354152466188886)) (.seq (.w4 238908430098963314 243946483536960670 1760582569624582 29915140882497554) (.seq (.w4 31604428808724786 14720298301195190 2332568821367118 407377096246890038) (.w4 75508920466480430 257486521580330090 304633837885529242 250309635532463046))))))) (.seq (.seq (.seq (.seq (.seq (.w4 257768000829456898 299033771931906083 252564725164745421 109988295010232074) (.w4 388649887762024114 135328219838090146 248198577395937314 75508920329244294)) (.seq (.w4 214421112144469098 250170182248372870 134095280874396554 44553085183787877) (.w4 243977298746085138 134478653803274618 399632926760439466 96900052199480330))) (.seq (.seq (.w4 60308975196900406 115478650504809706 82545983756246382 262831303594683710) (.w4 106752462492736810 257486521580324962 214421107849763994 250170182248372870)) (.seq (.w4 134060096502307722 74524230365654331 93109477440429066 247494417613266218) (.w4 122233834369948618 133782087579273234 634256333839222 58758874469565266)))) (.seq (.seq (.seq (.w4 257628835340819646 82585579157527166 29625909191450193 493515386193526) (.w4 297593518715116270 127862858162445078 313501583735983786 75094559297969162)) (.seq (.w4 97040330126986002 109004532759594674 135744505227185166 18374748421032234) (.w4 381050853594439742 134064889567315294 418064856075407118 130823069845757230))) (.seq (.seq (.w4 202030968883448626 257486521580330090 214421107849763994 250170182248372870) (.w4 262558684692156390 135921466597519018 152467111773155357 433405843621749042)) (.seq (.w4 155909819180718030 51585179324846345 57492048091620890 18366527873286994) (.seq (.w4 155870743376896062 238908430105647742 30619605807996062 44543430151045778) (.w4 243969799716668130 343231411886558890 343193259815801101 50739904093294094)))))) (.seq (.seq (.seq (.seq (.w4 132089578188767246 148101496713321090 300545690535264582 18366527873286994) (.w4 155870743376896062 238908430105647742 30619605807996062 44543430108054162)) (.seq (.w4 243969804011765946 6587339740614314 160656750012728713 358539697315451342) (.w4 129691706828587418 66226327797042026 131526787372886466 418071182747968070))) (.seq (.seq (.w4 258894523400789270 407512950462946502 117166576909485782 371760105212545542) (.w4 130965615393967126 60872037103641810 364019345527343182 202030969022383914)) (.seq (.w4 50746595772664794 243969795421569446 60309370512412330 247350282857285702) (.w4 304633867964586866 262558684692159430 238765386213174954 147960759118404762)))) (.seq (.seq (.seq (.w4 343193074928004770 44543430108053926 365997040662684882 371768806701600426) (.w4 108863803853580726 60307871395547918 364019787885905578 304630440396136858)) (.seq (.w4 247213032833619918 262558542856526710 248198130839133486 75518489521893102) (.w4 238768959615342190 138877087003909274 43852507552361985 492948442776730))) (.seq (.seq (.w4 135745411484550386 120121415834606358 132086146566000330 373174304564126242) (.w4 100701472144301066 60870829979405334 74951308982421162 304628567799564366)) (.seq (.w4 250168524350627870 93673440967072626 257764947032346094 255938409225985178) (.seq (.w4 202030968917400198 262549781383285722 248198130839133462 202076676219669298) (.w4 414585451790406425 18096559409670941 131387750685809206 160276990))))))))
def a11 : List (Nat × Nat) := [(822,6709036712194726599388037282258453717487453068861183604810563210245701643),(2124,2576175539132138640876229873647627),(586,16991372801451980370281144567778697775058612625434),(3079,1094411236716837149290594983994),(1435,557125611929035574974958010398),(2945,512569140796682077866612490270),(1222,523555797586681243002745445045398066173994172546645637227480471443769707047165713364403109902)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 130960139247358745 294885474169062058 391888701223151518 60589526756958714) (.w4 250444278304803674 248057835609727486 173040914633396914 132082865158429974)) (.seq (.w4 32449145079958250 50600107303567370 258333553583397586 386396623624670086) (.w4 278597832026031798 131381617494139354 132085133016378242 130823065550917258))) (.seq (.seq (.w4 136731050676652850 173319662327370550 261988106668148062 278039704277320814) (.w4 272401306516922754 262694534398681462 150101670381165454 45670425464345398)) (.seq (.w4 268459999955558111 278030939232996146 173182751538615102 168396985527112502) (.w4 173220233795018006 17945659977311237 22875126974841782 48344059938013190)))) (.seq (.seq (.seq (.w4 126597238555087662 130819492017802754 173463127029386034 112105115881413910) (.w4 66641041232178398 130823069845760330 62841253589878894 301815553494916831)) (.seq (.w4 130958026459512838 136728435041570438 132090128063989086 329679424138810035) (.w4 392027471521582490 75930952468599614 136731750858427118 323877285323804842))) (.seq (.seq (.w4 250417062142215814 109004296536132554 404130736557852330 173321414617408666) (.w4 130961372002853878 100842402809716006 172757184750752578 170368014979636958)) (.seq (.w4 136731750844270702 108549061284139178 272400649361368858 395403938740769582) (.seq (.w4 262694543111164730 173041322674162482 170405909235173486 60456039171820309) (.w4 283939847947756030 112672692483196774 130823065550916330 304381937893968690)))))) (.seq (.seq (.seq (.seq (.w4 64388996761849025 170367907520651638 173041322609417102 170405909235173486) (.w4 404130771202284553 109284500158090294 413278806489893914 395404977923884794)) (.seq (.w4 75933074142464982 261987415283405622 130823069845757230 136598184772602674) (.w4 394245080197566174 126739243054727850 408077545526993354 75935685596880174))) (.seq (.seq (.w4 429606540259331902 133634095749600138 90011155809538758 250027851247201206) (.w4 50142887645748290 175574051892036266 321799464841052166 31600937258256510)) (.seq (.w4 33437370789331186 163474957330878070 170222544469173126 257486521580330630) (.seq (.w4 90431745691688090 60589921902595478 252420496006645430 169105268693605434) (.w4 290834760725999539 129413341197053266 274095791607849146 255935136318820902))))) (.seq (.seq (.seq (.w4 254672252860177414 238628269476094306 635043244872578 257627259010359378) (.w4 48348487894375622 90990864411202430 372607732997526294 272821496277832402)) (.seq (.w4 259032593705278402 175713268994869358 291115514039701006 259175946966340490) (.w4 175571492202028222 163433026606009874 18376178932328550 30752758382134198))) (.seq (.seq (.w4 48352606798020626 255935200763646846 351078841141370046 257627830299464586) (.w4 169492005722987134 80440350217011890 90990735565720218 255936369034076346)) (.seq (.w4 168994492817546246 130253565544696105 58767180673258178 249044776186217822) (.seq (.w4 319969993495354990 265087144757108818 63410903968319310 169105268856654118) (.w4 71568558398444206 72834409854340126 60027032102045546 261280991875892922))))))) (.seq (.seq (.seq (.seq (.seq (.w4 255934200163015974 75935449373551186 414555030290763582 168299679014393454) (.w4 126738719189831865 238908430004981250 420035544943402142 12033508466304210)) (.seq (.w4 44546956265457330 112106611669672862 100842441324956834 149395161263970946) (.w4 83254090817279950 89300683076051871 79731483320330358 110131660982127114))) (.seq (.seq (.w4 133358560829844594 248061456383548714 247494421805734798 214418122850245574) (.w4 168256235266579078 422717697241197910 364481076283125418 33434016178832209)) (.seq (.w4 365710875494121718 30612622181609498 44546956265457330 113795461529937950) (.w4 257486521580326570 149400392524307610 257768000829456898 361321540188311222)))) (.seq (.seq (.seq (.w4 109145468053560678 433268065323255482 83257346320698274 381190564799123126) (.w4 137291737256631178 408354957235788746 420325409293537450 95466324556721770)) (.seq (.w4 15556055943154130 130536857595220130 97041455390469818 149967624415022498) (.w4 131661171380031686 31600078038182694 9372097556585050 122797433613393982))) (.seq (.seq (.w4 42725168631845058 23152865174029466 243969795421569894 100842402700660394) (.w4 257627830299466366 247353675727439982 48348487670111174 151084891374953958)) (.seq (.w4 257768000829464882 149400418295032402 418073536465408170 169144176721991278) (.seq (.w4 50596516485989653 46664873408267270 48353744850721870 149674871108604090) (.w4 258894471989632298 248198130949496006 168258210850610122 150104397786066262)))))) (.seq (.seq (.seq (.seq (.w4 420325409095626246 18375911614951018 149960404521125358 81560417879007950) (.w4 116038074237518694 301537514234643698 130819526344641698 149400706049182514)) (.seq (.w4 129556724486182862 169134723460304566 116180813371351617 252556783721973610) (.w4 126746557331870406 130823069845753526 82409438102096690 149792322146469642))) (.seq (.seq (.w4 130536857329010106 81418468901072570 129553434403483346 25686165997259347) (.w4 9359947094099554 92961086082056714 126597981563594490 58195885714771458)) (.seq (.w4 634111160549390 149396874943202550 60308958049243299 421724490285124050) (.seq (.w4 129553434405308954 72975941890771539 147847933754285522 363915398727670646) (.w4 92958131130540845 58766768370946202 257486521580332794 238908430004984986))))) (.seq (.seq (.seq (.w4 95464069555756190 150945519753955794 100136520431240906 92403728467035538) (.w4 363885643243390286 50737331337629858 243969795421569894 132085132961063290)) (.seq (.w4 257486521580326534 75935784391089306 257768000829460630 48345262209568354) (.w4 88884572647559354 113085035146448254 79731637689059906 151084187067944342))) (.seq (.seq (.w4 110127654088541882 48344794216602702 82403734694727866 149399387611270754) (.w4 262698984019532746 257627259084806790 248198130949495966 418065289869985902)) (.seq (.w4 420325409095626246 15552366807133527 129694768824259458 171493876162040550) (.seq (.w4 357411516836422138 132367591467453018 123787114609974186 109145716933725198) (.w4 254525596729935722 115317822 0 0))))))))
def a12 : List (Nat × Nat) := [(1222,952330235362612065511023750002091098028714460088162326144201851438166142544617506),(1975,40214035490343772361532869644676898955),(2301,104501592700395033161447326092309793115379608829998350163320872976),(2162,329432381815899344498772639822290007236624),(1066,2509115622699887968364590992091090490283507728),(975,4198966392339328297770586854375440),(2279,99153451909266092296145720767326466439099827378644529428759298064),(2901,628941548454523086008996069406),(879,4564552562437311975278347454523220260761247587700973298816154372576194156271452249389752494833680)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 395403818338027173 100846431502015746 125471544715975786 122232726028782550) (.w4 373167381029391386 104957299195579302 47358179883418165 243973033867936426)) (.seq (.w4 257627258969465758 214418131223908502 368636458066451078 56226169912528038) (.w4 150660213893571418 116182110436534638 110128517066066974 32449781679070286))) (.seq (.seq (.w4 238764226570034474 75935784391089306 149400482587807214 247349337820299330) (.w4 123785164530588526 257768001015844670 112381309064487839 387665442607795518)) (.seq (.w4 111538185733217290 109003025227122902 320815715450955866 255939139270017538) (.w4 214421202207968750 381191677331312062 257768000860920714 422711212086857898)))) (.seq (.seq (.seq (.w4 418733781390012074 320847566880845314 89441158603934209 120122223080976082) (.w4 273251624159480410 12033508412032222 301537514168582158 257486521481104514)) (.seq (.w4 250168434080947354 257768000829460630 46207812722823274 237213983705595930) (.w4 394558461329605926 123367659331850426 249035245519963634 149966907189697902))) (.seq (.seq (.w4 124353006576798734 66783269079944562 110127653777640122 133359501427678286) (.w4 100845984826068618 133491825079818882 250309257443610094 257768000829460630)) (.seq (.w4 247072209310519402 63414889406991806 304211787462840126 109003025227123474) (.seq (.w4 147849342262257754 106612425086013598 150108164377750870 248194553074888198) (.w4 262699280609254282 60027890119978666 402975838330887178 240310963622873406)))))) (.seq (.seq (.seq (.seq (.w4 212646030421810 133350224117837526 269021184540875570 43417543115837611) (.w4 17957084570911390 126183573098660790 48344059681773342 130961926269114122)) (.seq (.w4 245101777226504906 157420711242963770 257205600671571422 418065075100653514) (.w4 261989116186007146 114889274770796202 252138922237831674 116604344432401682))) (.seq (.seq (.w4 60307879980239566 52286010653476718 75509710616210622 143062747202262634) (.w4 420325267417536110 198795669107158207 22029366166750150 211804196511502)) (.seq (.w4 208222104063116854 347273766397743730 23997191586261378 186550124321901590) (.seq (.w4 74381358232307370 344465901352454214 98870256944097094 256924134427401138) (.w4 414267130102754706 133501999734262374 130962514527202494 244961026853117222))))) (.seq (.seq (.seq (.w4 191054398298594106 64534299611828602 261989000132234046 425210566304673386) (.w4 48345120791791214 112391216772652510 352198568997357234 126182503834913818)) (.seq (.w4 64530442760297774 301366481135012670 425244014328229010 413844917814499102) (.w4 243413060407209262 191055944496515902 261986831429867114 191092490363547306))) (.seq (.seq (.w4 269025951748533217 304216736537187490 60590660663053098 133639490391180970) (.w4 248057397740111542 64531228883233766 190492968829126750 262835272154419150)) (.seq (.w4 132652566983678670 255943949593417326 114742051871595130 132649912599915942) (.seq (.w4 421862388773327251 145878867048859098 395414392556686862 262831256096804758) (.w4 75509710737578802 371623111642815966 50456002384697278 364725240882462726))))))) (.seq (.seq (.seq (.seq (.seq (.w4 133634108572896042 395414392712922806 245101811483352322 248198470138138298) (.w4 364019345496549814 262830517474625322 24007803334658146 153345929790031494)) (.seq (.w4 247213032744096210 375710070548798326 364019345496542230 262553994487596842) (.w4 245242553369566510 259175989793066682 255938400543639650 272967941681221527))) (.seq (.seq (.w4 135468437569085254 93673440967072626 248193638189436398 238485487326663058) (.w4 418063967070133354 202041491697897098 170081987337423835 126737349100245882)) (.seq (.w4 302946641607855830 248057397516381158 75935685587833678 172337240077177650) (.w4 245239121565258486 262833425153989430 418073536323853590 247635606229135019)))) (.seq (.seq (.seq (.w4 40432997334849122 243975808417072358 415257678333677206 258050064261388234) (.w4 239331394172951714 143908499350163202 208761540390621018 132086142542883818)) (.seq (.w4 109989463497320946 414973402977339058 53415981325329278 317863355118464070) (.w4 132371568541246982 331507164612469918 239187392509318138 253546335859540615))) (.seq (.seq (.w4 17944040861111919 22735209974137782 239190656658904058 202040834446927006) (.w4 178104260330029703 21041618388458090 258049557248409618 132083586689080482)) (.seq (.w4 202040834546670218 44826236551070343 257909322460895954 127860702004974614) (.seq (.w4 378524717127763922 66782697849301090 60448578813626026 261283156608093694) (.w4 424541168774229078 319692508613646990 75226728271261214 31746282245689002)))))) (.seq (.seq (.seq (.seq (.w4 55955321596872174 202030814249419738 378519885226770438 126032265804319966) (.w4 131386711100165846 258052237642243330 247776356573715618 205552588759439150)) (.seq (.w4 83255143159507042 44660069720459354 241583344125281706 239191232227774102) (.w4 176844662442629770 363741723217958106 83255143159500458 422006424012425306))) (.seq (.seq (.w4 348256605189768090 133350078072956282 257908747035018570 179095749126331558) (.w4 432282640059832070 398822732491064602 133632034378028797 634549430724266)) (.seq (.w4 356558433242786886 258050055471441658 239190656654968174 258193588972233946) (.seq (.w4 205553400479292050 350201109869963318 92547944711396562 297593132249717526) (.w4 250731491681443902 341652444432116046 102397576069844478 121107574515239998))))) (.seq (.seq (.seq (.w4 122374538325593274 60871925183612950 60589320597472946 61011537357113038) (.w4 261290801581721254 3730627937501258 239049923593967558 257909322474134162)) (.seq (.w4 206397855498835118 292252495299548130 75236864419629374 380487818024888419) (.w4 60593594133448778 187820618608874270 131386324849071998 362230414615844810))) (.seq (.seq (.w4 166574429302101541 74661875648636282 60587503831550970 377817232910910706) (.w4 42861104414268062 187259103319763946 129700648813532974 305905594711220338)) (.seq (.w4 363738334701233022 89581982059767863 130535049218295762 423560030537979446) (.seq (.w4 58770874680017798 60448600316251854 24003045555903746 50455018833118534) (.w4 131383936762707974 395939450 0 0))))))))
def a13 : List (Nat × Nat) := [(745,5172571584518329578638584472305809),(2651,149916210557188875996373137),(2279,17376783250947354683354831872179322302958380882303253395669003),(2147,2698708711537573223873708292638235406617542752),(2986,8301818548571345518622),(1432,8265006125217219149888),(2947,4543769844175353945644437479161872),(2076,2497963888804656642892426868604997146222788680),(1435,18300255617836178079915),(2833,87401487108797301090743445194962911243),(2584,1557195827593096791955535640148027152975770593613253967944),(2573,104500789219135390836581593539793782880102312653880997792350535710),(3020,444692287756959609144440718916922991858657323502784158880313684111348023098204205)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 211461913916017953 211323289524711218 344737090080407986 2604272794280118) (.w4 287044774052168194 329825603454702586 59885633209306774 24003045555903746)) (.seq (.w4 238198810082510150 266346338929154666 128000859476395866 48491437406094458) (.w4 47501589062163622 329825599032722090 60448600294231702 88073787129666818))) (.seq (.seq (.w4 188945809915588581 384006246686460358 263820460198796614 319692508786399174) (.w4 132094792576347678 309833651494750663 16818639141274170 47359700559921622)) (.seq (.w4 32026498505082502 370494631558709314 89590640608613794 162342228464306722) (.w4 15694405464697306 33710569279395294 295901250417790590 20619581804839566)))) (.seq (.seq (.seq (.w4 354603244781986 18086891171414022 60456374431842410 131386711369778858) (.w4 258192974781160706 384003729718844582 187257625841311010 205552588759439150)) (.seq (.w4 252135241552693702 363738334701233022 420318661903199758 258193752322771399) (.w4 39865430324090826 20062464421201518 46661016698165914 187259099024785926))) (.seq (.seq (.w4 66220890295834414 131380294720096106 374584385282968634 292252447913876798) (.w4 415396453285431074 362235770409388122 398789820168087757 40321296856843674)) (.seq (.w4 295760508461067022 280702000712461946 46514472210339782 239331394172956646) (.seq (.w4 257909326573798462 207382962064791282 362200598750238442 415392849760160198) (.w4 363783981618245134 211604305229190709 178104311588760643 243968919469626394)))))) (.seq (.seq (.seq (.seq (.w4 23292816721117882 382602234442874898 132375773533248678 116190305321160246) (.w4 131380290124580714 263401928646401282 239196317428161866 75236945949170314)) (.seq (.w4 420318661590584930 398677545497988790 352545971184613 331789648869523562) (.w4 131384533748096810 48914147971374250 208792072299293758 398645208733652822))) (.seq (.seq (.w4 129561534924787370 75235287945650290 420325267559880290 398926734380076726) (.w4 347841736983514766 42855649906072738 1724797855930090 53832126126949802)) (.seq (.w4 8656118117761554 258050055593854146 3736842931471726 25016163909305330) (.w4 53129684257805709 126458957707679486 341643188775620310 130535049178983518)))) (.seq (.seq (.seq (.w4 18658418419242506 1759929463151382 24988276531986450 275775114897720886) (.w4 97190508005621830 96618508509711546 59885650334517522 35544189772170934)) (.seq (.w4 239194023915618410 258184415111879306 207382962131508390 398651608234268394) (.w4 292245348474097334 201608748067784998 398686947447746062 129132248433239005))) (.seq (.seq (.w4 58899307049588598 18366253326205582 48353444370908086 323104546542655030) (.w4 181064214081372781 44691598100470382 241577129270641302 323070775287547234)) (.seq (.w4 66782320135179830 383308614848022186 261283156539934374 263398256435866686) (.seq (.w4 239196317428161866 415396453121858186 132084428558246002 5841372443093471) (.w4 130117754517914490 15696166360132014 183314519464413346 23011320383079022))))))) (.seq (.seq (.seq (.seq (.seq (.w4 292103008600916426 61150445133179654 3731572884572330 315332468076642826) (.w4 270859958652044998 329404065224791590 48914147971374250 262413094017379390)) (.seq (.w4 208790461574617986 377112373015287638 415396453133782698 377143580156960882) (.w4 87330306735802245 388933617584638006 198514146799585878 340232914728846930))) (.seq (.seq (.w4 50886749272080454 369365557670510642 74664203310924922 241578392080418838) (.w4 92396010144597682 60448578813243002 261279716258158338 431430884402999318)) (.seq (.w4 239049923593836486 258184402039675538 207382962083798178 377118772515903210) (.w4 363738553629879362 418073368645676574 73933467566806626 60308288045786490)))) (.seq (.seq (.seq (.w4 148832675319056902 155452478279715414 44833972025229334 247353632772922134) (.w4 151790262654540658 258050055649827466 293194661635228658 83258364194917886)) (.seq (.w4 263679250263903926 114640088202022118 262275740708177594 155448539759553579) (.w4 431017583982612926 159527109156745238 90426269714951210 374580605693527738))) (.seq (.seq (.w4 153193307980499958 247353632719971198 48913576723028858 262271875375370690) (.w4 35548892409172338 151792685023569610 159784374601322910 347695811350037994)) (.seq (.w4 641241163695230 44693187161292822 18373490136253690 132085421020748566) (.seq (.w4 250168438481950306 159949648239729290 35536329866681506 158689397563523142) (.w4 350897031854496402 115620723742410214 159952976740035658 93100581591552414)))))) (.seq (.seq (.seq (.seq (.w4 92398226342089026 433121040049055458 308156904987362366 60590248361659578) (.w4 374580605693526546 421020738345176054 349381899691821350 263397775286148422)) (.seq (.w4 239331398485482666 159952998237802714 363743587289862538 414826042974217086) (.w4 363784050134036074 132506886031879701 15270615931258970 89441253099115942))) (.seq (.seq (.w4 275359001375082982 166988932140309326 66782698014574426 214226545477306) (.w4 131387445654661618 292253500134721842 93663094458222370 179940178382098090)) (.seq (.w4 24002040579431754 414835886848935238 253972309552370906 71286271681956186) (.seq (.w4 119981979564838518 377283866653428234 166991483187570809 377252943088911238) (.w4 344736943851771302 2604273021682234 102397185035010562 287037275154877502))))) (.seq (.seq (.seq (.w4 60589354956956830 61011554602781670 245946734865352374 262130012387607878) (.w4 319690696107037914 132089831637585618 214139388215897130 127862028108274322)) (.seq (.w4 47510578207198774 237923993461523114 633960836832022 60594861110527098) (.w4 263820460009655958 424542607588263266 258050064216567318 239189896481676450))) (.seq (.seq (.w4 415396453121858186 245977976486168666 418207857278129701 66222071593905018) (.w4 20901555066970266 44546535358662330 239750320992496114 319687165651266538)) (.seq (.w4 263817908865796186 24003621122415934 47359133667729563 45107251977558859) (.seq (.w4 242002167932983118 31737984057187030 133634052877518146 242005492155354550) (.w4 48991954 0 0 0))))))))
def a14 : List (Nat × Nat) := [(357,37222562484249384578182962097003536431),(2584,345761116550607351708490225474443003035678),(2826,190835670258977469785746895670491975356619803161526344),(2680,64306576892442251096879308167127146655),(1747,12806728253632761584477833679149648161085924557075071046844432),(2086,792040591848222334509726327219352830263428413108652698124136829263888),(1746,742801806672321019879388160012),(206,4192887226382474642586791781516553937660223513),(373,14080843299609674990153883279868315184589775993567605509127497119992979481)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 127862158148835153 310123523274113926 162342297317352598 196963152202508762) (.w4 22166835183160918 55943643416429518 3730095363917278 124352233218441226)) (.seq (.w4 315332468113082298 119980540682904778 329397936306457574 48493026431019682) (.w4 262412922101498538 208789778624355202 397802016483120118 75236864419630762))) (.seq (.seq (.w4 93664872666312206 397842522316023906 131380985899723405 319697877452922994) (.w4 347984841103813263 44833971750245898 775461943089802 166006192178536146)) (.seq (.w4 373625143219267054 336152897579581493 373593720899314498 373624283880292866) (.w4 123649752909948725 398779709886107202 241577129270640690 243969924313983354)))) (.seq (.seq (.seq (.w4 133491803481774926 331936665805589094 35536329866681506 258193584646586882) (.w4 124343849532068834 214140062195713722 329268257391876754 166006192199109954)) (.seq (.w4 297599149673354762 214139383621821310 35544086723762834 366983980241360618) (.w4 367021063783516702 41728671774213141 329297837898931870 336152897579581493))) (.seq (.seq (.w4 366979058946614082 179098210257015406 3737418504154642 367008264907719666) (.w4 20055772858353041 21040965373599926 40322508037619718 370076671297919698)) (.seq (.w4 38211707727054150 124344695779694322 3730095347140630 349382663881688770) (.seq (.w4 258184767132337854 381899148499164326 179101117835449518 239049923467881102) (.w4 75236864419633810 73819774092225167 64249934118063170 205559774396754326)))))) (.seq (.seq (.seq (.seq (.w4 75233943914621582 363738897344441870 65349520159217250 211464181705409706) (.w4 383341037699142650 80011712751276985 21892842055338214 238205464144450446)) (.seq (.w4 634029556308758 241587574668067506 383306420303627618 65939415394618934) (.w4 398507276049129582 424542684785352006 319692899356061206 239190656549072414))) (.seq (.seq (.w4 76352039557597458 77055602439030954 96627807062525642 214140062195713722) (.w4 82404095364242066 201619210655706154 431267805874171562 368808895430198590)) (.seq (.w4 14719847393200666 35544631798333774 42020802532671594 257909322474132078) (.w4 179094752845698818 97190757354515994 60027032102045718 261280991875892922)))) (.seq (.seq (.seq (.w4 239331394172950470 82410718270402078 414829899538050090 267449369481260650) (.w4 133635839732812006 259462163659424434 40321309742792738 31884422398941906)) (.seq (.w4 127865091654615282 377537390198593362 14708607282381322 66782319855731022) (.w4 61150445458229946 48494177295337130 60448578814026498 132094801013313174))) (.seq (.seq (.w4 384010107745541378 262413094046477374 205552588758129994 397797025811869474) (.w4 414826042974217086 201617552499224170 65524817080987306 269162652196998070)) (.seq (.w4 96337024933365830 90145116569011890 148837292101807802 40472647209917138) (.seq (.w4 492604976332846 243969795462865162 247067519178575530 249605479938595654) (.w4 239190656603200454 350089043370545546 155447276833935050 293202057651624822))))))) (.seq (.seq (.seq (.seq (.seq (.w4 368812215756851782 38215096550623550 340514363848328238 73959966172456670) (.w4 116181075191729306 60589320630503946 110130436905436474 2611261007928398)) (.seq (.w4 75233943686808066 247212946929945190 258050055649827466 35536329870613382) (.w4 151793260531623626 109893621100384670 159527384047887225 428338353414672830))) (.seq (.seq (.w4 249605380941091138 247494421747928746 258050055649824986 82406620565930090) (.w4 155448621441653687 42011568740708350 785577478656446 347976388537813210)) (.seq (.w4 254949320984954554 11752029334219158 148829969354522630 35539568108449470) (.w4 247917089734852714 239191232227777706 157138038093847178 247353688631611806)))) (.seq (.seq (.seq (.w4 363738897325562694 201619210655696986 363784050333131646 10321161898370565) (.w4 239331978265298566 72271292372782131 372464956585609030 212868803558189706)) (.seq (.w4 367960897288219690 75228111063427470 262412612854160714 90426059003862338) (.w4 93099693291932902 247950396992980970 89587586890016065 91271188417161434))) (.seq (.seq (.w4 355016827818673802 378516015603059762 71287212427383454 75231551434328662) (.w4 384014909505611466 96618113320428414 60448600346003978 261281009056942442)) (.seq (.w4 209776530225960906 247950027662368034 58062037229831737 213430155629364102) (.seq (.w4 83258359909650134 57534658423626550 37085627448624149 23015696897081354) (.w4 109858664571148210 212866183473595454 48913842819499618 145600299944451550)))))) (.seq (.seq (.seq (.seq (.w4 384003321460239978 261281017680307070 2608516419360714 258190226305127666) (.w4 241060960295787282 253971039167260845 91138946526939634 60448600347838986)) (.seq (.w4 93662660425746794 432673647182024018 123504896383322522 167699551554833842) (.w4 200764202608699790 90431277624531658 60448600347838538 261281009056942442))) (.seq (.seq (.w4 119981979527745234 258189461833199130 159674688701012626 36775033751413630) (.w4 368098924538168362 133630853046141530 364586976912016262 159674048853247954)) (.seq (.w4 2604195470972874 243835577916008138 119981979527745234 188660052714131126) (.seq (.w4 1725201585079358 267059767266313642 415112585661059742 75229944946432706) (.w4 262129724991803434 35548892409175326 384014909505611466 60591283437249406))))) (.seq (.seq (.seq (.w4 61011567468021430 261281000466746206 239330543787120586 159672992237950794) (.w4 268992529755875426 33436443004702170 29629220615687806 1759237960434510)) (.seq (.w4 167689277876544966 262276471016330826 60448600322017130 214272939870723330) (.w4 262412350870857418 159672992188929906 243835182784647210 201619210656229474))) (.seq (.seq (.w4 72527668842540714 310404757635272134 99011118776257054 341788401734557167) (.w4 14848172465784138 62030144670859278 420456190775462405 38775070167999982)) (.seq (.w4 75228184116398914 493786013698646 166005333256242418 396672620566748654) (.seq (.w4 262552096104322770 198517921905451902 341746990680051674 275636164122977054) (.w4 87330546379233990 207105739102161202 338791926 0))))))))
def a15 : List (Nat × Nat) := [(2339,10245076055004414818473829468089189690646223201548410520961035),(2826,149915694034844012844163217),(780,326692176274119971284885748008145788321803),(2951,4178681510482523156926665744449566),(1915,4766893681883910572154774787072139),(440,2176296333569334118611494794414552706199505355612562366480),(275,1477501569735051841159735834010107691011278189853900259344),(2428,47250837852607444618284495774027553635388490554619420946225966561483006557219091766149127),(2584,12369169716731753271579228053198634699434831026563162161807815022257635375)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 60027479027426733 91281092524706306 33712622406276866 23997191361078814) (.w4 165999964187989746 4152209063222766 56366070655680854 257207107966140438)) (.seq (.w4 71006072268719354 319697310559705034 190775977164607114 142780477763293554) (.w4 205554401262508690 252139205655071318 211734375403178 55381827580274914))) (.seq (.seq (.w4 58759183466310914 179093249455757058 186267515412086874 131106309979286787) (.w4 48347684540982858 33712621334009586 32023703779477850 20766611422118454)) (.seq (.w4 211116970025150 312377333024359838 133634082982795006 91271914405831926) (.w4 23997191693602510 311663264946001650 385980552958644846 71567291399342942)))) (.seq (.seq (.seq (.w4 66782160954396054 60730075264648898 4159729569564326 130965989167664810) (.w4 157139227769511214 142780477656601570 239190665239539306 261988892798293714)) (.seq (.w4 373693344122220062 60307845816977474 262694534338774882 264518010167274755) (.w4 286905192030340794 48355458743344854 62569163217502890 179094765631249702))) (.seq (.seq (.w4 75227029024348814 214280821248952106 242853416741214866 162059224547010050) (.w4 303368042360669750 133634104344382538 293228041007074518 42011130520738894)) (.seq (.w4 341648334156537850 111115788362787390 60307862813084342 262694534529884122) (.seq (.w4 239190656628627190 64530434157653250 239330638276792690 319696940951863386) (.w4 101405404245202642 111155426643216702 162060499919118181 341649661392525058)))))) (.seq (.seq (.seq (.seq (.w4 96340379215528234 40182384751083534 329825676341357602 101404751359060350) (.w4 93110220422977270 127724066073544794 3173897279446194 142784240346010222)) (.seq (.w4 261988519154099070 82834536884374615 331236646132848382 313072606658759058) (.w4 33712952983357986 40464293517927922 103234574892728978 389350276568123462))) (.seq (.seq (.w4 44544783067711162 55950730326383638 286893728655803802 254958911750086190) (.w4 397521512099938310 47500377971695806 3169984557154986 257205652329927278)) (.seq (.w4 319691743952968838 206821755939131018 64533603903149358 239336857281562714) (.w4 186272338860776074 415394692147251798 384600498396010082 60458156590696521)))) (.seq (.seq (.seq (.w4 4163492147965130 262837015706667606 142780477656600946 201619210656226582) (.w4 122232725917380266 70167312426403686 317048672672220914 166000831743460177)) (.seq (.w4 291960643465061170 251012961994474130 131379805022126094 252135241584815902) (.w4 130256902863528830 258473260060705278 206821042929605814 205554401262506978))) (.seq (.seq (.w4 31748649640436531 133634091529602378 172198624401759366 258613022830826798) (.w4 179094765609490378 21851706124343946 131390550790317158 83255898843458810)) (.seq (.w4 258611442282859330 172200157705084082 179094765631117258 239049927696385834) (.seq (.w4 17948004948974222 261988656594748342 126033245100872479 323485914026386227) (.w4 20899987347676862 492587680204354 243969705268282602 130259845010629790))))))) (.seq (.seq (.seq (.seq (.seq (.w4 31737757501686270 110554864712386030 58617887709402878 367825395398807254) (.w4 9360312417977170 239188826998381254 190770685537095286 367854240158387894)) (.seq (.w4 207097003016521261 344748875319422214 15411384239728326 349392040006451206) (.w4 47640608373153470 127869128829114114 101403901179530402 239329564486733450))) (.seq (.seq (.w4 186266613638044302 66785760245908406 60448600340236058 261987630149213442) (.w4 362616462355697322 423553450522119894 20619581792256566 280431976115283658)) (.seq (.w4 206673733985961310 206817735728244950 205554401262769122 207377709319782910) (.w4 157141426843489582 308291035936300310 128150629343494818 74099741495069278)))) (.seq (.seq (.seq (.w4 126032570646333490 404835287510224598 130959327516109130 157139717447949606) (.w4 142780477656601570 186266613638044302 107038575834111254 133220318840925427)) (.seq (.w4 92545960394952406 60448600346004382 362511889548512918 30337688376640337) (.w4 8523021168214022 207247013446091650 354880239368339530 206673733985961310))) (.seq (.seq (.w4 252979644770364658 367826623864839186 63968734022535058 60167125311489898) (.w4 33430408620213942 207376815914418686 206821760111551358 64533603903149358)) (.seq (.w4 201619210402334810 420318193553840786 60130220061957398 123364382265904530) (.seq (.w4 157141426716869710 107318487498821330 261988892736687274 90296132051174479) (.w4 131102036373079778 424406603108255814 71013674392955914 64534411377448694)))))) (.seq (.seq (.seq (.seq (.w4 107315193304647770 261988892736687786 349384764387403059 131105025870072926) (.w4 67629309142441830 117586268196766618 132930636016061586 330103698249687706)) (.seq (.w4 370925133270427762 117870771407095854 111677475605908542 60589354956950678) (.w4 60448613173495466 47509126732916842 120120629767242410 319692899356052650))) (.seq (.seq (.w4 206821755939396902 75226156935221618 205554396967800794 201609310494069934) (.w4 38816357680483306 252845727937926897 271837995899096726 74381603045182518)) (.seq (.w4 262552323968927814 261987630097046826 107319638532884266 373730249380504883) (.seq (.w4 335033565012362934 262837015706666062 75226156959863154 93668793755570138) (.w4 282812422046586466 3167557747016002 416525303602941506 493034339511306))))) (.seq (.seq (.seq (.w4 132087598562608370 72668440636888822 62560088083990194 275319621851883390) (.w4 47500811587485786 416515691504009898 44552763061240402 319697310559702678)) (.seq (.w4 179093249455758630 186270423152662226 132089827342621974 368804776867311167) (.w4 29742050520663850 30612205765460710 493197810271778 44544044325078582))) (.seq (.seq (.w4 258614135184097286 17948004980300426 41588660130481482 273243084599035382) (.w4 20618048524846298 349380894332355126 241154955509695926 31737757487274642)) (.seq (.w4 20618648748917418 287044769757200458 206673733982430366 207237405479217394) (.seq (.w4 364306601556910698 110270946958976574 97181419769761230 61152296353466210) (.w4 43736027840710330 0 0 0))))))))
def a16 : List (Nat × Nat) := [(2880,545853130434654200962039480771159136551054),(2252,958242063857364059671267647645),(1967,1918036971287529318212200297754344243027083271),(29,42207126908585347364479329126608011294),(275,190834117101250144682542977707661100988942122764976144),(444,631413802973259747867655020683),(2959,12806728253632852928330166528011308656026410253554431983599632),(2620,74444881359219015004779824548091748497),(365,12655691549018183399907670030374721528164224484227259381792775),(310,232569649410833692114205165636722107053454264118523458000783124007267432940294410899387943516546093284840246353952412395495346128421747612169838561025310724)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 364019358360209093 132085614280383746 262549781291670526 157139717447818542) (.w4 142780477656601570 93664872468388498 17948004857484898 416555776414778446)) (.seq (.w4 100427547621795653 303050507719608166 271842071679934466 113930091576755890) (.w4 64536155211894410 113965456195520602 355719067734974097 271835088027191366))) (.seq (.seq (.w4 354878577114284038 113933304005461318 262694534398678986 239329564440467190) (.w4 294958586475780750 53556938774744453 287035578560480526 275353525180106002)) (.seq (.w4 47509732082919114 206680691943342762 373175962663201282 60591025756112970) (.w4 60032254927900310 364026711679239862 17956740995685634 4154614307161166)))) (.seq (.seq (.seq (.w4 206821760287315118 64533603903149358 201619210402334810 415394692153809554) (.w4 421723565721366186 81561066318536346 126032261271590658 371908414440408930)) (.seq (.w4 132507439915011234 179093249455758638 207381046412643938 66641216262348054) (.w4 424261703730529970 64536159349049314 66114456783358042 196402014792000629))) (.seq (.seq (.w4 86073367286588442 81699952440183478 207238771498092814 198511878748318230) (.w4 383721503052597078 56369055803180382 385831839513117542 424397905528955394)) (.seq (.w4 78889901403089930 206821751697377014 64533603903149358 239190656684722266) (.seq (.w4 142780696760489682 132089827499382534 93100625332969987 194150172325481135) (.w4 96200131373378834 126032789689664682 346434598604449574 132507439915011234)))))) (.seq (.seq (.seq (.seq (.w4 75226156961045802 201610809390078606 96620316817561350 85781343897454442) (.w4 262835233166132906 126983872667390322 308851353930369498 293517933226077278)) (.seq (.w4 58759531380539398 33426629028424214 325176816738675223 406098956873433978) (.w4 421303239817236126 41728933755421938 258615200501930774 129556157494793974))) (.seq (.seq (.w4 207377709191338930 31315003158271278 357412174376214 302094558554564170) (.w4 423831206044696582 207108071424861190 332918606893092554 207238771354052674)) (.seq (.w4 198519687021799958 113792566539788874 166007480578153434 85782465171496210) (.w4 122375135284496458 60027032102045718 261280991875892922 319692899356058114)))) (.seq (.seq (.seq (.w4 190775977164869258 75226156935221618 82408072454544018 201619210402332790) (.w4 420325185813157638 214280666861183491 205554405527459426 55357385971799814)) (.seq (.w4 65372569827083830 42020587831755658 166003769616176650 369375706791881434) (.w4 74663670761985794 126032914118544614 131380294419025622 403425855114781118))) (.seq (.seq (.w4 101413727961686390 206821760287313590 64534411377447282 142778308714760282) (.w4 261989163395526250 405298130479033886 52292032381134677 93100015735605434)) (.seq (.w4 127721566402583854 385280643902703350 248335307677572046 404557690980085514) (.seq (.w4 262694534574442118 257205600671565150 239050516244399030 239330638276663950) (.w4 269311829297638635 348862805355071510 98871351989709553 60590849816075274))))))) (.seq (.seq (.seq (.seq (.seq (.w4 92265769693423290 262555540664813514 24282785312742698 179092407642697438) (.w4 206820012160784330 271952895946724654 121112827496178934 286895219071847830)) (.seq (.w4 18507646763246462 269305193689326694 166011436202527298 33437512523263710) (.w4 258472289612797450 62705090389286030 262694534398681982 64533603903149814))) (.seq (.seq (.w4 239190656684722266 48347684571125458 405015302373840646 267623902688122625) (.w4 198519077224387182 97191014967486722 72833602356054234 253118221846382866)) (.seq (.w4 403425855114779666 206685360661537142 319691533718727934 190775977164869258) (.w4 64534411377447282 142778308714760282 201619210656226582 124069670826389162)))) (.seq (.seq (.seq (.w4 92397595042719150 166008687423458778 354312685345246786 78886383794203310) (.w4 262831256089593590 64534411357001462 261987191894509658 107318487498821330)) (.seq (.w4 99047488624073726 360643870587555085 374717228590239202 344457251397378666) (.w4 124345168341048594 72553140988741706 60589354976086706 364019358376330922))) (.seq (.seq (.w4 252134691551780098 262694543111168894 82404095152165234 93664872520945626) (.w4 422250672121255522 92255332799286674 355751701137532798 282813376790594829)) (.seq (.w4 286191389970989062 53551179158986370 132930146321237338 289005714429379466) (.seq (.w4 207246957764349362 377539425987137090 124204529341638206 66641475011284242) (.w4 271843214105315002 206821755939131018 239044919691645922 107315193295997222)))))) (.seq (.seq (.seq (.seq (.w4 113933304206006218 157137763238876682 271877638366631522 55382866819484317) (.w4 207241945269208562 21888658812502954 56370932904692402 24279057190683286)) (.seq (.w4 74522769974951950 46514970446989486 241586410814899546 131380616843701258) (.w4 355719067985189810 257205647869285898 214276303042845830 190775977217820406))) (.seq (.seq (.w4 239326394668355954 82408072454544010 201609310613737434 4161103995014122) (.w4 62746494026198558 207098983058052557 29908281915540190 56648524889260878)) (.seq (.w4 18508614134596462 12175787840700438 42011581265283326 251996531221663282) (.seq (.w4 207241017709628994 373175962654680318 79731582108510466 72553141030029386) (.w4 60026387842796210 60454467393097366 261288345179859050 93664073505244918))))) (.seq (.seq (.seq (.w4 129551373019713234 75231491340435574 179092811367909162 262833571135689074) (.w4 418070465564581142 121504314883905122 310965804981881774 206676727556284706)) (.seq (.w4 253546340176037554 337710527890131014 249740633858049994 17951522570708190) (.w4 419896354609890230 98729643799813002 395549026918407054 243969795421569618))) (.seq (.seq (.w4 214280142738099882 247633922382437546 400469255796467071 133630883310539374) (.w4 44544435520339982 98740162343409162 130823069832122026 206959942118741750)) (.seq (.w4 48914152213776474 239748229346825990 376377535322462154 66650086387025938) (.seq (.w4 131670220875471754 60590780898945598 493218252561926 18226928561095226) (.w4 205586295835400914 0 0 0))))))))
def a17 : List (Nat × Nat) := [(683,9086997403815183768246171582324800),(2194,25714123074339487518755017831928971631824931937227398165291072),(2693,2832367524427284884346628192578538912335806493),(703,23295302987449491280682090795603530528218962706448),(2951,505132130279049593531979530270),(2399,1557191337860055703876084203145300027669309261168794509342),(867,4471628839701850289493372983108391675211382814),(2398,12756554357109345111854317828445319484343413231778756897628190),(1460,20006221714269747125610065246153589556106691379212)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 206673734133163385 206816520243194006 257903743263904114 236652004432221358) (.w4 258189461698714190 205584427386869482 207243534454163457 206675422141816570)) (.seq (.w4 365567848706541786 248058076338128570 206959942118741750 62841249322174554) (.w4 70161561638213578 190775350039740926 122100926255963006 288583132745633402))) (.seq (.seq (.w4 493223348470630 272117164280578066 290411934045117138 205553159811040182) (.w4 190775977039824842 75230503442125170 207382373721119906 239753623653648162)) (.seq (.w4 247633909571196874 132223860318181075 116611435243181826 365567672611834558) (.w4 288588527109606218 40321309760750838 241584010055320070 249742682728508394)))) (.seq (.seq (.seq (.w4 157139717434320250 257903743263904738 64254156178136230 239612804722788090) (.w4 247633909571196874 20619809460226751 24007697195539154 279970354327002274)) (.seq (.w4 252555843379333094 109988776062296702 66500303698331306 83257380601792370) (.w4 198510775186953970 337705876262947518 127721231393560522 190775977151241026))) (.seq (.seq (.w4 75230503442125170 258189075317854170 247640437854508778 60316305890192926) (.w4 261288692752522614 91137885550355402 247631534272743374 322397242640898954)) (.seq (.w4 20625504777208369 400609331470609898 400652324418421250 41870753606872289) (.seq (.w4 236657403454888726 404311494525529210 129132639273953633 23019609535611838) (.w4 32030854809583626 349393040483352642 258190797377181430 205588107988767918)))))) (.seq (.seq (.seq (.seq (.w4 207101207773126901 387672718293280838 248198130698230678 111679228029900538) (.w4 91271690786113210 247633669005577546 129129289301265739 89017137862869950)) (.seq (.w4 297027777102941790 24002014872936690 207246377828813998 86915692068154594) (.w4 60589354956426426 61011537547697534 261288693027899062 179092446347857462))) (.seq (.seq (.w4 48911961833015386 96344369406613254 322364283078512010 329397923366770186) (.w4 252282150802755242 206960775388669890 331340791714615666 305195778664498370)) (.seq (.w4 198513068746285766 252282876614346842 329397923366774046 248056134873452202) (.w4 313254021848176362 38070699949884461 9359955684818962 39656762376258562)))) (.seq (.seq (.seq (.w4 182467942838114045 34693498434561102 315322353397727886 53410845382878422) (.w4 48911742741976834 132505365357991658 105204096832537703 39628264527859406)) (.seq (.w4 39659086154109922 115199954366174273 20340645193384610 236657317650050506) (.w4 207237581572867174 83249327580458110 179094765508431542 206397855352950746))) (.seq (.seq (.w4 247633295167131306 105202559274224755 207243302479660546 41307752368910226) (.w4 23023659669325446 24008985694643914 265221645893441266 261288693027899062)) (.seq (.w4 179092446347857462 252273440618519718 60028161696408862 206820055010583698) (.seq (.w4 17948825288514442 190775994131092654 194120275873438590 386687074830189430) (.w4 355273350253126 58899341296867070 428625051079345798 48914152192808694))))))) (.seq (.seq (.seq (.seq (.seq (.w4 23996761836031658 40998824956598002 41455507591990850 493876239862342) (.w4 58759260745701122 243976993826217178 331379660267397182 295911236041513630)) (.seq (.w4 265230953175646890 142783647402100486 48914156561308834 121951248026904514) (.w4 206958507760092842 157139704549283574 207377709319782910 400582171401590062))) (.seq (.seq (.w4 31603445578662130 295913813171675355 186273940827608822 190775994131088750) (.w4 57914104839246446 239750269244612386 349534839032191566 259875678524350946)) (.seq (.w4 33433247504860034 132092335807988222 157139717325003658 142780477789246434) (.w4 186273945143553642 190775964228322670 337712430615305086 63264282357572295)))) (.seq (.seq (.seq (.w4 57924356931160154 241585551923938870 131663075133958714 37789216383239214) (.w4 432428158596487778 249041310108550042 341643773019885230 132506885854406826)) (.seq (.w4 258050055619677830 96479557665100974 248198822140382434 311249071086046774) (.w4 265224862785932166 261280991876548630 157139721752091914 206399406115983322))) (.seq (.seq (.w4 89413702066836450 315294759391399246 20628326343443942 23997187075801654) (.w4 18084838432249586 179094765508437706 32444000610098346 72839744244356866)) (.seq (.w4 261568595771459258 142782977460215366 19748645330949294 351070220944354762) (.seq (.w4 236938874051306698 207236941904812614 71291631872449446 179094765571476054) (.w4 186273940901007322 272682893232637294 60590248321292026 157141388188780214)))))) (.seq (.seq (.seq (.seq (.w4 360927595284634494 295623172416540262 633346636588398 25122558675583858) (.w4 53415802141087182 207239930976215922 70450479903345562 349389845165442822)) (.seq (.w4 157139717325003658 48914156391044066 247633295167131254 31745968439919542) (.w4 206676105137035010 334604398685138990 72834083385715058 265790862156170922))) (.seq (.seq (.w4 361204608608181646 261564528624476814 257905804822255350 206393019347704998) (.w4 86768671155623214 270710399353031386 247632406284934726 338838299308432270)) (.seq (.w4 26669760528327426 207096779657380590 162069326052142710 432562994920887694) (.seq (.w4 249037715217385826 373318203436503662 79731362792545650 60026405014669834) (.w4 61017825380206266 361210441174288038 74241278061126286 198513068512452274))))) (.seq (.seq (.seq (.w4 75229653064424330 190775964080739502 97744833579519638 270710399355652982) (.w4 247632406284934726 67485774334499726 265925333286717462 60448579005128066)) (.seq (.w4 349388788738752618 179093249462576346 331972107845311658 365578912795796109) (.w4 44692959575738686 241577129270641238 334607005973813914 270710399325768930))) (.seq (.seq (.w4 358116097823805078 206821313506125182 206959942118741294 201619210402334810) (.w4 186272364648144034 337747464507305642 365008983609906945 109989463264405894)) (.seq (.w4 494421659681362 44549473185237074 243981250346167850 252275978795689182) (.seq (.w4 157139717434317706 75231744713626594 62846781208337574 265544335471483550) (.w4 248755531513931437 339567156336861054 0 0))))))))
def a18 : List (Nat × Nat) := [(29,788670599217888418826989841986465979806062761651770811796369992908830),(1933,38882231351201932913225512174756274181),(2290,20691779493806795608722615576257588286318964508854240756711454),(2846,1054478167514261180959401229598596385220175708429484146692),(2872,1054478167514383882702509263957942013745543837840960602126),(2847,1356858756507256508738071404689),(2102,128720479432893210566333157909682678850293572739121156),(1884,1020128788623811615228200984721),(1769,8965451508669726652703928174723130),(2399,42207167473404554667820177021110583326),(1886,1563321320023519301505029833917292805489166650769890713630),(2412,1853665840423992919361986833719029054283321718700855025908583120470032)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 75231744640624049 71003980638001986 412431216393627059 239753623959831114) (.w4 123614651013464746 391608385804242242 102388380668072558 270287826337736890)) (.seq (.w4 114634479061510718 60598644982351946 248058076337350554 206959942118741750) (.w4 245519406860929114 258189461534082850 190774022902193530 124455373702765438))) (.seq (.seq (.w4 266066509147080394 107181100352085382 206962051053067194 265503232663554138) (.w4 247633432722347754 123640789132680707 279016136082401446 265928550226657398)) (.seq (.w4 79311882099301942 79731582097370666 66782160928180298 206821992249231034) (.w4 75230503442125170 127726763340140242 258189461534082850 17948387201850746)))) (.seq (.seq (.seq (.w4 190775350106592778 61152875262221182 73827625292335310 270148617588902886) (.w4 265509520451895806 245520446178526970 142780477742847278 93668355668907754)) (.seq (.w4 128435295610772291 60309808677988486 60448587594270394 261564528624476858) (.w4 186272381754478962 334325934649838182 322472873915913974 124775614146485150))) (.seq (.seq (.w4 83252531886364418 265513970052575318 72553897136558702 132092335823062698) (.w4 179092446335278082 358109397594343514 206397838273877754 266074320577862526)) (.seq (.w4 60316306765061510 272687145157855210 206959272188650442 322397259820768126) (.seq (.w4 86635299384665405 22307899194414542 354728850158453366 206673970187273570) (.w4 102397662124513026 124344936147782054 265643858311055042 355856584051721918)))))) (.seq (.seq (.seq (.seq (.w4 261564528624476858 206959942118742922 198510775020756134 334325934649840942) (.w4 265684750829950710 124767423509761405 430874145060621998 20908977087128974)) (.seq (.w4 71567291309301426 243974743279863026 239750269303196506 262974532190149582) (.w4 60028260620119602 252275979015103634 157139227769510794 258044480752260066))) (.seq (.seq (.w4 198513085799405290 56507799407926142 310127225606176786 380353346904857298) (.w4 31737748902977826 376267999649795786 265927562435038698 206823237842839578)) (.seq (.w4 258190793082212722 376300868858746602 376269657558419501 60308288036474314) (.w4 265650331021937638 93668291371144714 130823069774587262 75230503421678894)))) (.seq (.seq (.seq (.w4 418073385986101210 348511512779101794 66360639977228758 60307897165482678) (.w4 207238771498092814 427353461517129470 70158658401021046 332082918142711306)) (.seq (.w4 252275978795681986 206817731541408650 129551153883844978 127721205752989990) (.w4 258189461608531746 419933038068303214 251570126682794805 98599394893039342))) (.seq (.seq (.w4 93100015431263610 434950957201985070 432838710268211126 48914156520539782) (.w4 24287710820402102 312085387040327066 125759483860555518 92405764072476374)) (.seq (.w4 248900555716105986 365576979871112094 122374942053434830 60589320616609642) (.seq (.w4 248198130846343806 82405753142186354 290412827408926474 206821609906050570) (.w4 239612890594874338 247633909571196874 206676105056658047 51695445302251482))))))) (.seq (.seq (.seq (.seq (.seq (.w4 22174089619505922 314627337549578878 430165522704436910 45952565965434814) (.w4 633333730312654 40322516664266682 266213074812600846 311393764216743014)) (.seq (.w4 290421288594116246 419900598172058550 190777239833609582 63410113566807010) (.w4 75234493376704598 206820055033910882 239618332258273058 206399405990156958))) (.seq (.seq (.w4 419938157706817194 267202016593516289 166000234810771702 128425099165894322) (.w4 415819833636620358 78893496566881046 252275978795682946 157139717434317706)) (.seq (.w4 258049742087197666 214280142616727138 62289121585634474 270437969525811366) (.w4 356736515479509898 356702172960991061 127721205631355066 92255623780075298)))) (.seq (.seq (.seq (.w4 329124195442986566 12033061697291410 31878319256182614 179094765541196026) (.w4 207237590356531866 70160453363335419 360643831860629062 366843376857717834)) (.seq (.w4 124343050626870826 72833928810794354 125328582556321642 415957899945250266) (.w4 257907269361146762 133497387022097050 64249676419896842 435384234349365002))) (.seq (.seq (.w4 337702118204577514 142784497873651802 415394254265061746 405822471893659306) (.w4 327708940464883122 133209005581604606 207243547377339874 123226677063390962)) (.seq (.w4 406390911853200846 102107987768839634 56367853087558710 60307845620762022) (.seq (.w4 74382049666465806 48766770260674630 241578151719935370 71146071271222250) (.w4 198522921333624470 133492366097713122 64253202745077406 258190793093094286)))))) (.seq (.seq (.seq (.seq (.w4 337702118417434378 418065066591586394 206820055079784818 64294675112991614) (.w4 253970029841556885 129551673754454254 112668058216368422 23011337708940387)) (.seq (.w4 399769901986676746 206820046392330062 33429184356750306 112673229482820106) (.w4 142780116895993442 31460752504232830 34693498507043918 428757499156567106))) (.seq (.seq (.w4 207237581598044054 33426646152320758 78579784394413830 5841414693686190) (.w4 216051912213282 30190199177676498 370492393749027742 327994285415142798)) (.seq (.w4 8527706958660238 93385317549937262 206821313544006446 72833946076648418) (.seq (.w4 18367262330652746 80435411056793098 81702065566714434 142780696696129210) (.w4 269444117378472830 309984340528532398 80439229278652454 24853247103671722))))) (.seq (.seq (.seq (.w4 130823069832128202 258185218214662514 116180980696025786 60027925436368766) (.w4 198514258345133734 82405753054375634 63404083248957714 128008302841892826)) (.seq (.w4 101695035440664147 206817731502746742 421725942031128326 63404753328082050) (.w4 269726309867559806 58764225813743854 57070634416417910 133631604550993526))) (.seq (.seq (.w4 432845591033087170 248197873119732938 257903743237953270 33429184356752550) (.w4 129552296545162762 207382841691277606 405827853503404926 133356924536691766)) (.seq (.w4 428618836235200454 24849480595736414 432848807813251178 334331449545659914) (.seq (.w4 248057522078157954 258188387855571854 81709040593604194 60448600340236986) (.w4 60027925436368598 57378470 0 0))))))))
def a19 : List (Nat × Nat) := [(2782,2535583484940485071066927485657093),(2399,4178607233475703124302857209643038),(3053,2832513178739267598247882660589431972900069423),(558,1020129090412454574280376795276),(456,4178607230453277804729849468157982),(2840,5531249111534410628082800925382749934199054448),(3046,8356979216328936094758270579982476),(437,216712667127745147003014963300372284431383786488293997057174447323686252174709221898825600990518901456912)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 82415085970726145 206395884105173082 207381484615177978 85087117195844478) (.w4 113086229345929454 88738862740212630 90998981870948054 81702065738816394)) (.seq (.w4 60591377943825082 31888630380201654 206820063527241350 179096333375045874) (.w4 113085034337244682 57318794333325890 40193826522334838 331373788661220646))) (.seq (.seq (.w4 379781742321670810 289990614916208386 305477026006898186 406387608919413358) (.w4 61580972889804438 130823069794239854 81700047113229614 60589921944143894)) (.seq (.w4 61011567468021430 82415085973216514 142784334547199358 206820055079792234) (.w4 420325185799786866 254109285829871319 421729343608129782 252275386309617010)))) (.seq (.seq (.seq (.w4 93664872397609854 315323757894214943 413986561164772626 12314992165334654) (.w4 380343622774364882 258190793240814958 326556447054038370 182467719349078582)) (.seq (.w4 50878322480055854 40322516627554318 239615686650430758 133209005731292526) (.w4 198519077229759970 360511676044612206 272690078643072286 207242258807858462))) (.seq (.seq (.w4 93672320098576370 102397545869414098 114634478971718362 96618508468160730) (.w4 61152279140567314 61011537357113018 435373381123114678 337703556902749962)) (.seq (.w4 130823065498360994 179093249440814838 247631968075585274 420318661903199774) (.seq (.w4 166000497117271787 99439593343352838 207242490795596446 323919658170123190) (.w4 206678570259776862 365574965698432614 66781838840637890 179094275952938630)))))) (.seq (.seq (.seq (.seq (.w4 64537499414104154 132086490124323566 424227448129787654 133642178081426006) (.w4 48355656153246482 82830319453672514 206817731431041342 127728631685649378)) (.seq (.w4 198511247502282410 102253428284141338 206962489177081530 64531142799072138) (.w4 207381484555536474 303055945284392238 60033083714378802 376122971358561970))) (.seq (.seq (.w4 102253428250717978 157140975917663930 262549781063997178 127721240210644270) (.w4 247631968064047854 107321133497623159 157140975917664870 306745368201991930)) (.seq (.w4 310439272067696426 61865905200498893 60589389329533146 283804852653591610) (.w4 157140980097032822 64536155037439738 142780099731066414 71150442242743166)))) (.seq (.seq (.seq (.w4 62138717342866986 375700758887730230 248053721000773370 75230503421680526) (.w4 142780151423638822 94931143617911678 386406638141016702 121530388289623806)) (.seq (.w4 179094275952945442 60448600346007290 412962543443711730 397092036770464850) (.w4 21321735929004058 280384908661424730 418210910993450606 368102802890752602))) (.seq (.seq (.w4 426370545409009802 166000415154570114 206684316926018218 385978246326982406) (.w4 303090836630349986 99856316811782582 60448600294230918 132085132978490338)) (.seq (.w4 98455071062170882 130964254051731242 142784497755952874 206819561112671202) (.seq (.w4 247635180872208006 420325267361312286 48347405667577375 210057098809124930) (.w4 166571938222778698 319689192914627230 257344869101801866 75231478432342370))))))) (.seq (.seq (.seq (.seq (.seq (.w4 72833688374677498 60589767283771162 60730083894036150 179798543145705850) (.w4 357238645637059786 194853661900081598 29910678504276854 33425439150113610)) (.seq (.w4 11757767535564326 304485562546192802 208793326151993466 251014512746896530) (.w4 97186930387131354 157985804341413546 493515486338154 238765180048835826))) (.seq (.seq (.w4 187251780355431578 214139366522167650 420036116250335878 209913548215593631) (.w4 133632046962904494 31737942475998034 70309630581086022 364302907961059998)) (.seq (.w4 93664073519277630 187251780393834326 262694534518086846 143906377783379754) (.w4 50454838410417794 208793820276916230 74663275624471698 110269666871283150)))) (.seq (.seq (.seq (.w4 60872088359208650 214136909876758206 30619605923076742 132089578188767246) (.w4 209774713454271106 77627485028588154 132507440160515702 75226157056068270)) (.seq (.w4 209602730989394942 47784455485466214 130399693304703042 18367893673157422) (.w4 210200864350208950 66782886866789246 250727866450513302 129556552708856794))) (.seq (.seq (.w4 81709384287060214 72837837258295386 60027504514762426 86346036485523110) (.w4 96205079450816194 344457251453734230 133492366105709738 251007825529078006)) (.seq (.w4 243969795421569894 252135241498042746 258894471989628546 64536155211898054) (.seq (.w4 202736743649976674 304485562546193746 208789551093585738 72834598795025554) (.w4 60591283410110450 59885633189250742 261281009056943382 238908421498016138)))))) (.seq (.seq (.seq (.seq (.w4 400334194901490794 362340051993958230 208788052170184518 179801317766929554) (.w4 252842188736764538 7392688924956487 345726594514092198 196966025909575622)) (.seq (.w4 33426160722843478 210056648051723902 130396102692897010 82413071649149566) (.w4 199504239719027914 385980277958975866 301680004084468706 74663670761983254))) (.seq (.seq (.w4 81701060553149670 7953207894279850 261279153630414502 64537314678612430) (.w4 191899957171917194 319691391893967862 257346308247203434 258893887893212802)) (.seq (.w4 238908421517286594 417363233536323102 197214645311313586 33709555678120378) (.seq (.w4 270990710409987722 91274701524239710 166997848460436974 93108012980178486) (.w4 18089184697586078 22448451885901051 67343620514976270 105212609178834798))))) (.seq (.seq (.seq (.w4 166985474659649286 31742254600356566 129834312324023170 33426804926907218) (.w4 179943043088711946 18089184697587570 214136931399572854 71572716087483274)) (.seq (.w4 132376309156907082 345581634995162838 374016328689190210 71571470399252614) (.w4 25969861307861854 60307871362122386 14708607335335626 633514126016846))) (.seq (.seq (.w4 60731166198005774 212950977808046 261280978976703734 300694846065811798) (.w4 187823655386948282 311246446810173854 259316675880758890 258894471989631614)) (.seq (.w4 238908421517286594 248053811334556246 420325185759550074 259066562751962114) (.seq (.w4 145597151634861389 634029535563819 178104522044146614 238062987196699554) (.w4 181103225495296626 0 0 0))))))))
def a20 : List (Nat × Nat) := [(2839,2372493184733216220984550599358866547179530632536146411584),(2698,1544923140163442832282924124423036220584055055720351244292),(803,1059753145750410502326583640204),(671,10304090551881498557799450650484860),(830,3229266311920296270936236659160349240241707065169505388617195268725490105334058245890425432883204),(150,1014453568327027733696808645575144130366126759255129835318648234065936),(2951,52594250614441373136846878),(1694,61661636996954296085381150),(1452,8265006125217219158080),(1840,4766876340748947689169144928272414),(1034,4908897783790779152747981240344592),(1286,104501693330222641840653229504375507615318321421322725770591281199)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 43950807410480153 270568768443842586 18085787337825702 269025835918238050) (.w4 245101820179846386 132374923058158354 364732211562359514 60590536109918282)) (.seq (.w4 302939288495655906 257487088532135170 248202198151010246 262553487781727874) (.w4 262582938211519210 159810173334007481 148832168512128690 155447397376401438))) (.seq (.seq (.w4 394178064851606382 268599723575151385 159810628779707514 130394247210930310) (.w4 9360063080760146 12033508740501110 18086126611268454 214418238808465786)) (.seq (.w4 247351017156186554 238768439946320750 248202198168575130 98309166674022018) (.w4 252420590388185178 415392935710104186 60173249049505450 328695468743394994)))) (.seq (.seq (.seq (.w4 93664073519279626 75226156862479654 418068614138368042 238486964924521578) (.w4 252425512671975090 24287548481641667 76214952743731686 194992569955589170)) (.seq (.w4 130394066867914990 54114468391095914 112664313180783542 200060274776544250) (.w4 254109285829871107 93671671296100598 18366527896098686 30611196254557750))) (.seq (.seq (.w4 17242191363124946 115897336693588406 60448587422960722 265361893692735494) (.w4 300272633616860842 82403734594853654 310548128172148826 144753998085820830)) (.seq (.w4 130682611523986062 259175946966342858 252279517979285446 112664313068854278) (.seq (.w4 24287548433670779 405821192694202854 29626008094581782 212040402272746) (.w4 44262225847451662 243977638118360306 18375070566785086 159952787786766286)))))) (.seq (.seq (.seq (.seq (.w4 264802328362294130 364030383743896554 60168834755921986 60307879979452686) (.w4 375700758894020450 75226156845172490 129552296441614378 252279651023789250)) (.seq (.w4 238628325222067818 257768572100221570 381335515605179590 238487244019669902) (.w4 259356833973474994 32450649075033933 200065579111486090 48637019458054142))) (.seq (.seq (.w4 211464533861666314 400901754666028718 341365218404018346 265931595525724802) (.w4 179942055340737042 45954331371050950 131386869995601938 211424295502026610)) (.seq (.w4 399634507308272782 131387647537518462 300263437895540294 130683290087134202) (.seq (.w4 60448600306288914 238908421423701250 79770825069632618 412859875403179617) (.w4 79730645789125098 82403734599309166 72834774855390426 60589346400177378))))) (.seq (.seq (.seq (.w4 15411384234608182 301531909442313606 311240961996555966 300271405135240718) (.w4 211181444106750042 418069241246847994 259175985638349930 248202198151010246)) (.seq (.w4 204428479889215106 279618118858649118 361312765628321833 340484038271371582) (.w4 50596843221091334 159812286690166062 93105929672797298 116181075386894394))) (.seq (.seq (.w4 254946512115402086 159673224064470074 247353680043512026 255938413561846794) (.w4 257627830299466366 248198470138010782 100981117207518506 213289384092802247)) (.seq (.w4 44546797475659790 132372096908725458 278873165087575258 257489948982057606) (.seq (.w4 213013475260046490 180787133023985970 58627597671567034 331230654895429550) (.w4 52855647980036666 39899097276285526 238621689516328058 213008729445309358))))))) (.seq (.seq (.seq (.seq (.seq (.w4 128429475919110450 295482336174213654 93106346476503106 64530434258054078) (.w4 254390648925129526 213715393190239298 18092577851121286 103092239892288758)) (.seq (.w4 238910397016771886 60448600316255390 418065156839513190 381334463380266762) (.w4 238487244019669902 118539297091432106 58907317056768654 213014536153534166))) (.seq (.seq (.w4 284230836374151674 121952180096276406 60026568258948398 322084264268731638) (.w4 254250036104336402 257768000871141050 248053811334556246 204423497740786890)) (.seq (.w4 415391144413431594 279582298829303466 110130720397364023 262695719922900814) (.w4 45678542935728503 341360317751821546 124770284206102454 278319586768129750)))) (.seq (.seq (.seq (.w4 60448600347844866 180785110195442934 301393379556531266 100983221758659562) (.w4 381336086858767466 259316392296258446 238488206106363994 420325185759555178)) (.seq (.w4 109994857862568843 66641230164461226 145735965082986934 204429115573738794) (.w4 238909752937880462 418108720840781342 241577266750096509 384006267926682390))) (.seq (.seq (.w4 258050064216567322 239331394172951714 261990842701648734 168819210912865150) (.w4 417080869442524022 175293810758458514 420360520654459767 87188929256425853)) (.seq (.w4 130399195107366338 55391628480291822 497518326253174 348959961747488774) (.seq (.w4 424393988521668014 258189105183267470 392869731968428942 48918162776752806) (.w4 197923980618307198 389497538351539902 240873244544665066 60027156932003018)))))) (.seq (.seq (.seq (.seq (.w4 392309758494313298 258190226179270335 348925195237791378 317301118211264006) (.w4 214280705327169622 133632021211982654 282674554756474126 109145214599243286)) (.seq (.w4 131389975314630330 33856701426241098 263538985220778910 395554816576626367) (.w4 201467207447520959 258189460767610458 276906671426443922 323778581687643034))) (.seq (.seq (.w4 161789071021088447 14297128121471582 204143646025384170 370210347530131110) (.w4 317861834658090502 384855241394292062 18085177444467682 349393293869909470)) (.seq (.w4 287044173065289734 202598918302014094 131378555021235154 263398252031839958) (.seq (.w4 409910761786245798 178396915130738971 258184415197604474 33858664101125286) (.w4 23859014019645542 51018702452010370 239190733998457978 203443910185523850))))) (.seq (.seq (.seq (.w4 396075938918896606 185568045770147182 109153284722207002 60591498156771098) (.w4 261291239668394658 3601280987111102 132094642279100074 38071047580065471)) (.seq (.w4 38361628126414422 43278270201928338 203866461901757610 245136961602001722) (.w4 239183454184871881 297139507629333138 326729395698337390 258050064062555850))) (.seq (.seq (.w4 127719998907815550 258189460678615542 297172869749611154 348959635682433726) (.w4 392305858613685150 16396528603077430 4574116568963762 4996810066166414)) (.seq (.w4 223585585397770 3034615892616398 202598918302014094 349352969517601746) (.seq (.w4 331378092367359026 257909322474128750 396077815651572402 185568045770147182) (.w4 240490644309613234 0 0 0))))))))
def a21 : List (Nat × Nat) := [(1035,554659707074910152746429128720),(1133,675162257634276755154219869612000030883936),(2141,42374051288193131948009165423985696906),(2970,6420196608208175366174),(1226,1008916278297755678),(1245,1008895387576827934),(2986,783715402047291422),(2767,190084184040127266459767619414037142887299619932618757),(413,76169927613119892770750528),(2479,510092958486552806678298574912),(2790,34231758998254777507483545070958141457),(1271,5152242132286010781942484969406528),(1967,12756511440497956976679208528416589710556146789080831279759377),(1741,42207167547687001653842890683463229457),(1742,2698663782965038325278914440953357452477464593),(2111,815623140411471198152023656916047436805483665034887955375530763755534),(1911,190084184040127273771231522654744482008171433896960017),(1708,57449419496625923007014731121475289010205077100955746968977147161029504016398)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 396258117405055665 245102786438962654 408776066056399758 276949020012773478) (.w4 253400577302398685 129411786363047550 277751474161262018 410320853938670750)) (.seq (.w4 497630309328698 14151966873297722 424401380315563250 3594988781378190) (.w4 240881546550513362 60591034316687082 348962612080872282 23859018151956138))) (.seq (.seq (.w4 93953210905298939 161639159644886398 14290891766039442 20909488167789546) (.w4 44547450186694806 243976615883384078 239750131892561958 393016658440428178)) (.seq (.w4 258050064398489546 262132907195435002 60026662753077770 102670959198800722) (.w4 65093066298434338 131389975314630330 3596302941497022 258189460497469002)))) (.seq (.seq (.seq (.w4 68368898055936658 201473018412996553 323768677263677018 294179669667818882) (.w4 408914316501517386 358073760683686 124626866428388510 411309319379160790)) (.seq (.w4 384009540792031886 156294429173292290 48496040247919270 411309319187016314) (.w4 258050055670409890 1196545901374811 492604833072254 35536767754503418))) (.seq (.seq (.w4 408495175093394198 239331394172944470 257902175799541862 427605547292105894) (.w4 2042237879127706 220763812070470 203307278771093514 331376542011690006)) (.seq (.w4 133634048503516638 329408643659925162 178389531999939234 23857197097493482) (.seq (.w4 409898044737266674 392413495792053930 411309319093161446 185711089849281882) (.w4 323768784715059442 420325018068790626 71859001561614331 408776066146306918)))))) (.seq (.seq (.seq (.seq (.w4 131520322203786942 109148182324912930 60591566924484070 261280231667215786) (.w4 239324191489599182 156576651458714794 102675438975915626 102711632856163314)) (.seq (.w4 5707313605051645 258189461779847838 202557803716091046 23856376705915706) (.w4 245667935359277758 113649040727319538 4575147529801190 215051164649802))) (.seq (.seq (.w4 287046586636372310 60450760983774906 239331394172944470 178531686827502242) (.w4 263679722588016986 151235111438221990 44269312626331286 360077016428643438)) (.seq (.w4 257908742635848770 130537783951858854 392458634710420638 5137057947262166) (.seq (.w4 124352233218572346 119980558114956502 384004081788324814 39904521965214978) (.w4 132082861201628330 775290298535634 243972445457685202 239195080518343846))))) (.seq (.seq (.seq (.w4 152635473495005834 411485262788891802 245247630177938429 408784544143320050) (.w4 125197530217225019 346152861494873814 8234704391049826 106335936334071482)) (.seq (.w4 35536767718327990 349391803759274658 3027026400450506 203019498697333394) (.w4 243833920023761250 276904141637753658 409907815798603878 40469399397707106))) (.seq (.seq (.w4 384003605046951958 239049923468008214 257909322474134162 142078697245577166) (.w4 408781915632766914 322222437673242571 19073355181008390 504574918066834)) (.seq (.w4 423691568174138718 258189105216040734 133631871201253322 43146509264684662) (.seq (.w4 128716422789399490 131387780610068066 262127603213605566 85193252468235582) (.w4 132788511122983030 142639147583082106 494301393658974 327611024025781490))))))) (.seq (.seq (.seq (.seq (.seq (.w4 91551890222819525 132091966333460570 132830339865710178 204000366213141557) (.w4 108442312965555590 132786836294667934 105068895265299130 165441854750000202)) (.seq (.w4 383721193658328890 410746313285770866 239187375231149758 13588471417740470) (.w4 19070090780672658 202604566002860046 401282701934797302 161778488407297510))) (.seq (.seq (.w4 202598918302144458 263538985261534818 113654426538582818 161790243732786662) (.w4 107878830399761214 60589320624737310 245668815859157842 85818714676465302)) (.seq (.w4 201473018412996553 43148969293747802 132375597253592002 342488756100730362) (.w4 24429948030364814 492742525914726 239196313133319410 305896884461050514)))) (.seq (.seq (.seq (.w4 132092782417227162 58195984702286991 125189837863594910 368528558903201494) (.w4 393013394267901046 258195422932047818 116191043925253286 85782619566311098)) (.seq (.w4 348962611916515826 132092013622534646 268881699960750182 197952326179162666) (.w4 133211951894298858 310826686859124694 329828970631865162 58055281258470034))) (.seq (.seq (.w4 239187371120590858 305369196352051850 193726391866951129 165446158575146662) (.w4 104219535481184958 182049982249242266 237504980845663902 24418690937061898)) (.seq (.w4 281134877700460134 260864891336599598 178948749667802286 349524170233675878) (.seq (.w4 40743861731533982 23019338932094430 131388562175493746 178531686806788750) (.w4 263539092475285162 409762245398207806 371067129185373662 116186942167264934)))))) (.seq (.seq (.seq (.seq (.w4 90426711808478238 60450760657013010 323771361765960354 142223682411113826) (.w4 263403036758576810 238058128738065730 239054712478308978 27241600063866222)) (.seq (.w4 237494896011182278 257905375179375218 237643999035497642 14284990631052334) (.w4 15657182185200802 12884727962209878 126318095632236670 27233449196071826))) (.seq (.seq (.w4 23011732598883930 352064924221898 124628490118702798 48907598154501846) (.w4 331371877484921794 384012289470826154 420312618614729614 258050227456515390)) (.seq (.w4 97040633900276906 147290687243226358 12882254047153638 21747981412794726) (.seq (.w4 1619638610896114 9078927356526978 151228974847688766 35267421954055026) (.w4 3592733823009990 258190797455826250 178631721963952786 408503112016006630))))) (.seq (.seq (.seq (.w4 44691598019468546 21751314299813906 420312618717485710 21779347754130594) (.w4 5141962777240757 363167424906310 125196121378859922 329408643659925162)) (.seq (.w4 178389531999939234 247781170881167978 85779609054946290 409901965794156222) (.w4 410050764121288362 52707072042642823 204004901441316230 342910745402349226))) (.seq (.seq (.w4 203723070118890614 24418690937061898 260724162456922810 108166077973208310) (.w4 329828970515336918 212719030704786 331507164579831774 239190656628100758)) (.seq (.w4 108198178349715114 317865103128199529 399348839384059466 305338560304841398) (.seq (.w4 323772826137988098 263403036758573158 349526322011643202 23010989738370206) (.w4 131388562175493090 204322948239397842 0 0))))))))
def a22 : List (Nat × Nat) := [(485,62267206846521171778207788),(2902,3870609081591354713949605959955456027052382368451520950769037332647975334164524556302),(319,344181789218260287740849561614),(1967,21468314412559040857619352021985474209281368129553),(1010,4178681515922689277644000178208784),(943,22197683213954038295027038599447611163311546264904775137353735),(1430,62267206882560963913515072),(609,11802330662679876115533172562734206569926524639234644802527249),(885,10345730398049822105587518889875581767952051042133216204038158),(193,226009356612461261611620779397973949207258612575092747),(2985,175868431667683664201364315346761839460374293363884096),(2913,4766876349816924489056632381161536),(2169,29781285022366245636013521340243095217223690731526),(1451,59685558175074203132240637163496438925133560128669329907859682670204268761419568841752593)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 4545019341248173 204293205390984266 349521558774939790 90426711850552550) (.w4 60597554260150546 384009540625698454 156294429173292290 420175703530742770)) (.seq (.w4 142223682411113862 408784862229630634 24430132775784795 396109464525934294) (.w4 48914156561308834 268881765462354939 197811584395840862 12881399350493418))) (.seq (.seq (.w4 331799295349293438 33848687020807118 331371877467753078 384004081788323514) (.w4 132086060934438146 392348812661948518 417498504428071545 329400100903521502)) (.seq (.w4 257909008824085154 21603596466101414 241577210882892762 37928914210717826) (.w4 44824905074278786 243968502669051122 38353841198274510 128711736915466894)))) (.seq (.seq (.seq (.w4 258050055430409898 70873820608306346 286052928848595134 330669964043162202) (.w4 24419128948359298 364584746156686 331792165787477710 131380277239686346)) (.seq (.w4 261290866256709302 392308624437219670 420175703672954026 323769210125884290) (.w4 420325018068790626 85818714483924670 316452320760890405 239334765532622250))) (.seq (.seq (.w4 60590819724565266 133640949358757558 51168679495929498 5699879016662046) (.w4 35540147856539794 205128933012342078 109145468037443162 2183275856987834)) (.seq (.w4 214283492815612578 245102215311197250 203864413159102090 276903626346535698) (.seq (.w4 409910409699852390 409937150335332010 162774332380353961 212168234238941062) (.w4 317301109430856083 3597174710151570 214280675456262646 23860739480066706)))))) (.seq (.seq (.seq (.seq (.w4 126597238742385334 308436674814485774 60027869631154106 56366070613345978) (.w4 496594951408466 131379805134203378 262127500178829086 305900428051160382)) (.seq (.w4 35123540340025747 57352306769330838 126735734103672158 343050937333386966) (.w4 60590819584582206 131379762139040602 262133452753935046 209488784601980222))) (.seq (.seq (.w4 298021525404943995 126740484187948354 343050937333386966 60590819584582206) (.w4 262133452985928538 305900428051160382 17953518454544194 373026914242203258)) (.seq (.w4 104218268404353042 266912548798663706 402020503109435794 263538985171223638) (.w4 33859901096394854 39196019724321446 381611145233860571 133634095909115710)))) (.seq (.seq (.seq (.w4 243944898614464182 40041170724264598 258613576632565770 359488624402046130) (.w4 44551654959678998 288590163657164422 261147946634915598 34975037550822006)) (.seq (.w4 239756428209095310 48353220906785434 34693330658068442 58344899480846922) (.w4 209493461607449254 3598686645201298 291936163340163910 305896828924928966))) (.seq (.seq (.w4 242709214196835323 51308776734133886 361774692628370542 212166735164277834) (.w4 14294744428386202 129561392896482930 162946130934832266 43137927938645973)) (.seq (.w4 80719424470975426 92258395162346166 333763031824008958 64822466396752906) (.seq (.w4 65094633924665918 96618186380610554 19071778711472402 56366070655680662) (.w4 131522303256756610 257070043026227214 424400435345556722 132086060791966730))))))) (.seq (.seq (.seq (.seq (.seq (.w4 263538955157183770 305896828851912806 3285167944830562 4715137724517938) (.w4 410746257484229794 162940023296426082 128423857929650449 44552166311788558)) (.seq (.w4 243977921741659370 276620210062959282 13441132397659762 239746743366254602) (.w4 324195343818496666 211258855589214 3596844038693250 129558193261452102))) (.seq (.seq (.w4 22207731878406546 102108383092484593 116041608995604162 24424330226642626) (.w4 323778019119268470 245665328495791786 222579119032019347 223427564052486318)) (.seq (.w4 224694244427503834 226805362559752446 228775751823071546 230464657519876474) (.w4 231311977259008546 232435063963190534 232295116749740510 230323941507668410)))) (.seq (.seq (.seq (.w4 228635044401322374 226523917649516882 224553528386197782 223286852363950306) (.w4 234792095835297978 59322528650431742 235531378933832238 234968411771181602)) (.seq (.w4 220438229150014874 219909075301374086 219346142527297686 219065019737512106) (.w4 233987565785651694 268041682738158626 263679692506081514 232154336329669046))) (.seq (.seq (.w4 423099774405778614 234265248282773462 133358955979938318 12456519826474510) (.w4 277746105552146046 420325031279405722 247775505935571966 257201833956680182)) (.seq (.w4 262130931701062838 60591034316689050 101966142226107226 377812912135276682) (.seq (.w4 228529993883913878 130393667482363481 181482694240049914 188238192688039346) (.w4 188382769910720934 4717912389917370 317293846618509798 14286094379456862)))))) (.seq (.seq (.seq (.seq (.w4 252139579404648850 247775643463785102 358383048006342 13594192237102318) (.w4 5279204170597954 494404473914522 44824913701569778 424395246902904074)) (.seq (.w4 118715647052810938 108442252814649002 125475513440341022 218783106851744146) (.w4 217657172406376506 217094205272561702 64816217101637650 377812907840046906))) (.seq (.seq (.w4 323770623157669526 420312618614725922 214983091406182398 215265292268935126) (.w4 245663906862017946 187926400621811778 129690340718487786 420323935850534978)) (.seq (.w4 102247634381778306 132094238309165554 291368454506882034 305896828894782406) (.seq (.w4 161498937392142311 161498422207877615 133358955817536166 12456519826474510) (.w4 215261972052640698 3597174969139606 214276900180007750 131531288355740306))))) (.seq (.seq (.seq (.w4 19070090754982274 44543430147900570 129552889142783774 33293316259809474) (.w4 129690341045245498 131666588676456990 96619045374069770 495701515634362)) (.seq (.w4 131379805134334450 239336204708812746 262127603190140490 305900428051160382) (.w4 409910762103442926 199356806239000643 22025560840015410 5278860597331030))) (.seq (.seq (.w4 211121286219126 244109695406899698 257205652305025830 410751694995390566) (.w4 39054795842229334 17521832337540194 214280048261408046 3596165603852774)) (.seq (.w4 327400803405606298 257198281822116502 236661127082481054 39055088962179586) (.seq (.w4 211258740386978 253403437995598210 268037078766787622 69596666167371814) (.w4 60026439367199974 377812907878581946 58044258 0))))))))
def a23 : List (Nat × Nat) := [(2912,319902813621745122337629631146887335182400),(414,856070876659296458022833215020015887454592628684675986920351149056014),(249,5585773388789521402580772014944041035269943191579277323677560343880405571775739846701),(2711,10160462606050697349955823104502590408260304219732697346652015955261366306),(2303,172882386186951430194152478798374068404231),(2302,3367818189082214271734801710431989864297914375),(1157,386136041696854075405356704656454063773951955329753102),(2660,856074991374821487026638483291948999465758864960107908066090640728081),(1894,265176779032241586672700736772541039410415481389120),(1529,27589166604961498888091183374747446278152293441543),(1147,510089633719395083351981735960),(1552,792041003324813688508763387189542294770800303138082632845651255615505),(442,195133011159403596292835733550446043401593296628638625971054963136931933741428325905804535272668942736423574072726567392459057672681711919546376)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 132092013513606889 3596814164892954 133502042851973958 374438463754145262) (.w4 166425260709807851 212947000426898 119986854509480986 62280348041546702)) (.seq (.w4 263538955157180074 374435917017586502 19633010944149227 56506120921613734) (.w4 375142159734998558 361771656212186002 187118052071641602 244116627695672102))) (.seq (.seq (.w4 70592762383144766 129408668336720474 252141396130998110 90427850089504026) (.w4 117166083012363962 377812899249589550 2753560669297478 299424085282587026)) (.seq (.w4 109147632498449182 245668815859156666 79026254031657759 345442710025439431) (.w4 199357064190298658 91310942557504434 132092013621225401 19605150467301878)))) (.seq (.seq (.seq (.w4 209352956059911058 166427030027839530 5569101569786262 23432802549301838) (.w4 260864903998931598 214280048229162534 3592837004466974 101966142181807302)) (.seq (.w4 244292592579717618 291397281041555085 23151637076574570 243969795421569410) (.w4 258472289604278934 247776347746016394 10529462484933446 194711760426041901))) (.seq (.seq (.w4 162203161859528510 236931993303716474 10491482274470470 301811550225105482) (.w4 108442252804692766 90427167093753786 101966159352761018 128717457941138266)) (.seq (.w4 263398208956605426 305900427809070402 132510055794281966 2745371299319479) (.seq (.w4 104080451632562578 309520098590002066 14144201361007662 128425137975137826) (.w4 103656336398296198 109001191229817166 106330834160656770 62280382431300354)))))) (.seq (.seq (.seq (.seq (.w4 262413085192819910 125476806208986434 218507460155353490 79062129573005035) (.w4 36522639061746829 291678455366328083 9219944277935026 105066923894707746)) (.seq (.w4 183138701630311982 127868162242716402 633484070289546 8374312213479814) (.w4 244113217419027726 128712278191971110 245657395568911346 78887316123099638))) (.seq (.seq (.w4 281265121615125182 23010590117528726 33284697366397554 105062946876364322) (.w4 261146370487684654 5138634175448079 8374312505647646 214281113194402426)) (.seq (.w4 3592837004466982 29204730942295706 49470741153915210 209353098004857778) (.seq (.w4 62983232305692766 129552755717246534 55943304095796890 199326669709187634) (.w4 328555585844752046 333759385607668074 13581874368156282 243980146333777934))))) (.seq (.seq (.seq (.w4 258612911116589718 247772276236557490 421163309902921830 244540596574948582) (.w4 102247634349656586 262131069228755442 26219743761075882 59040941932348226)) (.seq (.w4 31466276894480186 199360594650137522 79035139937474366 162207907461794730) (.w4 14292631415100026 236938874051297682 242004650618985034 211258728711734))) (.seq (.seq (.w4 131666296463106434 117167581961727682 90427167123638202 101966159352760594) (.w4 426797963399727962 132089827556920906 263538508480584986 125476806208979046)) (.seq (.w4 127869200585173394 251432601803227538 243940925843639186 40041170528968566) (.seq (.w4 13443863964620606 132365121786416222 325322549331827894 14154208636380230) (.w4 128425137975137826 64817286442984582 62138764456167230 60869116237124118))))))) (.seq (.seq (.seq (.seq (.seq (.w4 109004519773505202 106330834160656770 78886985150434050 132086060627070562) (.w4 3596848523713854 374435917017586502 62318191287807658 102108383092484593)) (.seq (.w4 116041608995604162 23861380329449898 125474138863502006 409907815798614418) (.w4 374474769252293950 210620074478870393 343050937262870034 263398208953453550))) (.seq (.seq (.w4 32159114482916674 361773893762485934 199642228383354014 53692602733527550) (.w4 131384172891013382 271412871397151959 187673988596564538 236938783731550406)) (.seq (.w4 236970575104121490 262128659787359501 377812907840048358 9219944055477463) (.w4 236944414531851818 343053355302848710 401172642214386902 410742469328578370)))) (.seq (.seq (.seq (.w4 43002653910572194 426790447307364934 107878615655714378 69597808341880038) (.w4 131389975314368170 20900223771683818 243969795421570202 305900810257373854)) (.seq (.w4 210579733016288422 343050937183964690 263398208953453550 69288498939632962) (.w4 14288765787113934 33284697328386406 187397564583974442 23865473375874130))) (.seq (.seq (.w4 13582432614941358 96619616603539386 44545264103784462 377817232910912338) (.w4 240873523655547550 395555211724525206 128715860101766314 263824931137332210)) (.seq (.w4 245670112847404354 5846560013918710 2893281107314806 187960522786145442) (.seq (.w4 23866250803745298 76916995221291694 60877332565657770 12033216372082346) (.w4 495701597948766 424397905528957426 262413098077727754 305900427809070406)))))) (.seq (.seq (.seq (.seq (.w4 48353254362688922 211259078288454 128711783945281850 326699847423950950) (.w4 211259078288382 305893040857227650 131670694481397899 209347420096373794)) (.seq (.w4 402027671405667598 263398208953456434 60591034334122618 245667166848355162) (.w4 120130516770794659 199360658796910398 33575539947802206 357838140292924338))) (.seq (.seq (.w4 132086060809920870 187110574528076478 362756882072961614 194713955211215802) (.w4 209353098004729438 418209407693030286 214280722633008162 11892951564758930)) (.seq (.w4 352417120322526 4855595824381958 3592836954128462 241166221443796526) (.seq (.w4 32305194593648878 49615971443083610 89730970017399738 199364485669784090) (.w4 23296119559366578 211684166271130 13722310989381650 41873420739740030))))) (.seq (.seq (.seq (.w4 128714618810868474 305896828626476314 102247634375215626 8381377724099058) (.w4 257205604847784570 267193014417919535 300836309295500978 81702044036173386)) (.seq (.w4 129587682508606926 196824961952982613 33285440460756514 121530117702880894) (.w4 119277841131972610 252142130461871822 122373567839673218 101966142226107854))) (.seq (.seq (.w4 3589061878028990 76919430447564994 60590248376474942 245667166848355162) (.w4 402055751972098682 11896026592780829 355483791723646 326732011333556030)) (.seq (.w4 8373964683417546 122374005712289894 323778121896363706 166424427374910278) (.seq (.w4 132090170972768358 242146225328655767 326729924215381066 301811550225105122) (.w4 262127603190140310 122413927365811074 0 0))))))))
def a24 : List (Nat × Nat) := [(74,1483618828886597116898137426671355358871203767103147589639),(561,133595711965346143531147403),(1988,86071934594454797265654251172107862026),(941,12203146986110425083461858288897619865465770620901048069678924596758437895),(2437,108568280995451130961878525144676732232182267874703721358729254858154507100191),(2660,11802330662679876215886524128758047443193201767472344835940369),(2818,862817858176752595669480324727321518447874514844743710825319384735761),(3015,1275140313750885615326936053500609010055424358146745016337),(546,1275140313750885628939061497835513121010973534830148689937),(869,1960998543035103801955900102784425566838104765266089247447299870989444187446342760877889190764552)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 128857705736244629 208893352709788162 122375203960072426 377812907840048358) (.w4 122408752155665394 319122583674236405 43841400553013618 243934925775241602)) (.seq (.w4 40181912507587222 241716874873569651 353005036028766390 209488075785962710) (.w4 13585095445520754 258605532137850078 39205606286236850 301811550225104998))) (.seq (.seq (.w4 369621023529307798 76211757378112054 23861380325774534 301252551659684526) (.w4 258464627150755230 40753718658145418 211258711278682 166425814576603522)) (.seq (.w4 132092013763170818 410751694879792446 75648712901725774 197105517558279179) (.w4 337840557814386298 13581535234294126 8373895589726906 166704914355259066)))) (.seq (.seq (.seq (.w4 243971556528558602 239331415776898130 131379757612991150 395555211566847946) (.w4 75658505596640426 374436019882756202 128711930251259290 3601315168330738)) (.seq (.w4 423410259732967082 43137219194455358 125471338635268514 151651943222415062) (.w4 129412104518938371 410328623438434622 257201833976209586 44543430142788242))) (.seq (.seq (.w4 132086760889588502 127862823772521851 38642123561701630 44543430101763450) (.w4 132089969230158614 287281904706329230 372322479541128826 50137875183767806)) (.seq (.w4 158823434621495842 260864891097919170 300122760523088130 108447647244560074) (.seq (.w4 128711792566152962 263538985220771498 151651943222673510 323779273251033518) (.w4 159397186521564319 49368301984747026 47647854054670901 372360880939794946)))))) (.seq (.seq (.seq (.seq (.w4 130535036601307453 237786580402642902 38633881549347426 372333878219575714) (.w4 108300806684216990 13441132397659514 351910312084506 287044224621543430)) (.seq (.w4 107878830358602910 72692860587281438 69737557987493562 147435582259925422) (.w4 415534974414426326 263398260496212978 239049927566761282 45248709932194446))) (.seq (.seq (.w4 51306753995123878 33858410639598410 212168234261227562 361808197731947026) (.w4 392588665025140633 48353859880059978 276207034163987394 58065254195994414)) (.seq (.w4 2182816243451358 331517816077484042 239049927566761950 386508899383974542) (.seq (.w4 180501324257887582 126597388979083890 371063014740528854 109144046427512226) (.w4 60448578813626026 250164895000632578 262413085192815642 36986070070664514))))) (.seq (.seq (.seq (.w4 126739221788168845 372188433517055470 60597554094483146 261290866006232726) (.w4 14285982635463210 263394240585335186 167449730608078114 243968588589237481)) (.seq (.w4 239191197868564082 270008820893789079 43148197456715290 260857044219790826) (.w4 4691679709699322 72692860611537322 109004519829472962 107878830358563867))) (.seq (.seq (.w4 64002595559376666 269170988591426029 99293701882191726 73255819102716038) (.w4 267474558107323074 349664822072387818 113653568712547658 118434180745432491)) (.seq (.w4 159114315653776170 123074966167166578 60589831714573622 263393536010159898) (.seq (.w4 423409861391490370 398362324848673786 2188730591027538 3593915182290894) (.w4 151657706994211474 423453799048351402 38633881868502417 260864891487850914))))))) (.seq (.seq (.seq (.seq (.seq (.w4 159251767595573586 392593767151906694 132082242499055830 423453799048354450) (.w4 345449577663508213 92262063044632034 111537743125875830 60880326298766086)) (.seq (.w4 78463505603823274 116322491278886686 368524074746449118 349667136766684198) (.w4 274227135647777866 287034113947796042 214413630475666810 151657706994215830))) (.seq (.seq (.w4 132092013513616930 262413085313932618 239324208715472194 305307860865979030) (.w4 13441132397666102 331517816108810250 239049927731124110 276589210126719630)) (.seq (.w4 238062969848791690 38632580443865230 133639988445778350 266919970597054558) (.w4 72834981033872222 60730075264648898 104224083790202534 128295284011896470)))) (.seq (.seq (.seq (.w4 132092013513475098 263538955142634814 128603989071036518 281123551796593301) (.w4 128705466080756078 132223860567344331 113656974626853118 109291281955596715)) (.seq (.w4 116321374575856578 263394279288016098 133387822345297218 347139634376147609) (.w4 267614930765130155 108300712177248258 108864169153727142 96336754323033022))) (.seq (.seq (.w4 89722899808979210 153054864086994262 129408681052803390 43140904580877806) (.w4 241154959788024146 247776386403867646 8240695991541058 415532062521757826)) (.seq (.w4 81464648528372722 33848360358580657 414124038778585602 11474952521064246) (.seq (.w4 240310440631271746 23010719200647846 4996539496857982 287044224296353802) (.w4 349381066359900426 415532062334856086 3592837081402954 167414541918214802)))))) (.seq (.seq (.seq (.seq (.w4 420325018294226502 326299933328051783 38639740073354954 33848841630688315) (.w4 159254426177573898 266912724854181394 329820148705594398 128571330039323906)) (.seq (.w4 263402718672261782 420312618740292898 44372603363990342 291685889954743870) (.w4 56233630194834614 2181991805690058 9227207006691666 308437641225765810))) (.seq (.seq (.w4 107597144990748318 116322491266565826 397665019810221278 151649490716003858) (.w4 128711792649776674 263398208956605426 239049927566761282 69458448416479886)) (.seq (.w4 33284688738451862 131669333126222142 60872247317957642 13443387288127146) (.seq (.w4 354805208780010 331511021809379562 151649490716006350 128717114221992818) (.w4 263538985220775242 239190656684720230 282639019271333022 167136807732448926))))) (.seq (.seq (.seq (.w4 40570762528620950 261007986568004406 104225428299259122 34975037712041394) (.w4 40744888055038334 267471603062081654 212022059414267086 211885784300721374)) (.seq (.w4 125471334309894030 77065133164138198 61153769502345386 59885663219943082) (.w4 96905395280348854 24137207258490014 323771700945814198 263398260754943658))) (.seq (.seq (.w4 3596852819729698 239190656690630314 47217618499572375 32871925457420614) (.w4 4574125138182482 115910174498161738 120122184436876970 155308489263876634)) (.seq (.w4 375280461939016194 214414879950180786 3592837145502034 247494232922069650) (.seq (.w4 41728920850600150 18367153876078722 12885325168318414 211512135196258) (.w4 33296560284041550 421732268539580714 405853589900037154 0))))))))
def a25 : List (Nat × Nat) := [(389,65157175820577749102625315956666473987586760972467319060205968263730270807790843125145604),(92,157769025794795554711715874),(53,468275062946227768018313387516060577726472),(1745,1440714192221664577134585464896669494943595168874214318097),(33,11375412581624603064913248584752637552153949640643952332734154593978662923),(350,192330786110578953341869795752764900972633660437176331),(2570,415602839248569187020864412801253799127405317945545096658748166215197286243182272264406237190),(2789,23928416381289863924265628018694799367),(2830,8738718782778802014510787645414194002477346366029928555749388),(1131,104501592688135068834241435490361965498118922872820345255061872654),(306,236857630960719764882107041036902194069515),(2666,1538906604573483868327142715637257519428124683),(2318,14799309905873201906313679621965001188705464074246),(2072,18943649122969459237367864812972007431),(1189,96684692788673545960542405662785924592736266084615905063561715729),(296,3567035567435784710988207898340346699421914003244419118662303271984595956903478288401),(2883,93254753355936977270670932001771213737165030835372020395937755364460559185264852947584608749991194475615254146710908265872588804)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 116322036003843341 397665019824376518 23859851472474366 41732623132459694) (.seq (.w4 415531972004741358 323770519933619862 241196165893783654 397664981155514897) (.w4 82969613578473082 33847917863309730 38643111544426110 414128639006022318))) (.seq (.w4 239324208474172586 8233231256853366 18376139283468418 64115166960750910) (.seq (.w4 397657198674774298 24418682374525182 258753833437826662 23011646913585842) (.w4 351996203172222 287044224303824902 151649142819592142 239049927566757450)))) (.seq (.seq (.w4 151683859208936078 287879565378130585 167587092302733798 347130047984899309) (.seq (.w4 159257320919736118 123326085123613854 133501643240966790 93240989152874195) (.w4 130394273137628382 212021277473451190 106337736048841358 4581302064189870))) (.seq (.w4 11751990468477922 211116971982990 3597565847611082 128852470108854930) (.seq (.w4 255653678731429990 23053806289750130 12737457849303433 5524336306103230) (.w4 22307031512581350 123361904077374538 33852874344042194 260583403243769470))))) (.seq (.seq (.seq (.w4 238062454748545106 3589508402060042 132092198147788366 263538985047497826) (.seq (.w4 130396717132579471 11470459833224858 195132886239880162 2885369837846534) (.w4 167133930274629322 183738527144415762 24418690838768678 255660743666896486))) (.seq (.w4 124343952593062750 97041257839135974 60589320597472962 59885663220074190) (.seq (.w4 151652617667282614 75789446248866974 239329207931832434 132089827556929194) (.w4 247776386526555522 245665332790893858 330391783284055039 260724162438301150)))) (.seq (.seq (.w4 386407781982732294 33848111428207966 126740501517637426 3592884141362702) (.seq (.w4 43526932838027654 10635574156791454 128717148620260438 212302385578086) (.w4 43840142306910682 258472289379090446 24430089854295223 40743731626741350))) (.seq (.seq (.w4 258614439899758818 257064858868718770 8243414796639371 211117253919058) (.w4 5176030449303698 241543247424072741 34980573743481970 22842555097751890)) (.seq (.w4 243132590665303662 58478086667935543 351871692899858 50454799757811990) (.w4 219050017103862 281134985274793146 128705466085616406 90992495352053994)))))) (.seq (.seq (.seq (.seq (.w4 253968118592251450 123362492398501926 358954947663429638 8237174122028854) (.seq (.w4 367226712315990650 199358631716784730 20630332103534454 239475112146043214) (.w4 131526847463631646 106337736217925438 82971125309445954 349380847062029398))) (.seq (.w4 379921006893662346 162205034169179274 255653579710597222 102397618944417186) (.seq (.w4 97041257839136206 61295185587144386 261290866006230718 128712127681860594) (.w4 263402718672266226 420312618740292898 126739001607035718 70019019069296110)))) (.seq (.seq (.w4 263824505950112454 396007652199963970 147145530255682933 263815190093694902) (.seq (.w4 247212946931260738 131523218024073747 109708434949217730 263402293431962310) (.w4 214413630117059906 90259999612541586 69466863387479442 160375116204673626))) (.seq (.w4 247072703379745782 247385248134404982 69466030209828801 148975186373708378) (.seq (.w4 14288783046021238 21462606680621458 18088806715557230 1206424221712906) (.w4 1619638644441238 9085013366210574 247211941898944574 42996378968857454))))) (.seq (.seq (.seq (.w4 263398260496207510 258042294666730818 38358265096641706 48485557408403095) (.seq (.w4 24418987338138979 126735588236526190 238198909861826030 634682576935534) (.w4 257908742638077050 123322301374732942 130534108649032654 321937144322524526))) (.seq (.w4 23292219714775674 40321309782776598 239191232210082514 33848033099488422) (.seq (.w4 238064730830345250 131520168573311599 106337736217924638 76214763756132974) (.w4 161079052866224210 24148662091846566 360088539946484406 255653579710597222)))) (.seq (.seq (.w4 124343922489367970 78042259506661066 384004068837361350 236375155382230274) (.seq (.w4 23293417986136854 40180572253257882 38354975153783930 132089436635994766) (.w4 262412608573742410 257901557178375490 57323222564412582 48907902884457050))) (.seq (.seq (.w4 158545614765228994 133634074274237970 151543714158943398 109145214412065801) (.w4 109185149163216154 243968588589237481 108410368179512630 60872247317957614)) (.seq (.w4 262127109075699370 158091427440565566 322930209393422018 152911699857966138) (.w4 9078670028767598 199727054 0 0)))))))
def a26 : List (Nat × Nat) := [(1190,134122984987618488432565535052074522847325062429122619775710748678),(948,6244902874157561692704571603712177638850445473),(90,28912615608343737208051770750228676622),(899,12907100568107931941118642272187019226262711160777594827431953),(1826,385392714519277400066330189498516447650812094091854940343906735437124620821602311),(36,24938678259680069704370678073932306063101207363596),(589,169259060564491847817568418),(1838,2312457168935548130407030674702342),(1997,130216508656091291008563007702248652536365195108376580),(343,254659339077099921619264854606263080486995705198437531042632062531197556972490717964313608196),(2300,1440714192221664577134585464896661938493058725995035877393),(914,9482639869915606007920),(344,9372026914383218466851),(1834,99564828048594148574794135243921478836456467242709983784268455953),(1076,23477879161164944833430701781002955011711329099793),(775,745941488738851407458910902989826315518046),(1703,2312457168933998369692365990510597),(1872,676523885886979960912382483073745600381022),(1523,78813557947915701342241907448261606739775359225879943367535902002289460668790801810962319902665842324177231594700804)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 39).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 26 then (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x27dc4fb49f613eb27d44fa49f40c7517be2f145d78b73151c2a285420a7d14e429bc5350a63146228ac51109d9137226c84d5899c133625a84a78860105620a840a880c0fac1f503c107790e501ad834b06940c6618bc2fb85f60bea17d02f9857b0aee150029f053c0a7411441e682d7026c04cc02e8024 else (if page < 2 then 0x285e50b8a16942c285650a8a149428284e5098a12942428465088a10941f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef else 0x28de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430)) else (if page < 4 then 0x295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a389470 else (if page < 5 then 0x29e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1 else 0x2a6454c4a98152f2a5c54b4a96152b2a5454a4a9415262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f2))) else (if page < 9 then (if page < 7 then 0x2ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a1533 else (if page < 8 then 0x2b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba1573 else 0x2bf857ecafd15f92bf057dcafa15f32be457c0af795ee2bda57acaf515e92bd05798af295e22bc2577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b4)) else (if page < 11 then (if page < 10 then 0x2c865908b2096402c7e58f8b1e963c2c7658e8b1c96372c6c58d4b1a16332c6458c4b18162e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0916112c20583cb07160c2c165828b0496082c0e5818b0296042c065804b0015fe else 0x2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3c96772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb2595cb2b16552ca8594cb2916512c9e5938b26964c2c965928b2496482c8e5918b229644) else (if page < 12 then 0x2da05b3cb6716cd2d985b2cb6496c82d8e5b18b6296c42d865b08b6096c02d7c5af4b5d96ba2d725adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4a96942d265a40b47968e2d1a5a30b45968a else 0x2e305c5cb8b17152e285c4cb8917112e205c3cb87170c2e165c28b8497082e0e5c18b8297042e065bfcb7f16fd2df85becb7d16f92df05bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b94b7216e22dc25b80b6f96de2dba5b70b6d96d92db05b5cb6b16d52da85b4cb6916d1)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x2eca5d90bb197612ec05d7cbaf175d2eb85d6cbac97582eae5d58baa97542ea65d48ba8974e2e9a5d2cba517492e8e5d18ba217412e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585ca8b9417272e4c5c94b9197222e425c80b8f971e2e385c6cb8d1719 else (if page < 15 then 0x2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978a2f125e1cbc317852f085e0cbc117812f005dfcbbe977c2ef65de8bbc97772eec5dd4bba17732ee45dc4bb8176f2edc5db0bb5976a2ed25da0bb39766 else 0x2fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc65f88bf097e02fbe5f70bed97da2fb25f60beb97d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f8c5f14be217c32f845f04be017be2f7a5ef0bdd97ba2f705edcbdb17b52f665ec8bd897b02f5e5eb8bd697ac)) else (if page < 17 then 0x306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f7 else (if page < 18 then 0x30f261e0c3b987630ea61d0c39987130e061bcc36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c30966128c249848308e6118c22984430866108c209840307e60f4c1e183b307460e4c1c1837 else 0x31846304c6018bd317862ecc5d18b9317062dcc5b18b5316862ccc5898b0315e62b8c5698ac315662a4c5418a7314c6294c5218a331446284c50189f313c6270c4d9898312e6258c4a989431266248c489890311e6238c46988c31166224c439886310a6210c41988231026200c3f987e30fa61f0c3d987a))) else (if page < 22 then (if page < 20 then 0x3228644cc89190f321c6434c851908320e6418c82990432066408c80990031fe63f0c7d98fa31f063dcc7b18f531e863ccc7918f031de63b8c7698ec31d663a8c7498e831cc6390c7198e231c2637cc6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6618cb31946324c6298c4 else (if page < 21 then 0x32ae6558caa995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a3250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b1915 else 0x33346664ccc1997332c6654cca199333246644cc8198f331c6634cc6198b33146624cc41987330c6614cc2198233026600cbf997e32fa65eccbd197832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac9958)) else (if page < 24 then (if page < 23 then 0x33c46784cf019df33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce719cd3398672cce519c93390671cce299c433866708ce099c0337e66f8cde99bc337466e0cdb99b6336a66d0cd999b2335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999b else 0x344c6894d121a2334446884d101a1f343c6874d0e1a1b34346864d0c1a17342c6854d0a1a1334246844d081a0f341c6830d059a08340c6814d021a0334046804d0019ff33fc67f4cfe19fb33f467e4cfc19f733ec67d4cfa19f333e467c4cf819ef33dc67b4cf619eb33d467a4cf419e733cc6794cf219e3) else (if page < 25 then 0x34d0699cd331a6534c8698cd311a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d281a4f349c6934d261a4b34946924d241a47348c6914d221a4334846904d201a3f347c68f4d1e1a3b347468e4d1c1a37346c68d4d1a1a33346468c4d181a2f345c68b4d161a2b345468a4d141a27 else 0x35606abcd571aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e1a9b35326a60d4b9a9635286a4cd491a9135206a3cd471a8c35166a28d449a88350e6a18d429a8435026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7134e069bcd371a6d34d869acd351a69))))) else (if page < 39 then (if page < 32 then (if page < 29 then (if page < 27 then 0x35ea6bd0d799af235e26bbcd771aed35d86bacd751ae935d06b98d729ae435c66b88d709ae035be6b78d6e9adc35b66b68d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba35726ae0d5b1ab535686accd591ab1 else (if page < 28 then 0x36706cdcd9b1b3536686cccd991b3136606cbcd969b2c36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c36366c64d8c1b17362c6c54d8a1b1336246c44d881b0f361c6c34d861b0a36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa35f26be0d7b9af6 else 0x37086e0cdc11b8137006dfcdbf1b7d36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb69b6c36d66da8db49b6836ce6d98db29b6436c46d80daf1b5d36b86d64dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d1cda31b4536886d0cda01b3d36786cecd9d1b39)) else (if page < 30 then 0x37926f20de39bc6378a6f10de19bc237826f00ddf9bbe377a6ef0ddd1bb937706edcddb1bb537666ec8dd89bb0375e6eb4dd61bab37546ea4dd41ba7374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc51b8937106e1cdc31b85 else (if page < 31 then 0x38167028e049c08380e7018e029c0438067008e009c0037fe6ff8dfe9bfc37f66fe8dfc9bf837ee6fd8dfa9bf437e66fc8df89bf037de6fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df09be037be6f78dee9bdc37b66f68dec1bd737ac6f54dea1bd337a46f44de79bce379a6f30de59bca else 0x38967128e249c48388e7118e229c4438867108e209c40387e70f8e1e9c3c387670e8e1c9c38386e70d8e1a9c34386670c8e189c30385e70b8e169c2c385670a8e149c28384e7098e129c2438467088e109c20383e7078e0e9c1c38367068e0c9c18382e7058e0a9c1438267048e089c10381e7038e069c0c))) else (if page < 35 then (if page < 33 then 0x39167228e449c88390e7218e429c8439067208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038de71b8e369c6c38d671a8e349c6838ce7198e329c6438c67188e309c6038be7178e2e9c5c38b67168e2c9c5838ae7158e2a9c5438a67148e289c50389e7138e269c4c else (if page < 34 then 0x3998732ce651cc93990731ce631cc53988730ce611cc1398072fce5f1cbd397872ece5d1cb9397072d8e5a9cb4396672c8e589cb0395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98392e7258e4a9c9439267248e489c90391e7238e469c8c else 0x3a1c7434e861d0b3a147424e841d073a0c7414e821d033a047404e801cff39fc73f4e7e1cfb39f473e4e7c1cf739ec73d4e7a1cf339e473c4e781cef39dc73b4e761ceb39d473a4e741ce639c8738ce711ce139c0737ce6f1cdd39b8736ce6d1cd939b0735ce6b1cd539a8734ce691cd139a0733ce671ccd)) else (if page < 37 then (if page < 36 then 0x3a9e7538ea69d4c3a967528ea49d483a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5474a4e941d273a4c7494e921d233a447484e901d1f3a3c7474e8e1d1b3a347464e8c1d173a2c7454e8a1d133a247444e881d0f else 0x3b227640ec79d8e3b18762cec51d893b10761cec31d853b08760cec11d813b0075fcebf1d7d3af875ecebd1d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d50) else (if page < 38 then 0x3bb67768eec9dd63baa7750ee91dd13ba0773cee71dcd3b98772cee51dc93b90771cee31dc53b88770cee09dbf3b7c76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b447684ed01d9f3b3c7674ece1d9b3b347664ecb9d963b2a7650ec99d92 else 0x3c50789cf129e243c467888f109e203c3e7878f0e9e1c3c367868f0c9e183c2e7858f0a1e133c247844f079e0e3c18782cf051e093c10781cf031e053c08780cf011e013c0077fceff1dfd3bf877ecefc9df83bee77d8efa9df43be677c8ef81def3bdc77b4ef61deb3bd4779cef31de33bc47780eef9dde)))) else (if page < 46 then (if page < 42 then (if page < 40 then 0x3cee79d8f3a9e743ce679c8f389e703cde79b8f369e6c3cd679a8f349e683cce7998f329e643cc67984f2f9e5e3cb8796cf2d1e593caa7950f299e523ca27940f279e4e3c9a7930f259e493c90791cf231e443c867904f201e3e3c7678e8f1c9e353c6878ccf191e313c6078bcf171e2d3c5878acf151e29 else (if page < 41 then 0x3d7c7af0f5d9eba3d727ae0f5b9eb63d6a7ad0f599eb23d627ac0f579eae3d5a7ab0f559eaa3d527aa0f539ea63d4a7a90f511ea13d407a7cf4e9e9c3d367a68f4c9e983d2c7a50f499e923d207a3cf471e8d3d187a2cf451e893d107a1cf431e853d087a0cf409e803cfe79f8f3e9e7c3cf679e8f3c9e78 else 0x3e167c28f849f083e0e7c18f821f033e047bfcf7f1efd3df87be8f7c9ef83dee7bd8f7a9ef43de67bc0f779eee3dda7bacf751ee93dce7b98f729ee43dc67b88f709ee03dbe7b78f6e1edb3db47b64f6b1ed53da87b4cf691ed13da07b3cf671ecd3d987b2cf651ec83d8e7b18f629ec43d867b08f609ec0)) else (if page < 44 then (if page < 43 then 0x3eac7d54faa1f533ea47d44fa81f4f3e9c7d34fa61f4b3e947d24fa41f473e8c7d14fa21f433e847d04fa01f3e3e7a7cecf9d1f393e707cdcf9b1f343e667cc8f989f303e5e7cb8f969f2b3e547ca4f941f273e4c7c94f921f233e427c80f8f1f1c3e367c68f8c1f173e2c7c54f8a1f133e227c40f871f0c else 0x3f407e78fce9f9c3f367e68fcc9f983f2e7e58fca9f923f227e3cfc71f8d3f187e2cfc49f883f0e7e14fc21f823f027e00fbf9f7e3efa7df0fbd9f7a3eee7dd8fba9f743ee67dc8fb89f703ede7db8fb69f6b3ed47da4fb41f673ecc7d94fb21f633ec47d84fb01f5f3ebc7d74fae1f5b3eb47d64fac1f57) else (if page < 45 then 0x3fd47fa4ff41fe73fcc7f94ff21fe33fc27f80fef9fde3fba7f70fed9fd93fb07f5cfeb1fd53fa87f4cfe91fcf3f9a7f30fe59fc93f907f1cfe29fc43f867f08fe09fc03f7e7ef8fde9fbc3f747ee4fdc1fb73f6c7ed4fda1fb33f647ec4fd81faf3f5c7eb4fd59faa3f527ea0fd39fa63f4a7e90fd11fa1 else 0x407080dd01b2035406880cd0192031406080bd017202d405680a9014a028404c8091011a0224042808100fa01e403a807100d2018402e8051009a01240228041007a00e401a802d00520094010801d003200540068004fff9ffd3ff87fe8ffc9ff83fec7fd4ffa1ff33fe47fc4ff81fef3fdc7fb4ff61feb))) else (if page < 49 then (if page < 47 then 0x4228a121401a6e94fecb3f5519207d40f881ed03c207740ec81d5038206d40d881ad035206940d0819d033206540c8818d031206140c0817d02f205d40b8816d02d205940b0815d02b205540a8814d029205140a0813d027204b40948121023a046408a8111021a0424082810101fa03d407880ed01d2039 else (if page < 48 then 0x5250a4b549529325284a4f14a2a92e523aa465481a9165218a41548229265236a2e147b28ee5184a30546f28db51a0a361473a8ce51e6a301466a88250f8a291443288d510ea25544fa881511ea2cd445a8945114a211444a8ae510686610942127425284ad53a210f421c9e6109526d8432e866547da113 else 0x549ca8e951baa965472a8915092a175432a7f55152a3c543ea8454dda9b3537aa7354e429ce537ca7094e3a9cf53cca6d54f3a9d95388a6d94de29d1536ea74152d29a75346a6754d229b15364a6ad4d7299b5352a6a14b329655312a5694aba96e52dea5a14b0295452b6a541495a9445262a4e549a2927)) else (if page < 51 then (if page < 50 then 0x44fab1f5358aa51557cb24566bac99530c8765096aa9e4da89ffd64824f443dab381553a89a512cb0013f7a30354daaf0d4962c5648a8ad9954e2a9d557aab4555b2aba552eaaad5512a9a5570aa0d5312a8054b8aa25546aa7754c8a965538aa8c550aa9c1545aa5754aca94d52eaa8a540ca92d4fca9f8 else 0x50e2911d1d1ab69471e894559029b058488a7142fa3f057dca81d0d927b656b889255faa67f58ce99f14a3a9cb567e8f35259a95653c2a26d2d52c6559d6a4c113f246b49b0b02164fab1c58a4895d20a2c0a464892c10f0a36243b0abf93182aaa56e0ae8526ca43a5744b07525124e5572cb0f96242c12) else (if page < 52 then 0x442cafc95e4aaee448484153daa119428089a51832cab54d292454542315425c957d36ea84a53c4a78d5bda1dd4504b1114aea1a54cf4924d26b222358748b25491a5db5794aa4d140ac8e4b8296b963f29414aa293bd348217a48448e0d203ab6e57f6b3295fe231259a2af093e6a8405234b00d60e2c02 else 0x136ba8344f168fad28c280e447891d94f0223b5162a049198a108500c919d09f24984b14a3f14f92b4e))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<8420 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-8420)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 22, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<3350) : wantedMask i=outRhs i := by
  by_cases he0_26 : i<1664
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
    · by_cases he13_19 : i<1216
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
      · by_cases he19_22 : i<1408
        · by_cases he19_20 : i<1280
          · have h := outPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · by_cases he20_21 : i<1344
            · have h := outPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := outPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
        · by_cases he22_24 : i<1536
          · by_cases he22_23 : i<1472
            · have h := outPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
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
  · by_cases he26_39 : i<2496
    · by_cases he26_32 : i<2048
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
      · by_cases he32_35 : i<2240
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
            · have h := outPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
    · by_cases he39_46 : i<2944
      · by_cases he39_42 : i<2688
        · by_cases he39_40 : i<2560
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
      · by_cases he46_49 : i<3136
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
            · have h := outPg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1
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
