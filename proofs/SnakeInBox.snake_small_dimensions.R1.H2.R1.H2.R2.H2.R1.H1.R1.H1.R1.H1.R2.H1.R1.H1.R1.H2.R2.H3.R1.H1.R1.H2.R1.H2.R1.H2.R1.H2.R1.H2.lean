import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 44).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x3600d703580d503500d203400cf03380ca03100bb02cc0b202bc0ae029c0a2028409a02540930248091024008d022c088021c084020c07f01bc06c01a00630188061018005f017805c016c05401300490118045011004300f803d00f003b00b002b00a4024006c01a00640180058014 else (if page < 2 then 0x5bc16e05b416c05ac164058c15e0570157054414f053814d052c14a05241460514144050c142050414004fc13e04f413c04ec13a04e413804dc13604d413404cc13104c012f04b812d04b012904981250490123048811a043410a0424108041410404080f803bc0e803740dc036c0da else 0x8c022f087021b0860211083c20b0820203080820108001fe07f41fa07e41f807dc1f507d01f107bc1ee07b41ec07ac1ea07941e407881dd07241c707181c206fc1be06d81a706941a4068c19a0664198065c19606501930648190063c18e063418c062c1880618183060818105dc176)) else (if page < 5 then (if page < 4 then 0xb282c90b202c70b182c50b102c20af82bc0ae02b60ad42b20ac42b00abc2ae0ab42ac0aa42a60a942a40a8c2a10a8029f0a7829d0a602960a5428b09c427009bc26e09b426a09a4268099c26609942640988261098025f0978258091c24208f423c08ec23a08e423808d423308c8231 else 0xec43ad0eac3aa0e7439a0e643940e283890e203870e183790de03770dd43700db436a0da43680d8c3620d843600d7c35e0cd83350cd03250c903140c4c3050c103030c083010c002fd0bf02fb0be82f90bdc2f40bc82ed0ba42e60b942de0b5c2d60b542d40b442cf0b382cd0b302cb) else (if page < 6 then 0x113044b112844911204471118444110c44210f843c10d843510d043310c843010bc42d10b042b107041b1060417105840d103040b102840910203fc0fec3fa0fe03f70fd83f30fc83f10fc03dc0f603d60f503d30f3c3ce0f343cc0f2c3ca0f243c80f183c20f003bd0ee43b80ed43b2 else 0x13ac4ea13a44e8139c4e613904e313884e1135c4d413304cb13084c113004bf12f84bd12ec4ba12e44b812dc4b612d44b312c84b012b84ac128449a1260497125849512504931238489122048311f447c11ec47a11e447811d847511d047311c445c116c4591154451114044f113844d))) else (if page < 10 then (if page < 8 then 0x15f057815b456c15ac56a15a05661590561158055f157855d153854d1530546150454014fc53e14f453c14ec53a14e453814dc5231488521148051f147851d147051b146851914605171458515144c512144450f143850d143050b142850914205071418505141050313ec4ee13b44ec else (if page < 9 then 0x185c612183460a182060118005ff17f85fd17f05fb17e85f917e05f317c85f017b85eb17945e4178c5df17785dd17645d8175c5d5174c5d117405cf17205c517085c116fc5bb16d05b316c85b116b45ac16a85a8167c59a1664595164058f163458b16185851608581160057f15f857d else 0x1aa86a41a8869d1a686991a606951a486891a0c68019f067519d067019b866b19a8668199c66619946631988661198065f197865d197065b1968658195c65619506531948651193464c192c64a1924648191864118fc63518c863118c062f18b862c18a4628189c625188c61a1864618)) else (if page < 12 then (if page < 11 then 0x1cf47381cd07331cc872f1cb072a1ca47261c947241c8c7221c847201c7c71e1c7471c1c6c71a1c647181c5c7141c4c7121c4470b1c287091c1c7031bec6fa1bd46f41bc06ef1bb46e71b986e51b906de1b606d61b506d21b446cc1b2c6bf1af86bd1aec6ba1ae46b81adc6b21ac46ab else 0x1f507d21f447d01f3c7ce1f307cb1f287c81f1c7c61f147c41f0c7be1ef07bb1ee87b91ed47b31eb47ac1ea479e1e5c7951e507931e4878f1e3078b1e287891e187851e107821e0477f1de47781ddc7761dd076a1d8875f1d747591d5c7551d5074e1d3074b1d287461d0c7421d0073e) else (if page < 13 then 0x221c885220c882220487221c487021bc857215885521508532144850213c848211c84620d082b20a082720988252090822207c81e20748132024807201480320087fd1ff07fb1fe87f91fe07f71fd87f51fd07f21fc47ee1fb47ec1fac7e71f987e51f847e01f747dc1f6c7d91f607d6 else 0x247091b2468919246091724589152450912243090923ec8fa23e48f823d88f323c88f023b48ec23ac8ea23a48e823908db23688d923608d623548d4234c8d223448d0233c8ce23348cc232c8be22f08bb22e88b622b48ac22ac8aa22a48a82264896224888f223888d222c88a2224888)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x278c9e227849e0277c9dd276c9d8275c9d427489d027049b926c49ad26a89a5267899d267099b266899826589952650992263898825f097725d497325c897025bc96e25b496c25ac96a25989652590963257495c2568959255c955254094e253493d24e092f24b892d24b092b24a891e else (if page < 16 then 0x2984a60297ca5e2970a5b2968a592960a522944a4f2938a4d2930a492920a472918a452910a422900a3f28f8a3c28eca3a28e4a3828dca3628d4a3328c8a3128c0a2f28b0a2b28a0a272870a1b2858a10283ca0e2834a0c281ca0627fc9f427c89ee27b49eb27a49e8279c9e627949e4 else 0x344ccf633c4cf033a4ce43364cd63354cd42c88b212c74b1c2c68b132c38b092bf4af82bdcaf62b30ac32a3ca8e2a34a8c2a2ca8a2a24a872a18a852a10a832a00a7f29f8a7d29f0a7b29e8a7929e0a7729d0a7329c8a7129c0a6f29b8a6d29b0a6b29a8a6929a0a672998a64298ca62)) else (if page < 19 then (if page < 18 then 0x3dacf6a3da0f613d14f443d0cf423cfcf3d3cf0f3b3ce0f363cd4f343cccf303cbcf2e3cb4f293ca0f253c90f233c80f1f3c78f1b3c68f193c58f153c50ef93be0ef43bccef13bb0ee33b5ced63b54dcd3730dc836acda8369cda6359cd653590d60357cd5d355cd523508d3f34f8d3d else 0x461517d45b9160454513644b5126446510d44190fe43c90e6433d0c643050bb42e10b142ad0a842990a14281058415d056413d04e413504a4125048411503e40f503840dd019406101740510133fd8ff13fc0fee3fa4fd03f3cfce3f2cfca3f20fc33ef8f9f3e78f9c3e58f903dc0f6f) else (if page < 20 then 0x4fe13f74fd93f44fcd3f24fc53f04fbd3ee4fb53ec4fad3ea4fa538a4e213864e013744da93674d913594d5934b4d2133d4ce932e4c893204c6130a4bf52ef4ba52d84b212b94ad92a74a9129a4a3528749d92664961253491924248e5221484520047c11e1474d1c746e51a9466d18e else 0x516145751554535149450513d44e513544c512d44a5125448511d444510d442510143f50f543c50ed43950e143650d543450cd43250c142d50ad42a50a5428509d4265095424508d420507d41c506141750594155051413504940d5031404500d40250054004ffd3fe4ff53fc4fed3fa))) else (if page < 24 then (if page < 22 then 0x52e14b752d94b152c14ad52a54a752954a4528d4a2527d49e527549c526d4995261497525949552514935249491524148f523948d523148b5229489522148752194855211483520947d51dd47151c146f51b946d51b146a51a5468519946551914635185460517d45d517145b5169459 else (if page < 23 then 0x56295895621584560157d55c956e55b156a558555f557555c553d54a54f153754d153054bd52e54b552b549d526549151e5451513543d50a542150654114fc53e14f653c14ec539d4e653914de536d4d253454d0533d4ce53314cb53254c8531d4c653114c353054c052f54bc52e94b9 else 0x597565b59596535949650593d64e5935644590d64258f163b58e563758d963358c5627589161f587561b585d615584d60f583960a5821606581160257fd5fa57c55eb57a95e8579d5e257815d457315bf56f95bd56d95b356c15ad56ad5aa569d5a3568959f56715955651593564958d)) else (if page < 26 then (if page < 25 then 0x5c797195c597145c497105c3d70e5c317055c016ff5bf16fb5be96f95bd96f45bc56ef5ba16e75b8d6e25b856e05b716d95b496d05af16bb5acd6b05abd6ab5aa96a35a7969d5a7169b5a5d6965a3d68c5a2167f59f567a59e167759d567259bd66c59a5668599d6635989661598165f else 0x5f217c45f097bd5eed7b65ecd7b05eb57ab5ea17a75e8d7a25e6d79a5e597955e517935e4978f5e2d78a5e0177f5ded77a5de57765dd57745dc97715dc176e5da97625d857605d7575c5d597555d517535d3d74e5d297495d197415d0173f5cf573c5ced7345ccd7325cbd72d5cad726) else (if page < 27 then 0x62298886219884620587f61ed87761d987561c987061bd86c619d863618985e615584a6115844610d84260f983960e183660cd83260a98296095824608d81f607181a60558146049811603d80d602580360097ff5ff57f75fc17ed5fad7e85f957e35f857d85f5d7d65f4d7d05f3d7cd else 0x658595a65619506529948651d946651594364dd92f64b1929649d91d6465918644590e642d90063f98fb63d98f563bd8ee63b58ec63698d8635d8d6634d8d263458cf63398cc632d8c863098c062f98bd62f18bb62e98b962e18b262b58a2628589e626d8976255894624d88e623588c))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then 0x6905a4068e5a3868d1a3368b1a2b68a9a28689da1c6861a13683da0e6829a07680da0067f19f567cd9f167b19e767959e067759d567519d1673d9ca671d9c167019be66f59ba66e19b566cd9ac66ad9a966999a4668d99f6661994664198a660597f65e997665c196e65b5969659d963 else (if page < 30 then 0x6c99b256c8db216c55b136c45b0f6c39b0d6c25aff6bf5afc6be9af86bd9af56bd1aef6bb5aea6b75ad96b59ad46b41acf6b35acb6b25ac36afdabb6ae5ab46acdab26abdaab6a91a9f6a79a946a41a8f6a21a866a11a836a05a8069fda7a69e5a7869d1a656989a616979a546935a45 else 0x70bdc2e70b5c2b7091c187025c087015bff6ff9bf56fd1bee6fb1be96fa1be76f95be46f8dbe16f81bdc6f5dbd66f49bce6f35bc36efdbbe6eedbb96eddbb16ec1baf6eb9bab6e8dba16e81b9a6e51b8f6e21b836e01b6c6d89b606d75b566d51b496d15b3d6cf1b3a6cb9b2b6ca5b28)) else (if page < 33 then (if page < 32 then 0x7359cd57341cbd72bdcae72b1ca77299ca4728dc997261c937249c917241c8d7229c89721dc86720dc8071f9c7b71e9c7971ddc7371c9c7171b9c6d71adc6a71a1c667195c64718dc617181c5f7169c57714dc527145c50713dc4e7131c4b7121c477119c447109c417101c3e70edc33 else 0x76b1daa76a1da47679d9c7665d987655d947649d8d7631d8b7611d7a75ddd7575b5d6c7589d5c755dd55754dd4a7515d427505d3b74e1d3274bdd2e74a9d277491d227485d20747dd1d746dd15743dd0e7425d077419d0473edcfa73e5cf173b1ceb73a5ce77391ce37389ce07369cd7) else (if page < 34 then 0x7a2de8379f1e7979c5e6d7999e627959e507939e4d792de467915e427901e3f78f9e3d78ede3a78e5e3878dde30789de257879e1c786de197851e137841e0e7835e0b781de067815e0377eddf977d5df47781dde7771ddb7769dd9773ddca771ddc67715dc17701dbf76f1db976cddad else 0x7d7df5d7d71f587d5df547d41f4f7d39f4d7d31f497d19f457d05f3c7ce5f377cd9f357cb9f2d7cadf287c99f257c8df217c81f1f7c75f187c5df0a7c25f087c1df047c0df007bfdefd7bf1efa7be5ef77bcdeed7b71ed67b4decf7b39ecd7b0debd7aedea87a85e9e7a69e957a51e91))) else (if page < 38 then (if page < 36 then 0x80be02b80a2026808601980620158021fff7fe9ff97fe1ff57fc5fe87f99fe47f8dfe07f7dfde7f6dfda7f61fd67f4dfd27f41fc47f0dfc27f05fbf7ed9fb57ed1fb37ea9fa87e95fa37e65f967e51f937e3df8e7e25f877e19f857e01f7a7dddf767dcdf6e7db5f6a7d91f637d85f60 else (if page < 37 then 0x83ce0f283c60f083ae0e4838e0e283720db83460c3830a0c182f20b982c60ae82ae0a1828209f827a09c826e098825e0928246090823e08b822a087821a08081fa07d81ee07781c606f81ae069819205e81760568152053814a050813a04b812a049810a03f80f603c80ea03880da031 else 0x891223e88ca221888221e886a216884a20e880a1fe87da1ee878a1e0877e1de87721db875a1d1873e1ce87321c8871a1c286d21b186be1ae869219f867618b861617a85e617585d216c85a615f8576156853a14d851e14184e213384ca13184b612b8496120846e111843e10c83e60f6)) else (if page < 40 then (if page < 39 then 0x8a6a2998a5e2968a562948a4e2928a462908a3e28e8a3228a8a262878a1a2858a122838a0a28089fa27d89f227b89ea27989e227789da27589d227389c627089b626c89ae26a89a6268899e2668996264898e2628986260897e25e897625c896e25a895e251893e24c892e24a8926245 else 0x8cae32a8ca63248c7231b8c5e3158c4a3108c3230a8c263058c122f48bca2f18bba2e98b9e2e48b8a2e08b7e2de8b3e2ce8b262c48b0e2c18b022bf8afa2bd8aee2ba8ae22b78ada2b58ad22b38aca2b18ac22af8aba2ac8aae2aa8aa62a88a9e2a68a962a38a862a08a7e29e8a7629c) else (if page < 41 then 0x91224469112442910643e90f643c90ea43690d243290c643090ba429908641c90664158fe23de8f463bc8eea3b58ece3aa8ea23a68e963a28e8239f8e7239b8e6a3988e5a3918e3e38b8e223878e1a3858e123808dfe37e8de23768dd63738dca3718dbe36e8da23618d4234f8cea331 else 0x935a4d4934e4d293464d093364c892f64b992be4ae92b64ab92aa4a7929a4a592924a3928a49f927649a926649692564929242489921e4869216482920647f91fa47b91ea47991e247391ca47191be46d91b2469919e464918645f917a45b91664589156454914e452914244e9132449)))) else (if page < 49 then (if page < 45 then (if page < 43 then 0x96ea5b896c65ac969a5a5968a59f967a59b964258c962a589961658295ea57795ca57095be56a95a6568959e564958e559956255795525509522546950654094fe53e94f253694d252c9496523947e51c945e511944250f943a509941a50593fa4fa93e24f793ba4ec93a24e5938e4d7 else (if page < 44 then 0x9962656995664998fe63e98f663c98e663898de63698d663498ca63198b262998a26259892623988661d9866618985a614983260b9826607981a605980a60197fe5fe97f65fc97ea5f897de5f697d65f197c25ee97b25e7979a5e5977e5db976a5d8975a5d597525d3973e5ce97325c1 else 0x9cd27339cb27169c5670d9c3270b9c267079c1a7039c0a7009bfa6fd9bf26fa9be26f69bd26f39bba6eb9ba66e89b9e6e69b926e39b866d99b626d49b4e6d29b466d09b3a6c69b0e6a79a7e69e9a766929a1268199f267b99da67599d267299c667099be66c99aa669999a65f9972659)) else (if page < 47 then (if page < 46 then 0xa02a809a022807a0127fe9ff27fa9fda7f59fce7f09fbe7e49f727c69eee7b99ede7b59ece7b09eba7ac9eae7a99e9a7a59e8a7a09e7e79e9e667949e4e7929e3278a9e167849df27799dde7759dce7729dc676a9d9e7649d867609d7e75a9d5a7559d527529d3a74c9d167449d0a73c else 0xa18285fa17a85da17285ba166857a156854a14e852a146850a13e84da132847a116844a10e842a106840a0fa83da0f283ba0ea839a0de836a0d6834a0ce832a0c682fa0ba82da0b282ba0aa829a0a2826a096824a08e822a086820a07a81da07281ba066818a05e816a052810a03280b) else (if page < 48 then 0xa30a8bfa2f68bca2ee8b4a2ce8b1a2c28aea2ae8a8a29e8a5a2928a3a28a89fa27a89ca26e899a262897a256894a24e892a23a88ca22e88aa226887a21a885a212882a206880a1fe87ea1f687ca1ee87aa1e6878a1da874a1ce872a1c6870a1be86ea1a6868a19e866a196864a18e862 else 0xa48291fa47691ca46e91aa466918a452911a44290fa43690ca426908a41e906a412903a40a901a4028ffa3fa8f7a3da8f5a3d28f3a3ca8f1a3c28efa3ba8eda3b28eaa3a68e6a3968e4a38e8e2a3868dea3768dca36a8d7a35a8d5a34e8d2a3468d0a33a8cda32e8caa3268c8a31e8c3))) else (if page < 52 then (if page < 50 then 0xa60a980a5fe97ea5f697ca5e6978a5de976a5d6974a5ce972a5c6970a5be96ea5aa969a59e966a592963a58a961a58295fa57a95da57295ba56a959a55e955a552951a54294fa53a94da52a948a51a944a50a941a4fe93ea4f693ca4ea938a4de936a4d6931a4c292ca4ae929a496923 else (if page < 51 then 0xa7529d3a7469d0a7329caa7269c7a7169c4a70e9c2a7069c0a6fe9bea6f69baa6e69b8a6de9b6a6d69b4a6ce9b1a6be9aea6b69aca6ae9aaa6a69a7a6969a4a68a9a1a67e99ea67699ca66e99aa666998a65e996a656994a64e992a63e98ea63698ca62e98aa626988a61a985a612983 else 0xa8e2a37a8cea2da8b2a2ba8a6a28a89ea26a896a23a88aa21a87aa1da872a1aa862a17a85aa15a852a13a84aa0fa83aa0ca826a08a81ea06a812a03a80aa01a7fe9fea7f69fca7e29f7a7da9f5a7ce9f2a7c69eea7b29eba7a29e6a7969e4a78a9e0a77e9dea76e9daa7669d8a75e9d5)) else (if page < 54 then (if page < 53 then 0xacdab35acd2b33accab31acc2b2facbab28ac9ab25ac8eb22ac76b1cac6ab17ac5ab15ac4ab11ac32b06abf6afbabcaaebaba6accab1eac6aaf6aa7aa6ea99aa62a96aa56a91aa32a89aa22a83a9f6a78a9d6a73a9caa56a952a53a936a47a91aa45a912a40a8faa3da8f2a3ba8eaa39 else 0xb29ec9fb21ec80b1fac77b1dac75b1c6c6bb1aac65b142c44b0fec3ab09ec17b04ac09affebf2af5abd3af4abc4af0ebc2aef2bb6aed6bb4aea6b9cae2eb88adceb62ad6ab57ad56b54ad4eb50ad3ab4dad32b4bad2ab47ad1ab45ad0eb42ad06b40acfeb3eacf6b3caceab39ace2b37) else (if page < 55 then 0xb8b2e2bb8a6e28b84adfeb7c2deeb79ede5b782ddeb722dc6b716dc4b702dbcb6e6db6b69eda5b68ad88b61ed85b60ed7ab5e2d74b592d62b57ad5cb56ed53b542d47b51ad45b512d37b49ad25b45ed12b3f2cfbb3e6cf7b3a6ce3b37ecdcb356cd1b326cc4b306cbfb2f2cbab2e6cb7 else 0xbc6eec4badaeb1bac2eabbaaaea7ba9aea5ba92ea3ba82e9fba7ae99ba5ee94ba36e80b9fee7db9f2e7ab9e6e78b9cee72b9aee69b9a2e66b982e59b94ae4eb936e4bb91ee45b912e3fb8f2e37b8c2e2e))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<3566 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 64, refAt (2752+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg44 : ∀ i : Fin 64, refAt (2816+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg45 : ∀ i : Fin 64, refAt (2880+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg46 : ∀ i : Fin 64, refAt (2944+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg47 : ∀ i : Fin 64, refAt (3008+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg48 : ∀ i : Fin 64, refAt (3072+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg49 : ∀ i : Fin 64, refAt (3136+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg50 : ∀ i : Fin 64, refAt (3200+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg51 : ∀ i : Fin 64, refAt (3264+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg52 : ∀ i : Fin 64, refAt (3328+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg53 : ∀ i : Fin 64, refAt (3392+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg54 : ∀ i : Fin 64, refAt (3456+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg55 : ∀ i : Fin 46, refAt (3520+i.val)<12060 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<3566) : refAt i<12060 := by
  by_cases he0_28 : i<1792
  · by_cases he0_14 : i<896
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
      · by_cases he21_24 : i<1536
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
            · have h := inPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
  · by_cases he28_42 : i<2688
    · by_cases he28_35 : i<2240
      · by_cases he28_31 : i<1984
        · by_cases he28_29 : i<1856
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
        · by_cases he31_33 : i<2112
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
            · have h := inPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases he35_38 : i<2432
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
        · by_cases he38_40 : i<2560
          · by_cases he38_39 : i<2496
            · have h := inPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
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
    · by_cases he42_49 : i<3136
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
      · by_cases he49_52 : i<3328
        · by_cases he49_50 : i<3200
          · have h := inPg49 ⟨i-3136,by omega⟩
            rw [show 3136+(i-3136)=i by omega] at h
            exact h
          · by_cases he50_51 : i<3264
            · have h := inPg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
            · have h := inPg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
        · by_cases he52_54 : i<3456
          · by_cases he52_53 : i<3392
            · have h := inPg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
            · have h := inPg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
          · by_cases he54_55 : i<3520
            · have h := inPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · have h := inPg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7006, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<3566) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7006, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 166146517493289633 468167655652004278 33854017073625015 501802472281018962) (.w4 166145628411728310 187828121191813122 401749705771648914 159537786512421978)) (.seq (.w4 383445938064537466 143484071014109778 501673326599154586 91272738875838466) (.w4 501531176062489158 468168325403316898 107887210164697007 70581991625787670))) (.seq (.seq (.w4 366836767058364322 159537855165957046 162905723759703774 86485388139508802) (.w4 154182533501880530 167832240617104222 152635718544723938 146160823171626886)) (.seq (.w4 258901257038574586 390350089505279362 95352172054910142 69317084991915938) (.w4 71436303781660590 166155867311901082 128154064627545082 71438923474875862)))) (.seq (.seq (.seq (.w4 68611623751856074 4975645891309042 56085583510315118 53832125808313438) (.w4 415110309292881178 499138707676405850 90857436925726838 484914299697565242)) (.seq (.w4 297179144988594614 42292399382793502 186843663918497886 166155867350183882) (.w4 82686128568210038 68611623775046086 68048656650013142 68330140204604070))) (.seq (.seq (.w4 322690164002467314 478723121726427669 308146683115147702 422426361243309714) (.w4 499830716815577206 232155641905741842 47229283650570078 3729799094932098)) (.seq (.w4 297179144807462238 322645397636328082 106330662224206502 68893098705225642) (.seq (.w4 318571934307518358 430450549631298498 166146517206242682 318599525268394042) (.w4 390479891721423125 82416881358285654 79448513785694098 151224611380726306)))))) (.seq (.seq (.seq (.seq (.w4 217932419488616734 161923516498645002 113901535338639306 93663975069779882) (.w4 498014173446738278 392878476385521702 151225074889852902 167844760444801310)) (.seq (.w4 166291064286813614 500115322943123402 318598949738713714 95498909485051609) (.w4 68470894858800074 104089823162076326 129563287437513062 146582631891144822))) (.seq (.seq (.w4 86639164914993698 107035801719869682 279273603470264530 69034772531850970) (.w4 499421544215939954 107033031074191630 91283566457981342 146171143965447358)) (.seq (.w4 477175322704284718 468168325373694022 232431915759999247 96760289633449054) (.seq (.w4 450257677098355994 104124844300766094 147566454241430869 287174851491826595) (.w4 2330265912452034 312652726557147138 149253934021288674 104786621522845666))))) (.seq (.seq (.seq (.w4 34415403446633790 149678637703827482 147575263296825882 198236283799148878) (.w4 480562085125369750 154181094852080834 261001273566235618 132226755225924294)) (.seq (.w4 137574573622495278 68189428485524118 68611602254333858 159532830426476018) (.w4 146581442139206906 430450085812186050 500115322943116666 318563842676036210))) (.seq (.seq (.w4 217947253310993402 146169017948779758 476789467202000166 120686191116619093) (.w4 74489111526839538 69034038057448038 227931313971203534 96902139590285946)) (.seq (.w4 124320241264954650 68189420177142070 132086159476590490 378234433476693378) (.seq (.w4 166155867613761822 468168956760495610 392455740047920819 146730735179597794) (.w4 263503900898560706 54263890566645550 212143527495450 148411601077604790))))))) (.seq (.seq (.seq (.seq (.seq (.w4 189367374110197582 132368162736379158 146723919033075006 147569160063365066) (.w4 476752947006870822 394143473109382458 441251251030529210 143062442266660042)) (.seq (.w4 132366041000654150 200495101507471342 394139839858808382 145324593058354362) (.w4 476791563146037954 91270462808328837 190494317446509914 79460117398523938))) (.seq (.seq (.w4 72132668271047878 145315822646146990 166155867279659066 68196016252761082) (.w4 420327144193330786 132378913309799770 96902139625804986 166155867311901978)) (.seq (.w4 71014115750556666 96905897992195762 154192459553349019 146721003156608150) (.seq (.w4 231583539241325719 341363860241621466 356150879814628318 139123467698115770) (.w4 69317084991915938 68472277969340334 394147240026376086 134620489997595642))))) (.seq (.seq (.seq (.w4 391470272540509126 188661036440162462 166141023901264790 68893107295029146) (.w4 430457546363448818 134619201414867790 144052462381116278 319136920397488050)) (.seq (.w4 22315746117485122 70375197845862 391188797484631138 132226742438535422) (.w4 3321846210302310 68752378397267330 166145043941624502 462395111852410790))) (.seq (.seq (.w4 185434270622755802 187960638917907686 146724533546586086 151235567408058498) (.w4 75658478880666618 469825870240750782 375422337715997782 293231640113784890)) (.seq (.w4 144049760844844418 319133587361049446 484911778486878786 315612671850001754) (.seq (.w4 12033104694159718 82683375353270346 499270897896458146 68330140204604070) (.w4 193734221911633394 390067085498585714 20336573802250287 166563855044913346)))))) (.seq (.seq (.seq (.seq (.w4 147566969614049422 315644914211565514 149679397693490253 166566109688565666) (.w4 392597641384760654 127875227538240478 146165513452860762 82683375477003450)) (.seq (.w4 68611623794315078 152631917162335766 68330140204604070 39348066223992306) (.w4 498989839469576902 219352511772041470 193725202113298466 468175158670604142))) (.seq (.seq (.w4 32722082712172391 195138487336505926 24980966804625534 193734221547635078) (.w4 390067085498585714 151222480629989534 374024390297026607 462432684592533706)) (.seq (.w4 108722207348435953 161894586510282130 375563062528390386 499270898177086078) (.seq (.w4 68752786491641930 159537971492095902 287291860700181974 474789931331587354) (.w4 166283393361577474 161926325129650150 73678371214921802 394147965554329506))))) (.seq (.seq (.seq (.w4 148272641647776370 257106494202656090 66372330856069029 479708803702261242) (.w4 146727900673291506 148272641647776370 430446688474183002 204393863731548362)) (.seq (.w4 21330884237918322 351863267984274 60448269566149394 314205846584231222) (.w4 162911487698084314 33007556042236342 430450476513175986 164607793586833710))) (.seq (.seq (.w4 68611623739926246 342629910531870838 413840686959627574 420176841874025410) (.w4 375607459412120762 9077853906874069 303652420797899191 82688142907483878)) (.seq (.w4 413840678369429750 422428096513518530 390059019586581974 462402864295360427) (.seq (.w4 68753276115692030 144197585261365150 145464097871827014 299843283114963799) (.w4 300524410 0 0 0))))))))
def a0 : List (Nat × Nat) := [(2263,39881383643391955174660988478341840942),(1603,328069424274350650644897807601218253029422),(760,735076378837584655108264587395311328174218),(739,4178671612705123070955356253405318),(744,1173634260743082904337522319531),(687,37222562565971866204686047439057649710),(883,91721884060236250360792720458367877274),(3225,45309383292220618453555970681859530054748735750289),(1894,328069424254055857711180156239232989986881),(1317,37222542271165028511664270154685210641),(1645,304926234260265717714542600935605706801157),(2806,2687544723489225586369987839907317794967453761),(2083,8356979220863367212053708196225164),(11,20463309021267639218085994750462311207497883820036),(2628,1020139064493188251090628583564),(2041,990424876772880282254188855312),(2157,3911065560434660827142),(3562,20463309021272291536385841929773454731522108563500),(3285,1373269422098546495919555519691610989363637763679497584664),(2292,71585525170722623067902585779946468140142031404322755622742573070)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 17240464780501969 163612409162699382 102952644949260002 462403723450595098) (.w4 88458294264006754 91130364917518374 347988740915661810 422427482046535954)) (.seq (.w4 390199756851449974 186834713429095894 93533197318164554 78744757249968034) (.w4 114351285968898518 69035369496774554 143916110284654502 243419879983002618))) (.seq (.seq (.w4 318003215438810114 156723835984220278 77238581790450 4012687312626314) (.w4 146874131229381114 93524538695685502 145033901355239986 166567905010583214)) (.seq (.w4 126889279238910474 68755131471431602 468175283455330206 114775134860915963) (.w4 477175524586759750 113087040946383698 92829359509542506 222579638596996674)))) (.seq (.seq (.seq (.w4 390068382463374678 430450476616848574 68753812958022242 68048656613967774) (.w4 390103420924669426 303500395807318485 251010432470819614 24422388917014498)) (.seq (.w4 258358949655418238 422297305798871881 102396682655960174 317155694625360650) (.w4 456768021964851114 258336289675096210 265224283038362662 439606350535661902))) (.seq (.seq (.w4 145315994494111818 166563824774480566 132226549082164346 294779640871587614) (.w4 159529862275205730 394149434372461946 165019187243324606 69743720213492730)) (.seq (.w4 185998818016700146 230321386212363574 258325740852152514 419471951724882694) (.seq (.w4 200211724095272282 83533748976031282 374014533330733430 186834713202603886) (.w4 84799372717527114 71709669561797206 451523597588828598 186841791560486274)))))) (.seq (.seq (.seq (.seq (.w4 466169573507141706 121671074354499666 68752357245136370 144190034690509126) (.w4 128434784471421522 83577171068258294 317156923218277541 83532185571628858)) (.seq (.w4 146732762583872178 69174590935479114 88597098725840250 263403096658087490) (.w4 166576215755262730 35254846082456886 417506025024328262 390056549811425314))) (.seq (.seq (.w4 213855228963262706 131954205259667010 418628729739741074 437484589311136182) (.w4 91845876431000766 394147965554329506 492520999596176378 238203277902550870)) (.seq (.w4 123362578470209682 97324756002607746 24419030516052658 84949172589236258) (.w4 144188063067868898 263397109473675470 270854332362854082 263113817982963774)))) (.seq (.seq (.seq (.w4 390056549811425862 213855228963262706 394148146065643074 166154299570196134) (.w4 69034265775124090 480551867162505362 76221239611470842 317162090195526094)) (.seq (.w4 25276894135257126 147004874540650854 461140311569664574 164596549378968234) (.w4 162908678756700798 270862694735354790 152641709702585662 213854532854429550))) (.seq (.seq (.w4 147577354907357622 413840695549824386 188672018625402234 418636469039601214) (.w4 102389557250042818 69879013086660522 448743562655500806 416092473912789034)) (.seq (.w4 249084457673102526 43277634884805177 22166839463313422 162904151753032306) (.seq (.w4 156713691068697614 2041309982820726 212874519962389174 146156880623642810) (.w4 121680368560574466 193731056571582354 73548688635791666 480560852123847314))))))) (.seq (.seq (.seq (.seq (.seq (.w4 413840678369430066 24985283037440962 499270897986247590 161924182311768690) (.w4 147859906908763130 223842977454948486 304494586251249782 16678313674091534)) (.seq (.w4 152635713994828486 144335363134797678 193727160957346814 24981941759317370) (.w4 96483929161564658 332929047841679466 162917195601885014 110986574416253570))) (.seq (.seq (.w4 33999298271578486 164594926003622526 144190034474244002 394148146016498506) (.w4 480553911802334594 69034862706100530 90285802526945426 145175257289394066)) (.seq (.w4 165022305064521710 418628729786798322 294042295194162366 23307119075853842) (.w4 79308175291129646 297167256394465846 394140419264555194 193728865857769546)))) (.seq (.seq (.seq (.w4 294111202274906738 146301590598386777 83767145595998 36239952955378038) (.w4 166708634051085842 425101846463451218 144193650825306278 200486455708029026)) (.seq (.w4 69034266074099354 448743562655510674 413840695549824534 24985283040717762) (.w4 499270897986247590 418628729520062562 280956891347883198 369787787166029914))) (.seq (.seq (.w4 54687795297452034 24996140759978626 369682259847217250 468167818531646597) (.w4 227645269248354435 369651581214198678 444108339614263426 439038817792626750)) (.seq (.w4 79308175564015902 121672062386638850 200345572486878594 134054985694260890) (.seq (.w4 88607599889813366 126888540319058438 394147965554853810 152637406089252894) (.w4 186841791326664558 1587389210103830 24985283303119286 109156986972576183)))))) (.seq (.seq (.seq (.seq (.w4 294073294894597966 134054964180750974 265508339224873334 212869885694386998) (.w4 143497105798009074 418628729456110530 109566662720425346 68190317845219242)) (.seq (.w4 249039416077529554 385238727359533650 156716164863558662 280849867913639630) (.w4 85372544811217086 146722544676178126 68201978641067506 418628729717469650))) (.seq (.seq (.w4 186842366761830706 468168338217701446 334464468889679567 249070902359688198) (.w4 231728507405010065 498423092803342494 41026818249261074 327148846516470434)) (.seq (.w4 33988836041233998 297174806625452142 28649232568391042 193443954963841926) (.w4 164980838341875074 123361023720232146 154179235301635790 146582649222800406)))) (.seq (.seq (.seq (.w4 437484589346394266 195847792285127870 32158887654265462 193453442352875210) (.w4 314055711729058446 297167814403756066 298021035469897746 147572797810475638)) (.seq (.w4 145171451686761818 193590327410361286 154144601794217486 187959530794591638) (.w4 149678848142158350 182608757504280290 62566908336346186 312648332549489782))) (.seq (.seq (.w4 145172370704241270 166563854725484614 200344318223777902 394139818385026714) (.w4 167843149430460070 379362957359781250 2041970317177850 226317151045494)) (.seq (.w4 327149924553262770 139261611202385486 437495292356793922 167829572993889626) (.seq (.w4 193585147659886846 165724094537733506 33992585603263006 433367778691191422) (.w4 270570345074591650 164597197909070462 334503514306587618 0))))))))
def a1 : List (Nat × Nat) := [(2771,304927066285426008971158827411673188991020),(1835,190581222434940688243111122954432786169873),(2753,72846488548940324701184140),(2592,84748061484143240673280180347422892170),(1172,2687558337940920358137298750632021696291864593),(1769,579394326392372571664319619083),(434,23295492557397797995987069064896492578974132969476),(2376,815630545885045197580819739499722315802226283469813299799113250979845)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 32725948020630817 3452442920420294 430451520160870102 74636261699944562) (.seq (.w4 203860414478231182 198656658193067874 165723115256354322 379362381839803682) (.w4 430445713494967234 74917736676655218 85359565580865386 198797765045585886))) (.seq (.seq (.w4 192885785259093978 439000134295949390 71435809727001050 164597197909070462) (.w4 148271666472496098 430455815261987554 3870403339562710 146865455531888618)) (.seq (.w4 33848403214536766 395275599801857018 68903630057572350 82826526664755090) (.w4 146865481195003402 192885162518326206 20070374802163694 500959593181291234)))) (.seq (.seq (.w4 378234639679037902 68189827887730698 178812513388934210 24003401995061458) (.seq (.w4 379362381840586106 122232688644001854 166567540185957378 164593525714781126) (.w4 501132010420769970 279160811949602137 378240832838765306 154189495653830666))) (.seq (.seq (.w4 183320376760571242 231729362016740174 389922800289910942 480552678950513494) (.w4 7812234409871578 181493053933813762 193589863565300770 334467106048249934)) (.seq (.w4 122232688363639318 166567540185957378 33852071226966982 106329695776215622) (.w4 68611623794315078 145317145778007538 42720898617283946 182185926364046242))))) (.seq (.seq (.seq (.w4 54686244755678506 390339992015803010 146860301528799594 430445730574969374) (.seq (.w4 413840678369431366 192885162518326206 390375167613804798 206678720527414657) (.w4 500535933360223730 186412689823566778 137574139779286954 149397304276617122))) (.seq (.seq (.w4 134621165116001682 143633067655629018 293230966124522482 390350089558624474) (.w4 186692708675947514 82687979686266862 75929968828287538 394007228065449874)) (.seq (.w4 394035669410845874 75695979016432625 35963451466519169 301535150974665702) (.w4 403858852218088134 188379316515705270 186834713419122670 192885510373190594)))) (.seq (.seq (.w4 385235862616347826 146301702387729090 71145298132016674 121670159364199698) (.seq (.w4 84937602164002818 200488006233164006 156718771905171318 200764353094028154) (.w4 200624414640114762 186834713432896826 159503896083502442 24137237455516650))) (.seq (.seq (.w4 190493948029371086 186694164923102522 214814862878512318 115902026973905310) (.w4 131240519040707570 475488216651476822 500255326256836642 107456296128417822)) (.seq (.w4 149397304611647194 68189759226449650 137574139792131982 91833897732869354) (.w4 379360010902768398 244262927052254950 68330140204604070 139123489428543042)))))) (.seq (.seq (.seq (.seq (.w4 394147965554329506 151201836231888966 166435413733745922 136871775246817338) (.seq (.w4 137573804846812982 68753065650884566 146590122563405726 55953182553839675) (.w4 56226385609040658 53847016454817190 22166160996108126 21894242295812726))) (.seq (.seq (.w4 218218004912475710 120546162081071170 166716570968462718 68754508790042694) (.w4 240040596316686238 413840669779233970 159538010038152130 218254572226293478)) (.seq (.w4 90571233353732381 146159160962912282 106329695820386034 240035240702971262) (.w4 200482637432556722 68754508773535386 152641834562684830 39478060761593734)))) (.seq (.seq (.w4 166291351974903814 297171821606809730 159530648555693314 145032745697872890) (.seq (.w4 422002241547340734 134619868138639894 132226115246426342 69174590890773042) (.w4 426517849985586558 164596966067475074 68611623794315818 146866894556436034))) (.seq (.seq (.w4 413840669779233970 164641964657552322 156725811618455165 145466464611541094) (.w4 95354109129462342 88596381434840994 413840661189036550 146872585171185306)) (.seq (.w4 304920642057776066 29908428283904002 166426647823850742 103662126155379858) (.w4 151235309777126578 499550942727308794 393434919780684406 166718143253786610))))) (.seq (.seq (.seq (.w4 240031495280991006 193729634916707994 144330402583744570 106330645085882598) (.seq (.w4 68611623794315078 114351320329685774 394147965554067354 468173706110284794) (.w4 342674887300916743 414378989541207545 468167392527234042 135931516714389263))) (.seq (.seq (.w4 233949389121199849 468590880429552634 469057177459143687 176815775645242281) (.w4 469153796241994766 415013956382929943 135428779290726149 468167396562416634)) (.seq (.w4 133116766944661267 468274231765709821 468450147183858622 178003169819669507) (.w4 415645669886078497 468173731900142586 415858381313844767 343447351244697133)))) (.seq (.seq (.w4 468175960920929274 416562068756278843 417053087719304777 468175986759283706) (.seq (.w4 343941524697296467 417754550368020017 468176008234775546 418110181129629287) (.w4 344566903189870357 468176016756552698 418391656106602095 418601247335853685))) (.seq (.seq (.w4 468176034005365754 418954606060547711 419164214469144197 468176055480726522) (.w4 419658293502979731 345415515713119825 468176068296946682 420080505968438943)) (.seq (.w4 420290148735725221 468173800623944698 420643455922382431 345699297087270581) (.w4 468169930788942842 228114571672983627 345840051755495109 468173813439509498))))))) (.seq (.seq (.seq (.seq (.seq (.w4 421487880853300843 421979041545662157 468170154198283258 422191568295729435) (.seq (.w4 422258214419900013 468173822100616186 422613780761192051 422823500835532525) (.w4 468173826396107770 423317468203624055 423527209752145665 468176184333808634))) (.seq (.seq (.w4 423880418157571851 423947077165065849 468173834987090938 424161893134542463) (.w4 424365956735507033 468170514977764346 346897011955505771 424793885802049317)) (.seq (.w4 468173847872779258 347319224420968075 347526646757926545 468173864980689914) (.w4 347882174374913691 424932282533226145 468176227284792314 425287793042435891)))) (.seq (.seq (.w4 246333192879807213 468173877771351034 242469795498600103 425632847533775685) (.seq (.w4 468176248760284154 425991480484867911 348229406486766385 468176278752965626) (.w4 426976642904272739 348373506934517613 468173890751280122 427398855369729715))) (.seq (.seq (.w4 348654994796130169 468176313113097210 428102542812163971 428453167873470345) (.w4 468176334662251514 348867336794320791 348936517017481125 468173907931673594)) (.seq (.w4 429509917697025731 429719848218341297 468176373318136826 430072867650973627) (.w4 349215904640083981 468176381833098234 349430286748266435 430699586093128693))))) (.seq (.seq (.seq (.w4 468176403383825402 431198767558864855 349499535690379237 468176424783033338) (.seq (.w4 255417644439351275 432107162840145073 468173929483973626 432324667466753751) (.w4 260269481287034585 468171206314669050 350133974190693615 432816167451439113))) (.seq (.seq (.w4 468176467810300922 433169092397674515 433379134584729625 468176484990694394) (.w4 260765669001834531 260131303599190057 468173942208705530 434013517328590563)) (.seq (.w4 434077513446923465 468176506466186234 434435729794052151 350625530086502461) (.w4 468176519273362426 434857942259511363 435068035984601161 468176540826842106)))) (.seq (.seq (.w4 435561629701943383 436053228467859557 468173959552414714 436546792121345779) (.seq (.w4 264212776660840569 468176583617393658 437109742075293823 351047824155947145) (.w4 468176600878134266 437531954540753039 265760919097520277 468176613683606522))) (.seq (.seq (.w4 351259874098589851 438164350922731677 468173985324184570 438376379471669003) (.w4 438581439491808761 468176643909334010 272306143057719479 275049636278644925)) (.seq (.w4 468176660936897530 281172604832362695 439571773050925257 468176673975022586) (.w4 439924491845021907 281664328296116441 468173993768367098 281454079809333011)))))) (.seq (.seq (.seq (.seq (.w4 352033076768747741 468174002423837690 440487441798965019 440697707317506281) (.seq (.w4 468176708335809530 441191129241399539 282227321199210753 468176729663058938) (.w4 352385774006481159 441677801674579577 468174015392232442 352807986471937831))) (.seq (.seq (.w4 353018295021809937 468174032489526266 353370936425883447 273783097667694873) (.w4 468176755424998394 442598504126263583 442808834067345701 468171837844861946)) (.seq (.w4 443161454080204603 443371801200636213 468176789942678522 443865141522641215) (.w4 279553386229870921 468174041011041274 353652411402856255 444494969508276037)))) (.seq (.seq (.w4 468176828598432762 444991041430532451 445201444383830377 468176845778957306) (.seq (.w4 445553991384478067 445764411517120889 468176862959350778 446116941338423683) (.w4 446327378650411401 468174054051263482 290883491537921867 446608862217056657))) (.seq (.seq (.w4 468176888729940986 446961366269342107 447171829350347169 468176905910334458) (.w4 447524316223287723 447734796483637681 468176923090727930 448087266177233339)) (.seq (.w4 448297763616928193 468176940271121402 448650216131178955 448860730750218705) (.w4 468176957451514874 449213166085124571 354141510574090061 468176965953238010))))) (.seq (.seq (.seq (.w4 449494641062097379 354280302442258489 468174071145411578 449635378550581083) (.seq (.w4 449845923233477101 468176987517203450 354637573822263799 354707393990177273) (.w4 468176996018533370 450479803481502207 354848144363434501 468177008903566330))) (.seq (.seq (.w4 450902015946961419 451112599283380753 468177026173088762 290742754049438235) (.w4 451534824633348637 468177039058383866 451887178366366247 354988924801462829)) (.seq (.w4 468177056148337658 452450128320311863 452801496388284989 468177077714269178) (.w4 453153815762743883 453364467816542801 468177094894662650 453716765716689499)))) (.seq (.seq (.seq (.w4 453783686689400685 468177112074925050 454279715670635115 454345056094855597) (.w4 468177124960351226 454842665624580727 454907950213702009 468177142140744698)) (.seq (.w4 302986915547755143 455334852783059593 468177155026039802 455687090555499155) (.w4 455897819916350105 468177172206433274 456250040509444771 456460787049640617))) (.seq (.seq (.w4 468177202271728634 355341261264695999 355411296180318913 468177210767553530) (.w4 457516677905822407 457727463099544269 468177228042712058 355622736241668823)) (.seq (.w4 458149688449512153 468177240928007162 355763473730155235 355833547300090597) (.w4 468177249422652410 458783315302200043 0 0))))))))
def a2 : List (Nat × Nat) := [(1099,2821349194680145584564271831826582638596317229),(3560,304927065169853861246790430075831628193837),(2376,304927065027763085402583408696212565655557),(2799,189337539402299413368185231042234838736761451593203716),(537,560824225067221021622811599906123881218186),(3058,50424304469499804791216790585541991369265579016222),(2800,2821349197006558325274072825807263739614453832),(2433,8043744303011894837332),(2434,256200840757460),(2942,8634112179761805312100),(2944,264998007652580),(963,152938488262285144490459258),(965,152938488262285145564463226),(1978,18521648078517100527798),(1662,18447861101122616459444),(3329,22881055),(3332,21996313),(3330,22586141),(3331,22291227),(3333,21701399),(2948,1954662305917984818),(961,152938488257772199014252666),(962,152938414470795904176046202),(964,152938488262285145564201082),(945,151729562420140972038340726),(1262,23743277),(1263,23759663),(3328,23175969),(1264,23776049),(2952,300182379643085),(2953,2441079656332083414),(2439,978044569944073837394556870798),(2954,8634112179768919687368),(2955,1053968771273375949),(2440,128657491861639),(2958,128657491861642),(2959,2441079655526744202),(2962,163818894430288455929553084),(2963,238606506967219),(2964,128657491878093),(2443,116973018794111988341006496),(2444,9391305356553519739771447055335563),(2968,17784760093140659683542),(2969,116971875019411077656338574),(2970,2459094054841565398),(1477,18521675100114864750774),(2448,634355127805738908725438453723460004823070),(2971,116972465310716736015032426),(2972,7637875387255447986314),(2973,128657491877961),(2974,128658162966666),(2975,34495635529),(2976,119861130461257),(2977,125359024103497),(2978,34495651913),(2980,295784333131981),(2981,70730646976668089724764294),(2452,4827792907501578163246596751474734),(2454,8412697199992295227592),(2983,4422090228535620705497281092173854),(2984,958242970551602652807460601968),(2985,119860996202634),(2986,295783259340938),(2455,69521278372144197226004614),(2988,14278793336780563538065),(2989,626470505739640462625935024204),(2456,958242969961365408489525158033),(1554,18521675100665761546454),(1620,1252872095844639912462271357050),(2993,2423053157019762767),(2457,256201176285339),(2458,9298154428528393289884),(2994,1067481769984106696),(2995,4624901927640143140434021135204356),(2998,238606238515379),(1606,18447879115521125941428),(2999,569521334739154296945402044421),(2459,77435928687223987881644846485435695242),(3000,238606506950835),(2460,2098801136379789471),(3002,14278793336780563538062),(3003,1139548708327235722),(3004,145692754777596522900799702),(2461,46590561321659410371762216622469089747243310759962),(3007,9334984859131586125962),(3008,4888635187574727484529258385195120),(3009,32348389577),(3010,19259333170784841285718),(3011,2170875224166006959),(2462,737773714646668673387691890755067299586124),(3012,1743021714089656534),(2463,2098817629188514004),(3013,19997423636509351338172),(1686,691536851526006846761354095137571267420284),(3015,1361806889112049834065380081740),(1690,2251938368795353293),(2464,958242969961297828103614210144),(3017,9107411049269501445986081024688182),(3018,14795216601351663468623),(2466,2098817629054206111),(2467,992893805786184128373858615326),(2468,8133803388162077184113270150250526),(2469,18706151535955781722272),(2470,163817492302072075626193036),(2471,1112508968554045574),(2472,31274516697),(3019,958239341818694365913870999705),(3020,10061268614082550130117030832373872),(3021,5687346167461435865839045769558523861102215294),(1723,18669249055454729683162),(1750,18669249054903832887482),(2473,84747736965588675367694220035565543550),(1722,18669240047704578146490),(1745,64306536364766383903092531856934338684),(3024,5687373392709245525055896424182730121461227679),(3025,10345222349138320906807845320138942),(3026,5687346167461435865839045769545008662764306558),(2252,19915346276955164951592379048603162816548861878298),(2474,1332089376550513432235131224094),(3032,15705260233),(3033,72846414721430532899725450),(3035,8302025735598977048714),(2475,65894353330337222101631110),(2476,42540184510205380881505809792576307312),(3036,13893214281),(3038,1230583734307114907146233684044),(2477,31274516681),(3040,77379554422527270025511046),(3041,5192928279894620409171453668737162),(3042,631416523462249830790819561614),(3044,510093261013322273992542838863),(3045,348489191467012899755244198645497922142342),(2478,1341998337510676672117621227596),(3049,313096003330529453067482438272524554944646),(2479,1111736049557715743303087112222),(2480,64306597150093961284396120699359576160),(3051,7416460415175270588554),(3052,116972465432315576429445293),(3053,128657491878026),(3054,14631379082),(3055,129666186547290677213528240),(2563,1257900018476004629036813598933),(2481,740531866307619035821888844422810952786077),(3056,7849926417178019691825439088115832),(2482,1111745419987426069160555520120),(1789,5620468396639291704945503086401163096285814921),(3060,579418507233491526080955236396),(3061,675201973269600871534048328168071033618544),(3063,5192866378962577238664103142146144),(3065,633893310382804290895428534368),(2483,992905291061302011338750681184),(3066,145382775627121064364343408),(1814,5687378799676425384104034658052808263310254206),(1836,737774711932818216837114674497045992521852),(3070,633902377178823403731535609990),(2485,18337216654480449470560),(3071,633896030576533852257055383690),(2486,626468692572271969566821965963),(1849,18669249055454729552058),(1851,18669249055454729683130),(2487,626468692572271969567627403403),(3074,631420452471154570035662807178),(3075,77077655090082835328360587),(3076,77078356066357636291321995),(3077,7849926418991666729716407344783535),(3078,8043685745777083416721),(3079,300181305852042),(3080,1257824460501445101492238655626),(1852,2251938368795353289),(3082,347129225073860120325003951791203228368926),(1848,83751546137972809222730450593973469398),(2488,626469599635652634504915951755),(3083,1230584338770024714460955000971),(1842,91721924637443321201875022951206076602),(3084,77078356106899928676122758),(3085,579425459294819569546793459851),(3086,958242063967823835084983869593),(3087,8301967191003716788362),(2491,2564891987522399774067947879848781932238299166),(3088,121203115383557580427214988),(3089,586685685156078538702008998712836164247582),(3090,1148555907447611530),(3091,633896030576533852260075307104),(3093,166235934300163188049961130),(3094,148102305165793437263700106),(3097,19849755082487365713999),(3098,71335257446913346748629132),(2492,9452613100268014597008342608052248),(3101,76472860107356996577607820),(3102,116971137082083137734156428),(1877,1366751697650504079932306579486),(3103,139035804245046187829330058),(3105,76473229073763668159864971),(3106,626470506293123856779554955398),(2494,626470506330017345476796981387),(3107,42540184507729500581565112607307063434),(3108,302381402980490),(3109,1228182203867534825626856456368),(1888,151124767383362040745107609),(3110,4158364439162714025546491496579151),(2495,1067172323763626379007774220318),(3111,633902377806039724935137714314),(3113,1213253177223815127092350238826),(2498,10345182735057322051579575505641631),(3114,10304097980428945238215472937255036),(1918,7849918985608369106805190030499964),(3116,691495811307356267914632636999821910466698),(3117,8681455680630268681008455810687114),(1934,526799477963773772643740336866113417896062),(3119,579417902770509653474876162186),(1954,581894387939305636029189619851),(3121,34065260650771542735110383697495425163),(1997,2654107219810878289038133726799315222477758494),(3122,163818082669940029443645579),(3123,8634103164872680865959),(3124,295784333131983),(3125,32348389609),(3126,631425893301502184814877950122),(2001,67405252318896233794216075),(2500,9371954918371161178270),(1999,596754201956417285076603199564),(3127,145382775690175307169767536),(2501,1366756835954280434713444704413),(2502,9736710446947329122415701866578016),(3129,19997423636509686882492),(3130,626473226449973434744122196092),(3131,42041724011790873538269205583806038192),(3132,628935202590229410371118686272),(3134,84415755007608615309944865829940854991),(3136,1361809609859357371769401458858),(2005,4422077862736787110581815066320942),(3137,2854823456498114515376837577858815156426768480),(2503,5192925808548530269886165368143996),(1950,526799145900166216934134020971456011542697),(3138,155354605394079195085848660),(2505,9736710447248970240972202540523616),(2506,321802019260707343903396495213001819758309458362548270),(3140,91388927949901465999033528856328896588),(2508,163817492302072075626193050),(2509,105400324400457291228719455878402676568705982725235120054763669350449206755340),(2510,1341995012558758769130829201548),(3142,5132068672589413411896835391438972),(1945,11277653641706419993498947881205974),(3143,11074775061496139906830946907816075),(3144,80094709241918154360025121583239872652),(3145,10345222412909489986925951049916575),(3146,77380661200141849503981706),(1998,91389597313992691432298783832309981323),(3148,298002146730090),(3149,295782386851979),(3150,77077913312974669870538911),(3151,1361802959623498212707486761099),(3153,36377215177),(3154,2423075704592261325),(1986,152938598951756786002534586),(2511,150218478968625027775438944),(2512,4564039869543389157721824165986320),(2513,18337216670974734991561),(3158,9408979012006144196742),(3160,579418507860797925874174402699),(3161,958238435603976531004370534542),(3162,328070753989181213708475455241679172354182),(3163,1096890441452285995687955742854),(3164,9408979020804519436458),(3165,1260298526637956191975512842410),(3166,8701785142233090587659203427827824),(3167,116972981972684183537320109),(3168,77380144718337629805207690),(3169,10912567778149093096801120472613018),(3170,162608086745506093324157067),(3171,8892263001363362193546),(2514,626470505961068943305971441760),(2066,958241761994713433098971201670),(3172,60754979512219576518664222),(3173,328065436204923224935027471413504232177668),(3174,505140291672102224779975729162),(3175,110511590187163),(3176,60755643658057725162692638),(3177,2609497559313575788163482902083190002526044170),(3178,10345182735057063774626401815355530),(3179,4564054728450638095174954787094662),(3180,579423041332567437537111523463),(3181,2441067556938948763),(3182,8707795560624253182090),(3183,348489191507619813155160527061944384970864),(3184,633901773380122483859924672650),(3185,1148557010046394506),(3186,1257824158270084781674665050250),(3187,1332099048916508247918789369990),(3188,295784333213834),(3189,10913075342935482099453514063372364),(3190,1022600436170588500535073136650),(3191,5172527018072341687662480656007307),(2515,1341991687680735968967139762321),(2516,76170591772482037993775196),(3192,1027552196327707495390061355018),(3193,5192928275057847142988869939576966),(2062,84748548264450213076234380275797967066),(2517,10912493503862097777777011642712094),(2518,77435928196989152858531970425499533342),(3194,10993662761798312319413457494573195),(3195,7849923942506866972213512888606895),(3196,3126671079225335962929382360518600365372198063002189119612),(3197,84747736965589582246539889691054915710),(2519,653379533528818039766294328273117694361696),(3198,2854842515468065410221024908692873326047199352),(2520,686086688452699546809324699698821141561478),(3199,34231677828997447490160963075620028550),(3200,145691205156480800938860680),(3201,2170874124788670694),(2521,1188563287017768625161054183569),(3202,1356927967953178325625116925996),(3203,8681497770591198551064581143404682),(3204,2522148295968940205),(3205,1341998336772743849426795470988),(3206,512569140833692668953078407302),(2065,688805952547814553808761386692666597826705),(3207,149915694016813669670854794),(3208,4888645092908873218867111073505356),(3209,740539178765961999570656538750240046030982),(3210,10304090550067519474017603979419786),(3211,1139548708327088266),(2522,15090585193907941015709),(3213,1111737258483535357932261744670),(3214,34564086205327257664495641955931349002),(3215,68957921530146871812346967328812007434),(3217,992899246247736497454439284812),(3218,64139997390562706002875295081694314542),(3219,13624746139),(3220,110513469235355),(3221,1156313376837268017985147445360),(3222,11155956700344236550622812174401582),(3223,7416383847383461666955),(2523,77077913236405777610301578),(3224,631425893485965118652804456623),(3226,626470505075472091086796963980),(3227,133595711812223756200657053),(2155,579418507860730362531834593419),(3228,579418507860653792542076272779),(3229,579418507860676319337111453835),(3231,39282473076066294380264211475420752684573680320646),(2142,289610893209849136985086534378936345503219914896277562),(3232,18964279845050584743941),(3233,18964176221570043904079),(2152,2423219187772121167),(3234,77077913344496566579486865),(3235,1743033260505440457),(3236,2301479614299381961),(3237,140204578513083),(3238,631421661765945095486675738758),(3239,2170875224300314852),(3240,631421359829656111957335826571),(3241,631425893227634132729617293457),(3242,10345257080066293224504219894554799),(3243,168049581320055153510449328),(3247,626458415300708562836313481355),(2524,1096877443654830021683329466507),(3248,8417769499897862532030292793843722),(2525,197484252071579045473081591824039587979720579055165907492326342686),(3249,1193504166289072727997503889550),(3250,70729798322836464964157580),(3251,1022604366544687408674696691851),(3252,9335065931073852121245),(3253,596759038286943606491131158703),(2526,9261351021718497927355),(3254,139105066885307),(3255,140204713140425),(3256,1188499817268455146819882844233),(2527,2301479614299250889),(3257,990420041106639442466953109642),(2528,150218478833515390828200144),(3258,1230583733790529510235406688332),(3259,71939130002354159679299719)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 459134876637803249 468177270993695738 459487002744632063 459697848066061061) (.w4 468177288174089210 305097977875051279 459976161946838917 468177296764285946)) (.seq (.w4 303268390524728087 460257641218516873 468177305354482682 460612902652523295) (.seq (.w4 460823782332642085 468173607388165114 461035115117979051 461246007682609969) (.w4 468177339715138554 461738802560414527 461805225309447581 468177352600564730)))) (.seq (.seq (.w4 462161015025873739 462508929931093421 468173637454509050 462723964979815879) (.seq (.w4 462790980433422277 468174616707314682 463005439956789591 371455550241452905) (.w4 468174620917216250 463286914933762395 356534211084888037 468177395452195834))) (.seq (.w4 366037310389662579 372581463033197429 468174672457872378 463709127399221643) (.seq (.w4 463920101565739901 468177421322007546 372792709837009803 378631542944902533) (.w4 468175621651280890 401643894976720127 407482320035851273 468175716167431162))))) (.seq (.seq (.seq (.w4 397984720276073815 410297104162696233 468177511466382330 401080945022776287) (.w4 398193641509432325 468174805625713658 402488319907637767 401711979934067625)) (.seq (.w4 468177447033877498 386444246220190627 385668168254565533 468175497103782906) (.seq (.w4 392495958225104011 408467370785188769 468175454175343610 398969882695478371) (.w4 395942009199471777 468175329609626618 408680769401039855 388342412461550965)))) (.seq (.seq (.w4 468175471336469498 466946089634409587 410156319429700605 468174792751952890) (.seq (.w4 411214044193794555 408749262373727525 468175149232927738 392073745759644487) (.w4 400022962570078989 468175424102708218 411354781682281543 389327244167556161))) (.seq (.w4 468175054725559290 392214483248130799 383275321714879357 468175402612274170) (.seq (.w4 387429408639593523 395519204028918393 468174779853419514 465538714749544943) (.w4 389610827973211117 468175351078564858 389540470966889475 465607203374312737)))))) (.seq (.seq (.seq (.seq (.w4 468175071976469498 464694289818626815 409030578436648081 468177507170235386) (.w4 404177169769477083 408891850992989153 468175127758222330 400517995068828467)) (.seq (.w4 411985949727992869 468175540077966330 409384456843472051 465747455531363165) (.seq (.w4 468175613142479866 388696046035971319 404527176377773385 468175604495528954) (.w4 396999557856668911 391581157105153009 468175754807325690 411917731636227451)))) (.seq (.seq (.w4 405091878677853097 468175458467165178 389258995989916775 397208732494015729) (.seq (.w4 468177429849814010 393199645667537811 393551400337748901 468175342492300282) (.w4 107884427116983291 389327166547498222 186832724602850566 71568549974114))) (.seq (.w4 156712226535055530 140810844397834874 148693174512064446 36241572020819142) (.seq (.w4 33858844448821883 166296467367727114 146723390873221002 187538413484443738) (.w4 132227812115681922 478908921802590114 149676344143843957 243267362251913099))))) (.seq (.seq (.seq (.w4 500266015377307526 166718817525239878 144332051866784030 84796422004479550) (.seq (.w4 139126461231996426 187123300695217730 80154107866453198 68611623777013118) (.w4 270616021771038194 270570452230019373 68473166938445038 68190966094956438))) (.seq (.w4 120125169529456526 120545367555247858 147575885955794850 216257639108423514) (.seq (.w4 22166762435051586 334755310885482054 36241546256909250 110697681018782394) (.w4 64680125693792262 308294687558534238 159812243772474186 36245815454147882)))) (.seq (.seq (.w4 334780943273109758 368702938845226341 107737311222107065 439009900834393842) (.seq (.w4 495292629681637758 474607066525535510 500148978219157978 147574885394494409) (.w4 149398902259652162 68754508810621038 68893107342215070 68330140204604070))) (.seq (.w4 486186820412354034 416802663848411398 46236734019016154 64537581231612470) (.seq (.w4 180923566889698686 143495052915704202 344292265499497954 442981786771592438) (.w4 80715472998438178 167701346790606754 24010603760292822 71044170875278))))))) (.seq (.seq (.seq (.seq (.seq (.w4 414590107539412662 234231499325514041 338302172502889942 234856390433777813) (.w4 194294757909272353 223668289283227990 264486855451022814 149819327818960274)) (.seq (.w4 151086317422973122 21604370555408554 363464070617303110 4574842534301842) (.seq (.w4 208371337208729610 146160080057604262 379363803324023126 144330776174867282) (.w4 413840678369429550 320111787559424670 145320534348599266 40477307383775726)))) (.seq (.seq (.w4 9078192938227090 500714243070559254 139133243138314889 146866894229407650) (.seq (.w4 413840669779233970 223742861845139426 75228815780155689 167701346790606754) (.w4 151470954284913610 73120660864578278 68611623794313306 68330140204604070))) (.seq (.w4 178249146588802546 429331495914608419 416376341305963466 69317085313963586) (.seq (.w4 178249146840975278 311353336712335330 394277729580549186 210057528360109374) (.w4 144326571366744658 462258188260278614 147572797981393002 2723304677912122))))) (.seq (.seq (.seq (.w4 20905926394089446 65804595370754306 193448241191126534 13731952416626046) (.w4 222308887662574 195142090656120982 52294025001894598 193449121750647750)) (.seq (.w4 3733948110017918 329290957272323170 274794402134428497 157135456953509114) (.seq (.w4 145455151389938318 413840695549823842 421731461074326174 192885737901986762) (.w4 22456406226414251 166706666661153694 61865312510478082 102529311163622650)))) (.seq (.seq (.w4 167701346791131058 52285014297751250 186834773604766266 147573150167798858) (.seq (.w4 148279964330305086 192886167503835106 25021992158702110 104639007907317789) (.w4 338687877431366274 61865209431262978 118012393477317882 68754298206622350))) (.seq (.w4 126888269768099742 421732513272498098 151646239314874518 200486309975233082) (.seq (.w4 186834713222001978 147573150167798858 148279964330305086 192886167503835106) (.w4 25021992158702110 1337249018478805 364593419353526522 24841324223861106)))))) (.seq (.seq (.seq (.seq (.w4 182612459924030150 262418462670787662 186834773332800826 151649598101198010) (.w4 68192757133813310 68611623753549710 193449117476662770 183603630780650858)) (.seq (.w4 146441722606071646 52319781967564830 147854625245047669 434963456453585382) (.seq (.w4 68754509024539690 68330140204599198 192886631379709426 421725486994886734) (.w4 178248394974375774 279970916755640386 165722878933665066 250175057202581590)))) (.seq (.seq (.w4 198234870799995498 129130680752475306 69317084991915938 178249146840975278) (.seq (.w4 379362381839799674 143064182058587234 74101033409937746 129839079902874074) (.w4 190915464725205346 250173695677509178 68611623787891350 192882804471171590))) (.seq (.w4 126888270025920590 167701346791131058 143064182058587082 455927959646340090) (.seq (.w4 250165496339961022 24840933381843026 69174590916202534 192886167523241458) (.w4 143064182058592798 35397073933373470 36100276023264250 324199140629578443))))) (.seq (.seq (.seq (.w4 434962142193592806 68754508810759738 69174590916200350 413840669779233970) (.seq (.w4 146865455531627166 426658565989673502 146442796343038070 373874104236212562) (.w4 269591186926275322 146027082182504282 133774468357892178 114352338235754386))) (.seq (.w4 69035369496774554 379362381839796134 69174590916210902 426658565974863346) (.seq (.w4 146442796343038070 466730860905562450 143064224673245906 466796504471376542) (.w4 466756917388453113 11893410868168142 426650164896269322 248015406712819830)))) (.seq (.seq (.w4 200490888365155966 434953711426282494 161789861288555562 212865308361418) (.seq (.w4 139133251836518126 69035369497036706 193448795583350694 379362381839799678) (.w4 148279964568458338 145175188317999074 35397073920656326 36100276023264250))) (.seq (.w4 186842298363971023 52288995973337278 126876939612917790 167701346791131058) (.seq (.w4 144337871572374474 146441722606071646 149253662301455342 85167101651430) (.w4 139130090646349210 68472277809694626 192885845629929366 405383710))))))))
def a3 : List (Nat × Nat) := [(3260,1025081455327743896359269539990),(3262,9335137979321101426845),(3263,626463553751941749675022975115),(3264,626458415337602050983732584587),(3265,5132029046417791220389978716717114),(3266,992900758069062268953138946190),(3267,579418507860653794191343714443),(2167,318538693370743871537756143765411310166058),(2529,4888600518301086329805349875490846),(3268,5192928284428129184762904580579498),(3269,7849923942506866940683367694688431),(2154,40047760293941991665946075234428878987),(2530,8265145767599778939038),(3270,631420755329807780499055567007),(3271,297984765944009),(3272,631415314167490829988113145998),(3273,295782117621839),(3274,2636212634269589677336423159994441654703771875647276040236),(2410,2486127199021441225),(3275,5132029046417680503890142572003386),(3276,21595853899936661636680939128853956804590149584039081740189740),(3277,2609500284231453957253115128588748318715838492),(3279,1361811120647489813308448784550),(3280,1052326110826144744583667728550),(2407,634355127846779098722433721230164204044426),(3281,169259023571924507858165919),(3282,9113745540083474825350),(3283,4198800489632983446397425356472327),(2411,84748467132334406717090464851683623038),(3286,1111747535939566219696268648635),(2417,5665078054477874481028170756174220251217764476),(3287,1341999848852333046803400327307),(2545,163818783574148988890488977),(3288,10345222349138136367302366220214410),(2645,4158203475823708332413245423173645),(3289,2954982185738597653358208181389434482258285283547114766474),(3290,84743457372209335782287147734018375806),(2639,626466576952150701509052055628),(2646,191722073214727574831757254063864385260600659786077327852459884572),(3291,596747854394793461181047971884),(2553,347128062080528114701222276751291302912145),(2533,4564091870884459153440335123947660),(3292,1869122500031750279),(2600,133897869565727209365659807),(3293,10324380386405302909440120569151696),(2647,79758872640711921062793254683748704390),(2658,1027567310520210134081050247264),(3294,1022609202911927059404786032670),(3295,43938868651737761591723580062586477511172252811294),(3296,1342002567865525037241153568826),(3298,295785473843387),(2648,2278961066339688651),(2913,404113791553244571394525962384641540931781472933691422),(2690,1188563286907088160718796873873),(2879,2854834346697194182755482672120532727145545867),(2853,40047739964483714459963541385993371788),(2818,4746596416395066254403533693657130),(2895,35228740854704699845751220816915341451),(2901,223800723482417800400203853907661231781892733328739727331686440992),(2827,302206967507932257284200976744311367540875),(2826,21376892507617830883844034680530883141102415741062),(2915,23295291838439849232472470720142427997425011613830),(3319,46590739504390448335207537721497839448338997919790),(2849,84748061484143240673280181996690161790),(2817,76775423243321471708790856),(2829,539804426529815714993544503435),(2689,10345182735057322051581224773083295),(2859,42374274372412827914097318856072740894),(2794,318542182289999141789946507162166544621622),(2854,162609156841317651258400910),(3304,10913129870930629506391287488962702),(2745,631421359792762623809916723359),(2855,8742297957077157092812040294203531),(2740,5192928282311365144665001672392838),(2850,981897431259390123),(2788,579418507860730365280613662859),(2792,304927232540441527948788177216593112162400),(2902,38884584343481329206890421102130069643),(2840,9335034399827804135562),(2834,42041724006837299365118876646800441484),(2856,4158357013033635574269031153238155),(2813,958242062861028201159931961484),(2811,596754806825164485707078705291),(2903,180359352502177488199083449192468099357562869541593164),(2909,8892330562505940770958),(2759,626468691908180169116953714827),(2844,77077101611199430376145034),(3317,10344660321640107016543906469109898),(2815,631422266450283396126018224267),(2914,735052286580232863703044731091510715621515),(2686,9736710446947329122415698645229664),(2921,347128892645072625777695844733222598565942),(2889,81424992017092252290588334855638343853),(2904,5172564156878093839342484138893451),(2769,348491518001438154287108893944618565623813),(2785,190835396216246953456040566075213032593297749775335454),(2755,631425893264608696667458846890),(2842,11115391882951391989964724633853982),(2833,296760621786401668097796494611983774122126),(2922,19001829684686255206934295947392775531807365070864),(2832,1022614945125314472732053971089),(2766,526794991494732303368001454034634945970266),(2747,5192893617573483556567953290936459),(2786,328071750991312645592827476260702634426468),(2783,4422092718621610750967291699101835),(2723,70730204146700831169249324),(2828,119389468431234453455741082),(2752,38884077241147951996506939551665717387),(2718,212281839989904905865126994468693714830019654746841975461140332576),(2810,1544935863266303486920823382131414592337444234347192074256),(2683,79763131981392520170829412648577278048),(3307,1332100560627176074070732300378),(3323,347129557380873915790072830716545628061754),(2768,8884770012709479862585359523299382),(2816,1477503815515261776936685282577087459633106509884754985019),(2767,42540468458984444738213949144001724420),(2888,163818082669933432172527756),(3308,76170960720875961273934028),(2751,10993623142881315037808847177883801),(3301,82421912924799255923992441292068348074),(2852,334876733147764151058895735557632587546678),(2906,348491517940618170131984586168740599120042),(3318,46590739504390115683395234322948527097976489099288),(2871,7849909084505795895133742814396598),(3320,15828360358722482282632),(2905,21377026342022902318871079648824865618828072402950),(2764,524949142479335459936545652742),(2845,8417831402038536536382723752861836),(2825,152938598938236639459647674),(2927,589317795864679549111572217929),(2860,84416241265503681913438000853192229021),(2908,9350817297789381066831195104436348),(2775,2609467614963950105232884141483014004998758410),(3309,2459104500470489293),(2877,958242064152539005142095700080),(2761,626470505296909591060782899339),(2898,1342004383172986087967490171004),(2874,69135671116181970021508800890104302408855163520668988950301711785225926674970559363727390),(2875,89728082628908853015734883767517380685),(2820,735052452896021328741599705591984089006200),(3324,20292571535091969925296),(2782,8412701699743094997069),(2910,5731619585613061673776555882343192009040584749),(2926,328071750687022028851261206270572697313357),(3306,24207189541151474296766237842979657806640416787416243758039094),(2878,1361809307480301468082654011561),(2841,581898921484992711882544627850),(2765,62569032396486868179435605),(2876,162619486923376602087342164),(2822,162609931717184578347311238),(3300,44032465154315052248610499019615535826944398590086),(2793,1067173835511295812136269332559),(3305,5999567491938611473102753213351188837482741839),(2796,318541517980269581640900040957013814657103),(3326,4422092718621647707505833901392011),(2814,84415592713668556973853345351678009482),(3327,7849918981376538451360722327838862),(1182,1671620783630301488755419873803903250230356820064845218552700851314717),(3554,49693687462112687661755384596861934304363192844353),(1922,23112470321133524393842990824876260420638145773640),(1536,359221761305304509930431966199596584579636077467525274),(2378,102031327032476864974890857322335898784481594558583264937469255694),(2619,85405495192080131376114494198413385742),(3373,1094415467366896479336192647327),(517,4746640982236554319566177903435916),(1180,39216789962571724405851064278942097547),(3553,1376663679633849683539450470550),(2707,12706233318562051684727798296536634575052781604783898709172235),(3069,699644309139156179815049398041791489630225),(2556,319900985892676185678689889273395703676941),(328,430832452963529337590975291399),(2945,22931901037603776471973581760040615942),(2126,658625811570982872080493674507),(2403,85404480935412035405844569553608228870),(1668,85404480935412035442760581196722421774),(287,10425411099621682908357070736703494),(1380,91277699675921906214887438),(3557,1272635609313722502367917891595),(519,345764273507738923859292657966400166559755),(1480,21742345987253600805405991821073060899312864722955),(3284,46953349592731678298305124491800240406081583702027),(1589,81000834017453136398098436),(1492,777464127550977769636802846731),(2286,1272640748392311634095185051679),(2339,2535566143503549167738661254602763),(2779,3925278277020909666045074487684842315348959243),(3316,5172509682377766205228038608134155),(371,2535566143503549172242260881965067),(3092,2127900033683853795376715319621007494011056912684719441278535660961308347621245937403076467220484)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 426658565856899153 149398283598499958 458464271150978118 34129994268092594) (.w4 51722661610983486 474642206871463442 200768553643610138 188663106552934690)) (.seq (.w4 71567940234850062 158546482589152298 164464208541323806 95351944107856462) (.w4 99573866871983790 68330140169472866 379362381839799674 126888269843599366))) (.seq (.seq (.w4 167701346791131058 143064182058594002 11893428151456714 164488535128605690) (.w4 363174130686693633 158131275262667630 68753508057682374 178249146840975262)) (.seq (.w4 148279964529005930 36385109792460770 300088603721532410 95362295286666826) (.w4 126876939612915758 167701346791131058 240989703504991178 68753117270706154)))) (.seq (.seq (.seq (.w4 178249146840975262 190916224956174306 272972090655414335 76006061049038) (.w4 8381553735833810 146299902781231386 186974364130814578 93534305635472574)) (.seq (.w4 68190798538016674 178249146840975246 379362381839799674 41030580643893254) (.w4 149397209861533534 35395841279725634 164453350756911630 151652652060283079))) (.seq (.seq (.w4 90569184558655038 68611623753548794 192886167523241458 148279964529004622) (.w4 52285087309434850 37797358284411458 51722661657258162 138279528101652094)) (.seq (.w4 200486125052172222 466760383794586622 150530862220128330 35822628002533750) (.seq (.w4 36381003713286722 139123042497397762 69035369497036706 146865455531624358) (.w4 126888269843606046 167701346791131058 143064182058594002 121540051165221834)))))) (.seq (.seq (.seq (.seq (.w4 413840678369431366 52323527296357022 165451930842501785 414403130229330570) (.w4 68611623794323002 413840695549824534 186411169326895774 167517815397356734)) (.seq (.w4 166990079125822534 100006652442153118 206675838723754450 107740291968607822) (.w4 91128617183022830 93525080074824326 139121470531111886 68190016853968802))) (.seq (.seq (.w4 143064774752143246 186833476252013930 145176158988218066 109998116587016350) (.w4 67063416959210070 186412243058888674 110001526885945502 165451930682725018)) (.seq (.w4 200068795843678858 69035369681195586 143064774752143270 186419673370006890) (.w4 421129878969979850 153909489487520946 123369411569854830 472952936124711022)))) (.seq (.seq (.seq (.w4 96056314512881034 52288463127253030 342631997685436514 82688718466127370) (.w4 68611623746735790 118995631674821810 167701346790868906 186411285258245066)) (.seq (.w4 149680205386814650 138671698326130818 139123571047084702 69317084991915938) (.w4 178249146840975278 344987788248027106 131523256822860570 187961141640244790))) (.seq (.seq (.w4 243410595221937098 414403572610444426 265224910149070490 166706533936466910) (.w4 80716194506674786 88596342780268206 126876922432523994 68472277810218930)) (.seq (.w4 143064774752143254 145176420943728718 128427495936827386 421724451862286914) (.seq (.w4 133464411303384242 204011692123425562 88596252583334546 314026747661061850) (.w4 254256864876627706 161923185497276782 345024178660380874 106900441312598986))))))) (.seq (.seq (.seq (.seq (.seq (.w4 93522137692320266 68611623739919310 145183589281894458 330525910739787770) (.w4 68472277930677810 146872379212367766 414405488117748914 69174590916204098)) (.seq (.w4 143065096645455346 268187951241204926 187678485247500410 433545120737465574) (.w4 266078938881659030 93526179583962250 68611623787892550 413840661189036502))) (.seq (.seq (.w4 192885093791240862 145176420981215310 266109492958138526 187264905953745917) (.w4 433545120724752114 68754160872525974 178249146840975262 252003118406406114)) (.seq (.w4 97609739855795422 93528180696495498 126876939612917422 167701346791131058) (.w4 186412689712550858 148693724280329406 271666657915113026 414408962786530526)))) (.seq (.seq (.seq (.w4 132225724406504818 69317084991915938 148693586880169902 134478778647481047) (.w4 330530111129073034 143065096645455346 330561743645906282 472961509190481761)) (.seq (.w4 143069743891946926 330563062295499954 267344038703347553 192889517615157218) (.w4 89170760618515887 89018538064939478 167701346791131058 414932022112359370))) (.seq (.seq (.w4 145606244340932714 89160658546662738 113794314794900754 68190016889096854) (.w4 109707588832528270 93522825017100274 106894552728536994 95785186329439746)) (.seq (.w4 413840695549824534 186833381791961758 422005810792013135 68611623751852138) (.seq (.w4 69174590893525774 109742979372485134 337987682019381197 291409637738613530) (.w4 201054031549107246 199927697775203650 198517118991150594 188248435977819922)))))) (.seq (.seq (.seq (.seq (.w4 93533386232498850 142641642877684898 68611623794313462 68191395593128406) (.w4 69174590916200334 413840669779233970 146160247657271966 106894552838640818)) (.seq (.w4 329115898809584291 163753069331157338 358357832467550774 154460800113771658) (.w4 61301220299060786 323907344687760634 193589854847968330 48028539786564970))) (.seq (.seq (.w4 45389182199604590 152775330506146990 61295795559797386 267053793072321074) (.w4 206405938575119978 99856265324207258 345022486133934874 137574139821104026)) (.seq (.w4 78746616982081070 192889517577670362 198516328717159390 68330140204601422) (.seq (.w4 93524491505569910 127305951011080098 68048656596539342 178249146588802546) (.w4 42161222408511579 151368264850931802 339013002339881930 192887872738365957))))) (.seq (.seq (.seq (.w4 248653569097925802 167552693659313573 56797620671676434 338967523053214618) (.w4 379363786294760394 149970828520236451 344600484171944262 134900986745524234)) (.seq (.w4 80725617849208978 69035369515649386 148275102626023334 68048656846363270) (.w4 288029356739073210 207801150364783978 186411285515938954 71711473494330334))) (.seq (.seq (.w4 68753117202553850 126887492402874270 167701346791131058 291437855714120650) (.w4 153056595332895037 492339590843012458 202599201685581898 323917373402190954)) (.seq (.w4 153055370886451210 192886635648059754 200071149647374878 68330140204602890) (.seq (.w4 126887492421620914 238907588116678578 68611623733366862 143065096645455346) (.w4 220478127267087530 162200051989283234 42014811192103206 220512037144695754))))))))
def a4 : List (Nat × Nat) := [(2779,5172593873785934148447581039214603),(1551,69217939927925438797938699),(3031,309517351501898092313789464587),(254,5687033071129794437652739960480652513056981056),(1168,633902378211998707193084338187),(371,5192923331761351470005229003841547),(2348,61964348116726971913207819),(1899,594273183426460169666065596427),(680,2743318367714073313303568550245640969162063883),(2070,2676402517666624400455420325033882518521364491),(1087,1410063533024041961057538383985005312039947512343720869899),(1566,103678840556631456106949645051476048408193837012605629388669829131)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 61825671073699961 184160619183277830 14708113659339874 166990005692466442) (.w4 193591143439995170 148272633019831658 69174590916210178 143065096645455346)) (.seq (.w4 134482165972833470 291405879606972566 93527751326369782 95780019180079010) (.w4 421725770377667762 146872379212375434 186408880006828062 69317085313961530))) (.seq (.seq (.w4 178249146840975278 186691540505006050 112670876015172603 68752850854546570) (.w4 68893107342215070 143065096645455346 166953293520377010 220506148744534138)) (.seq (.w4 134476265842216573 130818942374713466 198516332870176626 238903971753561266) (.w4 145183529352111498 414405445093361554 186831126832680470 330524914301602782)))) (.seq (.seq (.seq (.w4 186419673375776762 68611623733366862 143065096645455346 122238253741743098) (.w4 338830251661135598 80717147979323514 68893107342215530 419761802138950278)) (.seq (.w4 128143559827722270 69174590916210178 95777558199473342 421725770377667762) (.w4 68752511613736114 178249146840975262 155697575867781090 385831921065339350))) (.seq (.seq (.w4 97471368792182950 198523037299840566 114351303149291822 69035369496774554) (.w4 143064774752143270 330524914376714782 186419673375776762 155702622356444106)) (.seq (.w4 363043851125201546 155449132320751706 200493259075165750 139121530891867430) (.seq (.w4 167701346790606754 95780019469488098 421725770377667762 385871490662601906) (.w4 140396728003531397 282956077136417418 68611623794323530 413840669779233970)))))) (.seq (.seq (.seq (.seq (.w4 379363786247705246 166884916567027410 11334858934526213 167127436051553338) (.w4 145743549796520582 42151425392837602 151367830913754882 144469675688537074)) (.seq (.w4 147566969614048822 190494309057639518 68611623741756366 413840661189036142) (.w4 193448043744662174 186693967123649918 144330694682025978 379359319686578282))) (.seq (.seq (.w4 353112922037815 335173460609405950 193445346374002750 3733948067157374) (.w4 335201935983838506 74876357641565 191624615502618322 434956507307774078)) (.seq (.w4 13866248540197518 128151801947423918 414407640131899510 68048656716344986) (.w4 118434146316651470 126876939612917618 68472277810218930 143064774752143254)))) (.seq (.seq (.seq (.w4 106894552838640826 144340646279708778 421725770377661090 330526473366869170) (.w4 338165158789449002 106894552731426357 95776265752747438 421725770377667762)) (.seq (.w4 338126297738056882 470135553433706039 143060943592304502 310797907209425870) (.w4 181199518691952142 193585891005498726 50033596600488014 274910294558048274))) (.seq (.seq (.w4 206535801172068930 97475504837828466 45402187473815538 345868148077300666) (.w4 109994501426192234 75228751333759630 90287344463449038 68472277809170322)) (.seq (.w4 68893107342215062 3732805642948666 68611623733369858 147569374877658610) (.seq (.w4 143069975749537338 272120643178922222 95776265752750158 146865009067630586) (.w4 192892304918652082 308257584489895090 212590184179098 272404184033984514))))))) (.seq (.seq (.seq (.seq (.seq (.w4 13166254613791782 147571561003548910 363042670048915002 144326408168354870) (.w4 379363807769464802 288029356739075502 178249718078969194 97469332197183566)) (.seq (.w4 248767858141368526 106329124654098526 167127436151951418 68611623794318110) (.w4 146872379025468914 178256899027701730 363421143340394 193448181304722646))) (.seq (.seq (.w4 149260251958126687 45397737943663566 68753508048516146 178249146840975262) (.w4 146167458920992738 63307807206213382 128567404565437253 163749998444744434)) (.seq (.w4 43276780155372574 193446922894123578 145176420981477434 167128213508131806) (.w4 139133359017237278 200493181577398178 167693083346415258 363038237631262418)))) (.seq (.seq (.seq (.w4 635309588556318 267340945999079542 7677896281466975 142923375605915734) (.w4 222719345448780830 147004676807133582 235810280983036134 361624978476836906)) (.seq (.w4 48626294766109262 182471683738509878 50043273328661574 364439745445561062) (.w4 102529556032852942 193590318729725874 200766530771423262 155452009959851538))) (.seq (.seq (.w4 68611623794324534 146872379025468914 178256899027701730 379367986930586986) (.w4 142331882394688942 425522985141997126 71567987321674918 14707507908251894)) (.seq (.w4 109853063915704330 113789113679155522 68611623794315222 413840661189036502) (.seq (.w4 145183589282032158 106900209316208634 419755677638663598 167694406192795726) (.w4 376829578581087178 139123746886589214 192893357206210466 419755677593446942)))))) (.seq (.seq (.seq (.seq (.w4 178249146588794958 92820297155520555 244961473701284762 151367830979807954) (.w4 93524469809742234 68611623797591202 186408880006826454 106898912191648958)) (.seq (.w4 444381451081452594 37088672693554758 244961473512410010 151365352807795086) (.w4 68754616116906594 68048656613967774 106898912191648958 222757948534230066))) (.seq (.seq (.w4 41175480007328925 26113600914925606 152781665428112034 179940332933678610) (.w4 363043447405351934 147576066467244074 413840678369431410 193590318798541470)) (.seq (.w4 330524914376714782 186419673375776762 363644837308077002 254675508520227469) (.w4 238906557365293262 200066030041374358 401178023933185594 73678929547564690)))) (.seq (.seq (.seq (.w4 114351303149293426 69035369496774554 143064774752143270 330524914376707038) (.w4 186419673375776762 470286092128949194 84374488790240395 86068848965257294)) (.seq (.w4 80161151567596242 155308764195130418 179094438972686426 147574352722072562) (.w4 84796632500079754 167701346790606754 95780019469488098 421725770377667762))) (.seq (.seq (.w4 385836306290513074 99720006396654646 128567404715772494 104501929602387698) (.w4 97463337286704294 106330645020608498 68611623750275030 143065096645455346)) (.seq (.w4 145176420981477434 97498341144333278 24712475183229081 167130485534298326) (.seq (.w4 361771832220913994 139124451501220602 68472277809694626 143064774752143254) (.w4 288029356739078686 178249718078969194 147859083509829710 166172098))))))))
def a5 : List (Nat × Nat) := [(1790,326709291707351611383718301346808337776651),(1566,326709291707351611383607400205984339312651),(2741,39880998245417603609055449099909971979),(2381,314468810091730538008326316043),(3340,174245343018581124089105261116433140662283),(3341,4868285918630078565515644541067275),(802,39880998245417603608771722323385622539),(1267,2676387545242479879162119507872754843697807371)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 178428109196039117 5563840633180365 97038500511027562 251997201257668246) (.w4 401178023933185594 93521467780050490 167701346790606754 95780019215732706)) (.seq (.w4 421725770377667762 385836306290513074 363037038195225654 385835086458982690) (.w4 146867727478371382 178249718078974494 267376130413371386 473372799153287865))) (.seq (.seq (.w4 153898627520860398 144477595521462102 72080494240758 148269725159858870) (.w4 191057198704045722 111260554611465322 147846138273280074 3881359848319446)) (.seq (.w4 130818083219247602 75929968828288882 114351285968898238 69035369496774554) (.w4 143064774752143270 186834713419126142 42020227170774738 186412690019783254)))) (.seq (.seq (.seq (.w4 191090806861803342 46378055836840917 68611623794315370 413840695549824534) (.w4 421725585559065246 186412690019783626 347141949757234719 126876939612917618)) (.seq (.w4 69035369497561010 178249146840975270 473411428198191074 144477114516840289) (.w4 95925957948019294 150942277349480446 143341228526737054 473375595463125062))) (.seq (.seq (.w4 145314220641689118 95352502763328822 69317084991915938 143064774752143278) (.w4 186840593012823418 472953369928216274 191092013678271918 466908555873819317)) (.seq (.w4 161649939773590030 46525240014475874 472954160170598506 139122797796856406) (.seq (.w4 69317084991915938 143064774752143278 421725585779134542 192889517607556274) (.w4 422436775350740146 186834704579373934 268284229261004878 339111348458297334)))))) (.seq (.seq (.seq (.seq (.w4 21190576529025642 70375231914034 37225416057094490 129563265749029410) (.w4 145175196919337078 288022179822897042 3739630308232770 8376812007654698)) (.seq (.w4 93534597472256374 167701346790606754 165592088420881354 192885132364287062) (.w4 238491722559493298 186831947191234050 68611623787892814 413840695549824534))) (.seq (.seq (.w4 128427324124500638 139696294951620614 11475158484062274 153896699320808498) (.w4 42151301118241134 147569374920642754 186842440099769858 82696144415036794)) (.seq (.w4 68611623746735790 413840695549824534 288023635919442590 46513853852492978) (.w4 186409567288636546 179229540734178666 273524681116034034 372883977590216818)))) (.seq (.seq (.seq (.w4 140109218528170586 455927746177735466 13872871221833802 193449379454059694) (.w4 68611623794323154 413840695549824534 288023635919442590 472949749108248582)) (.seq (.w4 412410412493509994 118023470326157322 471404596031982298 148279835511564818) (.w4 161644704452515110 146872533591984654 124202910153774258 114351303149291566))) (.seq (.seq (.w4 167701346790344602 192889517574788042 191617626311992498 494346799741083082) (.w4 186690462385245466 93522137692311626 68611623778716906 143065096645455346)) (.seq (.w4 361171315124538946 136842106606134446 207804646304189210 145176420981479214) (.seq (.w4 68611623792872034 79853300190198 5141851100087826 345024324422535850) (.w4 330386302773431286 193729849281556342 146159800889838542 91132048612328742))))))) (.seq (.seq (.seq (.seq (.seq (.w4 122375852516638810 90577577186766566 68611623794315342 413840686959627574) (.w4 178256899004764830 192895161296823474 921478038525106 152489070796538702)) (.seq (.w4 85226034780115490 88457950383116298 93100401983555090 79169770192308818) (.w4 345032489086684146 122375852480332974 422426352500152718 93524491407529254))) (.seq (.seq (.w4 114351797075119562 128431747838445466 447339159809631410 139123489121972046) (.w4 69035369497036706 143064774752143270 192895161194589906 483649151600399538)) (.seq (.w4 221174441335134698 152496875015972610 75651332895484914 71709034258828674) (.w4 82686128588403938 68190068394756206 5565257635530638 308286801830151330)))) (.seq (.seq (.seq (.w4 497295917296330202 213855219911296174 439880721809610306 132224981350813206) (.w4 447339159809631410 139123489121972046 69035369497036706 421725001695692710)) (.seq (.w4 288024959043834826 91140230508254570 218474303870275554 134618695638128970) (.w4 165441356556079206 330394107015272562 183606590019666338 5560615018767358))) (.seq (.seq (.w4 3167880293842946 147569374920642754 91140948018146818 426096397703513382) (.w4 186834713373641230 146865472666538058 139123042448125650 69317084991915938)) (.seq (.w4 68893107342215086 143065096645455346 186412690019786746 274624112077377666) (.seq (.w4 145456968222837198 274239849161504006 312648332534022442 153896892738772298) (.w4 90285231411630154 167701346790082450 42150974532424650 186412690019782850)))))) (.seq (.seq (.seq (.seq (.w4 279437691582852803 29344554600701490 179230009616437302 47929483800942682) (.w4 224270232469976894 184160615198032054 324193857455597598 311524270869250210)) (.seq (.w4 364158257877288622 162623179599456338 221736326136803042 144892214487496498) (.w4 193731060583829578 69879017366949966 99573849691589126 68330140204600162))) (.seq (.seq (.w4 144185653576405122 330527006169040886 150942242905334470 186841662509619134) (.w4 69174590916210902 413840678369431214 26112707688469150 58055835343323938)) (.seq (.w4 147574378358965918 192895161161821754 46526741865534642 165584400567829650) (.w4 149253942555509914 165448061193486342 414265261693669410 145175196828764750)))) (.seq (.seq (.seq (.w4 93532931018397054 128427495886752306 71710356708720730 439881138234666690) (.w4 414403628322852526 413840695549824534 164316719389938334 364439745474929842)) (.seq (.w4 472952695840116834 179375407313261930 18085722905285615 6412474244727550) (.w4 324188806745625714 363184202244235926 92963439829258846 207530167750950938))) (.seq (.seq (.w4 415110700270291626 193448108139811342 88597051472942462 144189476041066386) (.w4 330527006169040886 364439745449755298 233418598760910946 26111578386531502)) (.seq (.w4 200487078505545818 126888269846621698 68754298247776178 178249146840975262) (.seq (.w4 179551737195597794 426084165516722501 919447516678518 145455125723681266) (.w4 92996008507019342 0 0 0))))))))
def a6 : List (Nat × Nat) := [(3363,77078097721857614680416267),(1899,72543113184216214774743051),(789,631411384383669696915011395595),(2347,316951038063993568169977683985),(2348,596749063468200534794425597963),(2992,314454972396990147017534792927028487610379),(185,328071085789030777583930855189298475696139),(1275,3033229418085953778028557383693644654021181451),(660,558183420255670427192158621358019732566894648156310057236100771972602064987584572047208071179)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 164315521014640321 233418594465948850 150941053338322094 186841662509619134) (.w4 69174590916210902 413840678369431214 186411169326895774 146437705686422890)) (.seq (.w4 426090711055937542 91833459656036430 167701346790606754 338662783143973834) (.w4 8102299037926766 43989834589213794 922063060403062 226380633127193378))) (.seq (.seq (.w4 79308175659569390 92829016209431438 179513975756108474 186695401673528298) (.w4 93532931016822858 133774635636951342 128431747838183314 421160646969327706)) (.seq (.w4 42160758642512446 414407652842344642 69317085337687230 68611623787890606) (.w4 193449117476662770 364439745478985102 472952695840116834 192886416499478878)))) (.seq (.seq (.seq (.w4 49338825814344423 147564053262696470 213855219947613754 439880721809610306) (.w4 132224981350813206 167701346790606754 192895161161814986 53279371052684466)) (.seq (.w4 181205089147750154 27233217617495531 774578050892542 234403271189792234) (.w4 340941077447119458 68752850949575710 143064774752143262 146872572552749050))) (.seq (.seq (.w4 178248506843664910 340977636339159646 347136168320897569 60166120387183358) (.w4 184156324447584258 340946459285066870 82125373340848114 79313604374892606)) (.seq (.w4 15142283153709966 186689075154321802 146865472666538058 69035369512110382) (.seq (.w4 128427496197654438 121669747103305922 439881138234666690 147565350401150638) (.w4 69174590916210178 186834455523962354 186412689887138366 165543268601376314)))))) (.seq (.seq (.seq (.seq (.w4 276205350661993866 84796860201243826 69035369497036706 263146339200862118) (.w4 85222882129285357 413844273438068746 263148284852638366 46514016939744817)) (.seq (.w4 233558846480265038 352026278953310 146860902726696974 20491737832554586) (.w4 263149805278663154 271986300935415869 193585834727899530 482273474567279562))) (.seq (.seq (.w4 361908115605627521 178248510980696166 301427825237990287 66784982945437978) (.w4 288024971662135902 71710150684652674 100428276525535390 207380007186279958)) (.seq (.w4 482250006936881002 156437748035425310 97332714368735878 149681631183178410) (.w4 421159122302468838 147569374920642754 186842440099769858 146865472666538058)))) (.seq (.seq (.seq (.w4 137573418247728850 68753065650882606 132789473215448990 126876922432523994) (.w4 167701346791131058 148703589818241994 192890814674701890 921125554197682)) (.seq (.w4 472949616096261958 921125993551210 333201047269769906 186834069284139678) (.w4 68611623787892766 413840695549824534 472952695618343582 192886416620850754))) (.seq (.seq (.w4 65691226564376383 330527006217287486 395804187731498346 497582438928157714) (.w4 156436485179385602 85221203259890330 145176416763449354 84798127119731298)) (.seq (.w4 68189630306912162 422427490724415374 114353691264489746 167701346790344602) (.seq (.w4 42155282384622538 71711439180870786 64959892145897630 193449585769906186) (.w4 297416098967654518 165581071747452978 192885660741342590 24284343629221954))))))) (.seq (.seq (.seq (.seq (.seq (.w4 26248553072597487 156432688483340814 463101689896835566 497581953907625062) (.w4 144047274305196098 32159231217568118 319976263995686918 193448108177167546)) (.seq (.w4 112381738850260350 69174590916202354 200071231179525698 114350006182549002) (.w4 164311642636224410 150945889034642610 146866859985409202 413840678369429550))) (.seq (.seq (.w4 71710116317303454 367397186947287415 60448123521533666 192043798710292630) (.w4 165440647842046278 97326740070139618 93524491444884666 192895161092474786)) (.seq (.w4 97357345975243954 162626821461969073 230462093237486414 156430459204868590) (.w4 69877277603076046 225815376746318014 68330140204602662 118998028596225698)))) (.seq (.seq (.seq (.w4 167701346790868906 161637123506769890 330527005785657538 316453858408207538) (.w4 148271421665383482 230498729447457510 165579323934191513 156444203106765926)) (.seq (.w4 89019500466875998 164313128695827298 68472277882575122 178249146840975254) (.w4 42155810535968738 429156532936324226 97324442561874158 184021299185659486))) (.seq (.seq (.w4 40884530572235890 146724528963916858 422428096125539710 114350006182549002) (.w4 161637630357473178 186411409986884158 73680557174887786 167701346790606754)) (.seq (.w4 274194413497947082 87618855538327554 344173796222119798 238903172905242902) (.seq (.w4 73678538498183362 68611623746734442 225826191850938362 26112617513031222) (.w4 68330140204601422 143065096645455346 3880367813493318 144332180734677490)))))) (.seq (.seq (.seq (.seq (.w4 111961123814934903 109003909971522086 294777514912329442 393868595304532566) (.w4 225817219362263070 71570701619369254 482839607198419674 223421473639695605)) (.seq (.w4 319976891523990666 54685136373219830 193590318819509542 413840678369430650) (.w4 472952695618343582 161637123640721990 497689762667238762 33295499200102810))) (.seq (.seq (.w4 149679363446998282 254813389813256798 73260681374151206 153906981559023002) (.w4 421724314252154046 80716379190275882 139122346655289006 68189445623318434)) (.seq (.w4 102530299074381710 148703589749426098 192890814674701890 200065231365542006) (.seq (.w4 146860365992629770 413840669779233970 186411169326895774 97744369787277318) (.w4 311501981140847898 380916296587872046 30051961356486226 496737928015709410))))) (.seq (.seq (.seq (.w4 149678839472918766 285216462460752478 451704745113886134 186834713490426982) (.w4 68193221015834654 132224955580221326 126876939612917618 167701346791131058)) (.seq (.w4 128427496197657546 190494077049442878 118011366907380454 287318127381909506) (.w4 143072621405604218 307689879932309582 182194301843474258 17664318170675006))) (.seq (.seq (.w4 54680966222774282 83392014983824678 193590318800506946 68611623769419474) (.w4 143065096645455346 26111328976450690 3880367813493318 143487755804545522)) (.seq (.w4 83436880187296474 186834704925405881 167701346790082450 71568932119581642) (.seq (.w4 97299519599610586 182194336081450094 167701346907000906 330527005910045642) (.w4 26111329011570026 2750353176300239 263167838 0))))))))
def a7 : List (Nat × Nat) := [(3073,1753350019441313208481904024082964258905961510620761276427),(3426,2028481144611877514394404229619723),(1763,16617317573799911440300358459868692491),(2141,745939660685261439749681282663896235212828),(185,596757828660030604770527412235),(3537,370267262260311412042124862647423385870347),(1702,673463561621817770235901648907),(466,115457101809195093447893039),(1659,6125718521270160973223898143399950),(605,40047151742410909005692959822218526731),(3430,40047151742410909005692966419288293387),(592,40047151742416046977382868784750526475),(3429,72846451524829093907537931),(691,22016154500045180373120562644980383890225852792843),(2007,118513365897390189152671931253853791051257639588810232580920314983080209244164)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 351931769495389 97329514765549570 193590318800506954 148271481748526026) (.w4 330527005795877606 144185675105244522 101826307013774031 422285803814064674)) (.seq (.w4 84095045640853662 482806097833167170 143484053460159770 421724314249922934) (.w4 68752850866482986 69316341991409566 330527005896411054 190494248726632722))) (.seq (.seq (.w4 68472277882569446 178249146840975254 192886416625700834 97324382063331703) (.w4 482671236048160698 424820487386368730 252272744861600198 413840678369429550)) (.seq (.w4 36807219205182110 85229552221098482 192890814674702414 60454427663897778) (.w4 44693737051070950 217078386197714 401031844920758878 42161106564747874)))) (.seq (.seq (.seq (.w4 426084165717397698 193448610517944694 68611623794323154 472950440659062294) (.w4 148272830542844478 190494248726638310 68472277882569446 178249146840975254)) (.seq (.w4 54784669192359906 362473964662359582 94787048886698338 46514016939741250) (.w4 145183722495876346 127722180609906046 68754418565580846 330527005915285406))) (.seq (.seq (.w4 145315938918666358 96057289404527722 68188110001998198 178249146840975246) (.w4 150942242606747618 55139599927030914 219582392378077 54963605011501214)) (.seq (.w4 326727128409518566 149547091301303830 139131877289037898 69317084991915938) (.seq (.w4 68893107342215086 198516332800849026 68330140204601422 143065096645455346) (.w4 94753188134065330 326761698231126054 327010007382034161 182185926405858082)))))) (.seq (.seq (.seq (.seq (.w4 3172033243714942 153898632050549839 361350362823200830 71595006428914) (.w4 149256674403099318 54822300907024870 326736482802011242 145175196882503198)) (.seq (.w4 127722180609912530 68754508763565742 69174590916200350 472950432068865334) (.w4 330527005896413314 200071231179527530 68472277882574346 90860456374765462))) (.seq (.seq (.w4 190490791181094498 413840661189034726 55138277063463582 108731278566035733) (.w4 335034995149050462 43418878855946974 12173794890417906 46514016937519462)) (.seq (.w4 146441731454734346 94930328860434202 149677048401301566 259456945178483262) (.w4 472105586234297626 145314388162710038 190492715630397814 128433045007958758)))) (.seq (.seq (.seq (.w4 146872533637862778 95352502429878162 68611623787890734 143065096645455346) (.w4 330562864638407810 372885450718774629 283516071913263262 139122325519012118)) (.seq (.w4 167701346790606754 42018930057876426 3741043370558762 146733264984813390) (.w4 186412689887138390 31595568312911199 67062785499667734 316453858281722462))) (.seq (.seq (.w4 178249936866186298 426083023174972546 330530149845897294 26146453254116714) (.w4 153900332783706265 6685432415326446 32158857549775746 26116568698388830)) (.seq (.w4 162627152138273514 456771930286929182 128144255773775418 145183426088603766) (.seq (.w4 424828978650355066 68611623783696994 68472277841283854 68893107342215062) (.w4 9078987574937586 165590589593031230 146872572115757526 330527031683265666))))))) (.seq (.seq (.seq (.seq (.seq (.w4 126880547495023978 167701346791131058 26923413871334346 324197723097732210) (.w4 162624214370948958 252697478305223262 11470506893054230 288025182078304574)) (.seq (.w4 146872572155593898 6409244583998594 312648332574130962 193594179841229150) (.w4 314055711713858938 13159038111551550 143769316517937194 145034549889935434))) (.seq (.seq (.w4 36671275171910178 73678985387118658 102530299020117922 423835960564843818) (.w4 426082860163338850 192885205734854734 69317085102019762 178249146840975278)) (.seq (.w4 29071092841287650 184301361225859842 26252109472015358 81703075147616242) (.w4 252697873586522390 13159369768898798 11188980636258314 12314588219638802)))) (.seq (.seq (.seq (.w4 27656142720271930 351850166026978 312658095281995778 193590318800508090) (.w4 80715473257829762 118995640265019250 42018929988798378 46515924025937954)) (.seq (.w4 423839104625475842 426082860163338850 330527031683265666 69174590916203882) (.w4 315046625496469602 68472277919406798 178249146840975254 241476047351517154))) (.seq (.seq (.w4 13159008850877721 41447278704525318 53560628073791490 46521108088816782) (.w4 145175197138747498 164315383655108686 330527031585742254 143487558242088066)) (.seq (.w4 64679945328625650 165579675875353278 416385158801853546 146864046740276722) (.seq (.w4 413840678369430166 472952695618343582 66257861507093054 153897816032744029) (.w4 292668660381062850 309983859509898810 68753172989019378 178249146840975262)))))) (.seq (.seq (.seq (.seq (.w4 145316471541665762 241437371095911078 267336547994767958 435806338568004786) (.w4 95355337317485674 167701346790606754 292703226093966282 46384051276685929)) (.seq (.w4 72411458813497954 146864046691523278 165163601315828682 95953471550071986) (.w4 237649437906515385 84800034181821338 186841950149609378 413840695549824534))) (.seq (.seq (.w4 111820300498571934 305330271230931867 193444998488335030 153867232552621498) (.w4 220194823703043794 195842187198530918 146728875693119618 267335873613600126)) (.seq (.w4 118439386211619010 167701346790606754 42014622205678538 472958416502589298) (.w4 195735186851829098 266497139495868365 71714222215858430 15143443046797550)))) (.seq (.seq (.seq (.w4 128147339517693962 93532767862199590 78744757265042666 68472277809170322) (.w4 288022875793196950 144327576492903718 248054378451374686 118999244001840234)) (.seq (.w4 165590589408217002 95917204669540822 330527031683265666 69317085102019946) (.w4 139124696316184494 167701346790606754 442517463183201226 95352502452685386))) (.seq (.seq (.w4 69317084991915938 92402541746423726 145452974009160030 144477367937474298) (.w4 48767255640748222 304067873083949062 189368087032694774 118435100115149562)) (.seq (.w4 248051869917197210 442700363262661214 421724365835277498 68754508705368726) (.seq (.w4 68190068394755998 68330140204599182 288021372369964342 423832228478784062) (.w4 150941053248803426 110332582 0 0))))))))
def a8 : List (Nat × Nat) := [(2321,129968307051481475121987743),(2348,72845344661637870205272075),(343,189338818327760309881563658185833962569324243949436939),(681,507613451003487043162800128011),(3302,631411384346776202719204597771),(1390,2620616625935124933254293310240005453529743371),(841,109018081220804235460673560346616414785558273613073809632007337635095588724740)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 165159920198694017 186834704655525042 413840695549824534 118470146823361182) (.w4 362469407751480029 414406038138323290 69317085102026298 178249146840975278)) (.seq (.w4 46513836577329122 426083169203060994 186411410119528526 145460708317042026) (.w4 146451695625900190 353555276824902 193453219312238594 186419673332913534))) (.seq (.seq (.w4 186841950149609378 413840695549824534 261881647457440414 149257962770993757) (.w4 139131877339765418 3178093417148174 69317085102018634 472961332644480942)) (.seq (.w4 432569562157355202 330530149846682278 68611623780422834 143065096645455346) (.w4 118435078429024250 266490873309342227 239754963799576734 288305794047477086)))) (.seq (.seq (.seq (.w4 372883977590212154 363884767282270274 148270854634673674 9077991456052518) (.w4 423834560793871658 150941053248803426 193588892910160550 139122905009164366)) (.seq (.w4 69317084991915938 68330140204599214 143065096645455346 165156724881691198) (.w4 186412690019787954 49617629301344935 23292056470488634 42016048188696946))) (.seq (.seq (.w4 373342126051754094 426095843892595017 238913279020303382 84796585323335874) (.w4 20491737857197986 148272830388048370 198516332831518438 68472277882574118)) (.seq (.w4 178249146840975254 2713804250615778 2885176494723074 70379615757910) (.seq (.w4 426092287563606158 363038319112946974 193590319102890142 68752850854555346) (.w4 165582669443434398 146733264851642838 198516332831511914 68330140204601422)))))) (.seq (.seq (.seq (.seq (.w4 143065096645455346 310790451143054514 310858409494381854 448322999436250933) (.w4 137575462627512926 167701346790606754 186421236697469898 15974596159246135)) (.seq (.w4 323919525179757642 26251722950124322 153899048620724750 68611623751849342) (.w4 143485780102163954 56084733086466506 144327576645599234 376829678204424738))) (.seq (.seq (.w4 428901934748218498 3877150875653066 150943140462268482 148271309953380070) (.w4 165157094135108902 330530149845893702 192886416564490738 103807639551907999)) (.seq (.w4 365851432588738970 192041351858947954 162630579691525450 156436485036121218) (.seq (.w4 23445880933650470 139123360275694482 20486094270171042 114355267459420734) (.w4 167701346790344602 74837791282122 163327137334502018 3881780858915942))))) (.seq (.seq (.seq (.w4 71571904240366722 143064139104981186 95917531261505654 145180806218191446) (.w4 162593042721215850 217774199086210 137009209935859990 239469610428204914)) (.seq (.w4 9508179506436226 319976083649660042 163331913288058246 93525968919792742) (.w4 167701346790606754 165582669443437514 146441267338095062 422428177717598482))) (.seq (.seq (.w4 267336672502419534 310818745232461854 161637123538096246 330527031585737382) (.w4 225854173302043778 271979377409593621 46514017264937022 146863479876824910)) (.seq (.w4 54114846569337406 161637123838644834 165159920528853670 128182356383442098) (.seq (.w4 67065594471715421 181590726748484738 40182462259604186 364721207515350590) (.w4 251714046796576142 193448206961937990 413840678369430882 164311642738594462))))))) (.seq (.seq (.seq (.seq (.seq (.w4 416376362622852526 195559252066111034 137019023825383246 161637123838644834) (.w4 146728918494939814 146865257962615938 24700543937456255 143911492824273442)) (.seq (.w4 48775875688474374 84796860042510998 68189630306912162 79307226543622030) (.w4 192885424474500942 328984265650705586 213019686675166 193589992417863066))) (.seq (.seq (.w4 56656813366284386 324198212723344602 301083060595922298 338689814741715986) (.w4 46526743254607306 71709931805806698 68048656668234006 164311642649594466)) (.seq (.w4 3881780858914306 165159920528855538 95925339508249962 68753065835568558) (.w4 178249146840975262 143063567868694626 50315363820278039 97190473636970498)))) (.seq (.seq (.seq (.w4 27904173965643814 26248523003396106 146301582114757762 97182077104753242) (.w4 138701779213685338 240182205633072230 165582669559565894 474607040685741234)) (.seq (.w4 146438471329843318 148416521621180990 428897498045816086 23296707953895626) (.w4 365154513881072026 426087790588920754 182893943302853662 363042738728666410))) (.seq (.seq (.w4 109426251594798466 42013269250477938 3881780755104326 165159920528855538) (.w4 417501751514963050 68611623750273702 421159117902386762 416376362715779074)) (.seq (.w4 69317085047369218 178249146840975278 267335873679265762 421197807139234994) (.seq (.w4 362482404284891461 448323501983868554 67075752103710786 153896712344244382) (.w4 376829678219762794 95917531087701506 267335899428095146 146724529325024434)))))) (.seq (.seq (.seq (.seq (.w4 186419673332913514 68611623794314886 413840686959627574 472987879990432414) (.w4 297453052124397645 1759761939767610 211121446519982 12174173184917586)) (.seq (.w4 46522851685236738 192886639993749902 20481739242673098 9081972520714350) (.w4 17944753744290087 193590318944682002 501201761719096706 122245001267613846))) (.seq (.seq (.w4 64952208508892347 17662561231381214 365108318425645554 178249915284530666) (.w4 108727205576016810 149398545632136594 117731522979139142 496004516321758490)) (.seq (.w4 42014754604683142 166250778610438350 192885347067561138 66367937103827151) (.seq (.w4 238736177161508218 68330140271708554 413840678369431030 42331165623128734) (.w4 143481931970584929 195981318505829738 19920331231008182 30893628947857467))))) (.seq (.seq (.seq (.w4 149679110057693750 97889844702418946 2045317193735466 148279650755872998) (.w4 182753197346981538 310678011987558402 22729815208690322 146723781578785798)) (.seq (.w4 68190966056816118 117731425415268238 195560720985564786 46799675384075690) (.w4 68754509053366938 68893107342215070 429325594873376242 143064138877571742))) (.seq (.seq (.w4 364972442836473010 149259443618677150 422002301612272042 167271510782195294) (.w4 227086536756764118 85501745838758190 151508697590468902 162203342001474230)) (.seq (.w4 106329695882383398 68190966056816118 69174590890772366 117731425415270406) (.seq (.w4 195138508520498802 167552440359523774 68611623794323882 413840686959627574) (.w4 162248241678986962 0 0 0))))))))
def a9 : List (Nat × Nat) := [(2652,2292174757820333248991739844370443),(1072,39050230745575848915299865525110702091),(2208,1272635609756556961674650828811),(2418,2596428236965331423330128578052100),(259,40013446918512632175828864263279771819909690417199),(3360,7564029856462429224971),(2121,18278852531391645660463699152343392267),(88,149739861476634706319323174009493195538446),(2575,1277592508549313539758042341380),(3374,10953127656478231969708100164100253),(20,5983627784114753366308748553338939),(227,10506605125123469127785167928549387),(772,116972908226229288551424157),(2426,8892272008556509200400),(3524,5172640914600806487237438888558726),(1075,8855446071657942884431),(2377,710573057919764751698173222568376947687483),(300,5192893613644031817368849676967947),(2593,1622788385790329576084678016876555),(1152,12103631545978528225270299778864898540661162781864196241973252)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 146865008831042049 494591669649870818 226802283072002378 144328903574752338) (.w4 68330140271973554 84798371972974894 68190966041741218 178249146840975246)) (.seq (.w4 148692878174392290 140531399932349714 120124001171574995 121107054925910138) (.w4 148279651029037742 23292060813042398 159953105484194182 68754298295620798))) (.seq (.seq (.w4 69174590916200350 195559106060168690 46798807756772798 155589809782850566) (.w4 147849355205608766 186412689745325778 124908217053778247 68754100788730286)) (.seq (.w4 68893107342215070 244258661113892974 186419613179385410 147987562866216818) (.w4 19962168476766366 288133652809195549 134623925874164102 167556365944819738)))) (.seq (.seq (.seq (.w4 33575698807591482 106468307581862858 416385850219499818 193731060844277906) (.w4 379362965949714510 17812880929525822 181349661912399886 192888851872809986)) (.seq (.w4 137433989844799598 244397321194770238 55802970487066782 167134918199155138) (.w4 121812220081799854 274794341923099778 321383132228823650 13029902163182522))) (.seq (.seq (.w4 193731060586319874 178811864834052718 181486946388878330 314200967683706958) (.w4 70607167488506 5989918298539214 181349661912399886 178530956622628150)) (.seq (.w4 266206400336823298 167102234360223082 128567614926301366 381755155298989822) (.seq (.w4 160093357773889926 181486946388878330 151648240920367182 43699005172293426) (.w4 196400597540348474 178530956577545614 379359341002953326 138840046193971258)))))) (.seq (.seq (.seq (.seq (.w4 121951458624222274 98883127900080098 164175165947711486 382877370041574318) (.w4 91277476194746738 147993593002395650 146308196409348718 71580054962933818)) (.seq (.w4 160097279061986042 33848390598464058 458457086351190658 266209441107488554) (.w4 379363786269069422 395088100681650238 162350582268625466 321102168377461282))) (.seq (.seq (.w4 195559222049838526 280987023349585346 308286801830150314 266210952894682146) (.w4 47222875675627630 128578806680360298 167552865556303431 164874974808572838)) (.seq (.w4 280987023438455718 308286801830150314 196404613332276258 46940468772540494) (.w4 379359341002953326 441003696896254887 71432511016863634 13448299843129966)))) (.seq (.seq (.seq (.w4 19082202758068002 74872163734802 125609310225377658 106612081537658514) (.w4 68189402760940134 143343333124933554 82967264165696142 488866756451043634)) (.seq (.w4 185296011051993298 145172899114586182 321098113779441282 33007972824846666) (.w4 266208556378952346 73125999478640750 379362965909344318 73154221729452110))) (.seq (.seq (.w4 146298850776527589 73159886811631694 78046206657634013 496735471524448422) (.w4 67210902007654002 240033904770093710 114358823963930838 68479244251368982)) (.seq (.w4 68339786658678706 142503606888630190 125471497524285146 68190622765877542) (.seq (.w4 441014717770832042 147993593072791338 121953434027889850 128568808837679526) (.w4 379362965885489230 286767001537781471 483224264445201866 24569955407179298))))))) (.seq (.seq (.seq (.seq (.seq (.w4 200487078520620918 131953131724412478 147993593072782830 167550632203326650) (.w4 193730274642169414 121953515717211894 164885544847215894 4020094956964850)) (.seq (.w4 497333607137950 54536405991106162 317585573641132594 74872091509522) (.w4 443261964882877678 68190931730108186 266209913501718462 128569393067004014))) (.seq (.seq (.w4 278042015973839522 166003464663797838 274793229669837342 138852153505975306) (.w4 143488584964048978 23585544615532655 164879613343243766 369092397653755098)) (.seq (.w4 45811961868396950 302950244834938978 167833855411032686 24563804939163010) (.w4 215548213682082310 415529846057274826 125481814156847794 67213414304909606)))) (.seq (.seq (.seq (.w4 495330119429198478 278042015998348298 146582017730742302 186833497727901070) (.w4 379362965889289494 294216513783826854 489981906118581726 166002047347528346)) (.seq (.w4 142498994178959902 82089489967288478 185846110590535854 269448559419797838) (.w4 226802111192051850 124207411332323718 146590775463053218 144189153991921646))) (.seq (.seq (.w4 74944892326055306 98448628408584486 200345941622066506 167833284185239262) (.w4 186834670290015618 160089625649418862 266209711639039558 366803718122967150)) (.seq (.w4 167833958574657598 146441704283280770 226102134547880562 437203389206956198) (.seq (.w4 397801694238673002 270992621610280138 118997950960437446 415537890669561762) (.w4 146583048389199926 146863947955772814 71426927596211478 82404086621868486)))))) (.seq (.seq (.seq (.seq (.w4 200345628036632254 125479207260067398 185286600874332834 217556549864199358) (.w4 328411811832346277 303083191508471258 245518861348442174 79032370041524814)) (.seq (.w4 266209432566970046 121953515638558830 366277347347468258 181350705639002766) (.w4 415529532539606394 72130237102753846 143485466483169318 128568581214636014))) (.seq (.seq (.w4 384578069862746534 186694190482132462 379362965949715602 286756805295643459) (.w4 489278446212682926 245523126294616454 68753894572099498 96900018124957194)) (.seq (.w4 263251746494943270 422147909762615298 82405340749441714 147993593072781394) (.seq (.w4 186834713202593774 86909120782863638 160100470243133422 193730274642169414) (.w4 127871447971829799 255662187012362906 147993593326937762 71426927592411214))))) (.seq (.seq (.seq (.w4 193730274589348294 22179681530875178 217511869446946818 167094366195618414) (.w4 148409268888214138 476194983579034098 186834713203258682 185285789298397806)) (.seq (.w4 72133874960895970 123921770561053171 147993593221031434 86909120758355130) (.w4 22169772991385158 217511869446946818 251683145794916974 483787678488529834))) (.seq (.seq (.w4 144336862142475630 79448491953427642 366410663333889479 36099288307147586) (.w4 164875554743717314 305757147719082006 443261964492276342 70300954671779162)) (.seq (.w4 266210081175177106 146865481301561454 128568581491200622 366847315421861927) (.seq (.w4 157137973469578074 263673808367721158 496735471519470234 164876400807185402) (.w4 144191258526948750 146300542747086218 8387074142950 0))))))))
def a10 : List (Nat × Nat) := [(1632,2687546087443424500193878689303823134227562507),(1076,631423777865794315396509556747),(1105,343044673413728764523113988223609384329227),(1152,116973018794113087852617888),(141,1544939606172074767115079523467515645179564181808779182214),(2055,694256119678101427595031649091117376725118),(2047,5517095210823047522956972090572811),(2145,4564049773064146221170236811493515),(1563,38884543781143745265207218784131227787),(913,5152289172797876970132133219262536),(1012,222156022516734831669164276922612865292533701873633450937475907631),(525,8356895036405047131721568463749165),(1545,5152289172797286620275280450281544),(1952,36913961569736357222190936923228530780264877278374853982790838601839165970214695874272408108989366303)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 315045371076615809 68191142429664778 114363007045021942 280142723016230810) (.w4 413840678369429550 117872128691607722 379362965842233766 78042743827830822)) (.seq (.w4 496741535833853742 82406264184836206 64676917407747566 149678491582671050) (.w4 20204215824749058 35405303451943170 146582623285088314 144191468980346254))) (.seq (.seq (.w4 146300542747086218 384575643166257894 186701736646872558 73684624431460914) (.w4 222166754784118690 86908996231311146 217521365492107246 189655200985681487)) (.seq (.w4 280141902824805658 82405521155493998 342627535073643746 441003000789936818) (.w4 68752511898031290 424822888591853470 71426927592411214 69495773100708462)))) (.seq (.seq (.seq (.w4 98309604929507281 227645453808905426 77337459681210702 489276191218534574) (.w4 270994983994857414 144336862149293954 315054283423418294 68479244300913842)) (.seq (.w4 69174561091422130 88597004232887790 222156206665959718 441014734944809702) (.w4 71428198995537706 146582494429645222 146863947955772814 166003464724223162))) (.seq (.seq (.w4 54545252629064222 39346154596537442 216248160964911498 366845137865347662) (.w4 193588931638789058 148408344311076226 32864972055450054 68473819743325414)) (.seq (.w4 145034450863066026 354309189211196758 84516287105807426 147993593072781438) (.seq (.w4 117872124174864366 71992879698481158 76529524861375730 131104841393050253) (.w4 124911536878457202 366275852601855198 68189600286313966 493176083122302)))))) (.seq (.seq (.seq (.seq (.w4 147566772320142554 146723210467417486 71992879698480406 193730274636272598) (.w4 342627505013162623 125478648767649734 117873343905337454 342592566497710086)) (.seq (.w4 68189892346452370 185283100316469374 22485444566652090 39477954531889521) (.w4 131096976998341758 19915396431812610 149256270527667438 266209432540482902))) (.seq (.seq (.w4 149677860488025466 68611623791562082 264667303343493218 229898335959069234) (.w4 162344182702346754 68330140297529354 146872533664476658 68190966094698798)) (.seq (.w4 186692755827667190 143485466547785838 80647779223954 302102426917213218) (.seq (.w4 54124832255715746 167128333688570734 256648740814655858 193449379561408578) (.w4 69327027957732734 422428074711123886 167421040227591690 143346082053819718))))) (.seq (.seq (.seq (.w4 68475322945049094 424822888591853462 119701063020777550 146719517068429202) (.w4 117872051124376762 112243865792614382 75903123229815 302104462731715130)) (.seq (.w4 369230712902980986 250588107366172162 147993593072649206 30903523457339398) (.w4 369229900255560546 366837149278866138 162344118189753334 147568365537658890))) (.seq (.seq (.w4 149684775075125190 264663862892496794 119701062873190914 452125961010884082) (.w4 22460594162184770 186692657160330638 86206116216377418 185988126714335310)) (.seq (.w4 143484053636723250 118854907115931738 167702952381484610 14573298826422730) (.seq (.w4 228393336493387638 33858788692530217 379363812064563654 22413676640010874) (.w4 117732606694073970 71611774439720946 315746219595596945 332925852834273210))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147707711479153610 146863969430609294 149116929100943982 41307661865914402) (.w4 211430539198466 213720034777465954 144049932522030342 266219710355935146)) (.seq (.w4 10630162303488110 166003786709532678 86206811982342686 228351202899592342) (.w4 42995485581972078 277046498245804046 40322490857226582 266210519096033286))) (.seq (.seq (.w4 138839818471575662 86215599661982114 3460942770410534 40328259131736174) (.w4 211473710256458 266206159704227842 379362965956137070 118683856869463098)) (.seq (.w4 410744651454154650 76211516822462370 97887675931505150 38918543492055410) (.w4 152916291208943922 31033520628371826 228355794139808622 144190073226072134)))) (.seq (.seq (.seq (.w4 117731412456312910 167172529032991374 419473197339714501 74953379164000170) (.w4 71017110543602254 147987679157358562 143487566789152770 144337871547338006)) (.seq (.w4 190501347202140562 186692794849242790 121811378021107683 257905255024107698) (.w4 186693967125353110 121819648999789758 147989229519845142 347554824702465202))) (.seq (.seq (.w4 419470165071563154 257949312738201458 222296419816642189 44544976578882650) (.w4 63120765675307606 40745081625446130 181345792382797306 371653950631122302)) (.seq (.w4 63160421417813081 371617348779579833 54254428480545902 71993399352823926) (.seq (.w4 455083707642749494 4293023863604606 193590318799720430 63121860925265282) (.w4 181345693458564042 46797178768167974 211117269911350 58341317494243830)))))) (.seq (.seq (.seq (.seq (.w4 62140018758329622 62564279664320794 297026999602446878 178530965198541862) (.w4 193590318804570094 36251368680002946 30892920282350590 52530799167473494)) (.seq (.w4 52713862592135234 144044821650408854 316876809711976974 1337540880702398) (.w4 416371866060787830 421870738562167346 36241000631833250 34129276924137538))) (.seq (.seq (.w4 146724529018186166 193590318799718230 58723248547239298 66080801359464206) (.w4 107597084907046535 162460641764389982 186411641749183806 146872460828774635)) (.seq (.w4 263431095571780990 79309322283851733 15411173882794290 187960638808985770) (.seq (.w4 147567665461007538 154851381288701314 447908359037059462 68752786456777226) (.w4 198100790625765278 186834704721187250 144191172627992646 154852038419746826))))) (.seq (.seq (.seq (.w4 247069529415549326 116744759971879206 118854907077659882 72272280514274826) (.w4 146583791580417222 186419261319483402 98451600904981767 33005022016249646)) (.seq (.w4 230321738052874722 146583907682170294 472671220648186006 408211281924007566) (.w4 84553743577190706 187679980272030029 68191777826610990 157698935220677674))) (.seq (.seq (.w4 71989637300692622 15274744353198298 14004662423455006 148693715691705530) (.w4 472672509100361590 167835358676459354 182190367508600194 118583070256562575)) (.seq (.w4 116040148714065394 255623782404525286 489276260285884906 74663744147492298) (.seq (.w4 98449702329452450 415542593525975334 115340056269621138 146305937184862678) (.w4 159529664749703794 15306539758715278 0 0))))))))
def a11 : List (Nat × Nat) := [(1952,3310367733279820360669407713898762137350708848438220521609),(913,628941549413731276888199520328),(543,49328189395960108202228136078790628261799560052870),(2711,5152227253428866194014129315217437),(286,705107271305958477563187864765962742267933),(1187,190085919528632993891561261590453949521549958133964829),(1179,23204026038714862515217055652232079395758447067165),(504,77379554472066865926586502),(1189,3089885198652692610677750474544889214508657942406579683352),(1832,348491517859468723467417636348458282721425),(448,174245675893450396787643236611620908498992),(123,3825066661806207657166143339959009849961012936188612073428947206615611373947791417373),(417,281368205269057110570756477996445309356821520274882608),(3351,38884077233715475393298292642740076588),(1082,560821898613945203780178192628534995157016),(1871,69521315225059259356840015),(1307,103678840556627714662601944134911576033926015280430881004157501473),(833,2676410686603709994428114760906739286502899745),(600,1471371587023514022712254850785364998567198768468907622430),(99,1186379183721655505036729860966053265060956959093338481694646701752353),(2169,17008911465736890982545),(108,163168323089324932186912177212337393423396167234448625376707767994972227443297212027961126691647618727993437738631178)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 71861286666673 50033686791651346 159394897459742086 472675472873426182) (.w4 146724529058156514 148693556780535878 117882387913347082 416377672928793778)) (.seq (.w4 186701105286680046 158119640047591019 466901456345039786 157275614356114274) (.w4 195848522424321970 200064449506119806 220755265527285678 413849130972288030))) (.seq (.seq (.w4 323908529934239078 314196445056937682 148272757357224630 139124915146927674) (.w4 148691211992893346 159390074214352042 323948202679938726 160093692734288025)) (.seq (.w4 332071746649788454 186408325945173066 73407958903784618 24570999093278006) (.w4 146872533596049446 20906536244712626 315474172347231958 302094219198137226)))) (.seq (.seq (.seq (.w4 159919992521954682 76774892239264574 188661023402561006 121951642916030378) (.w4 448754832914580906 148267581933556158 167693839516770022 478582341197563174)) (.seq (.w4 64537688564508762 186834927994340782 66359368937836974 458418746419384774) (.w4 159534724251193406 64952302981816114 147572664706990090 146865472926985786))) (.seq (.seq (.w4 192885613669585326 206788105704771586 352479129152718934 170367924431818746) (.w4 170790149925842446 171493858843103994 172056825976918798 172619793110733598)) (.seq (.w4 173182755949450582 174027206650172226 174730782423585622 175012248810754782) (.seq (.w4 175434448391312082 175721227652895434 117873017511678798 159531288301605570) (.w4 237781370475057982 195982920573584678 276480748101243606 468585761744819110)))))) (.seq (.seq (.seq (.seq (.w4 200481881619628042 115208265187535254 193449435285491074 144191258550276862) (.w4 178245427028890054 186693812531041234 168397552715636570 185286029619827374)) (.seq (.w4 159258892878681474 168573779318221342 159532392384113861 211353723595984966) (.w4 83950038640823405 269304961685194870 4439679914411178 40744931016114190))) (.seq (.seq (.w4 470562821348992954 82405229079103850 347271833492459582 168545943842532394) (.w4 408211281924000122 146583748886732634 146865481301430402 53836489624327354)) (.seq (.w4 148268028597700446 183597420270257854 192892305023636670 496703148582310858) (.w4 72411617534227766 24570999086584182 121669979032715994 448754188573149074)))) (.seq (.seq (.seq (.w4 178671775696236330 186692760240198610 144337871541048510 35538240936939522) (.w4 192885613372838006 421723292298974087 279015173873407558 287738991129989174)) (.seq (.w4 159250169823432774 39340528323734046 312970876130100794 35257315733344629) (.w4 158120894183444546 146309506341614758 496746363371197618 143484049153662486))) (.seq (.seq (.w4 144189961482866758 79309287724093498 102248368888688846 68189828199024538) (.w4 437484589326610898 159250169779924710 368911176999184926 276342927070269478)) (.seq (.w4 149679200235237206 240176093836418002 147567661144421418 125611865610455082) (.seq (.w4 200494650532106094 68471371698746682 186692760495140402 192892305023636670) (.w4 155871207666260875 634536590776662 159250169705080950 63100786740374046))))))) (.seq (.seq (.seq (.seq (.seq (.w4 136590614029205658 35963305286501194 125190821399169174 251711564399843630) (.w4 159536528112029854 121671959011595450 150102254549928142 192892305023633390)) (.seq (.w4 25691564652931515 70537534476326 421860718445002898 42151348104538358) (.w4 143204897855187386 379362759683805354 35118828016735594 149679200327248302))) (.seq (.seq (.w4 469859434383617562 375844348405681586 138982103120808294 120696090831423782) (.w4 200494650799753130 413840678369430066 479429227099269366 416092473947133114)) (.seq (.w4 79310056880018622 472672599293767354 159250204177536234 161472554479200798) (.w4 250447310540703610 251713879282231726 69035421087635958 147574516182757522)))) (.seq (.seq (.seq (.w4 132087830542096734 422429273255118746 143494713551818830 187538452487410918) (.w4 192892305023636702 159635262129639490 233875089033993166 159535033748885945)) (.seq (.w4 159948171012276394 280712377386995678 123361294286526806 70021270936031298) (.w4 448743562615130634 413840695549824534 228491815961694190 187960664686146874))) (.seq (.seq (.w4 186841713926278826 379362760057499366 329645142870134862 778623929620598) (.w4 5141790971075534 379362768246483110 368956199890915310 366169672530598238)) (.seq (.w4 226813407073606893 85501771619048434 68189827928493390 69035897826521554) (.seq (.w4 143494713612251282 479433427614504166 416092473947133114 146873994139866302) (.w4 379362759792334058 90463524046968170 71311526134861 36383585282494798)))))) (.seq (.seq (.seq (.seq (.w4 90435250288136566 141375688432357822 366141450321203098 147569168699566326) (.w4 250448478895804390 227788063927243998 68472819085555002 472679746159717938)) (.seq (.w4 159671162690802094 29627166858909034 268743059866321918 159815099819169794) (.w4 79309322196160966 154888170923429810 15411173875585462 144196730311999914))) (.seq (.seq (.w4 187538447885872826 82405632801966438 136307940824516498 200486666455549866) (.w4 145457943204010958 132087830542096714 422429273255118746 146871146331452538)) (.seq (.w4 294180695963931066 160093769973310706 215121539607630274 159244921202741686) (.seq (.w4 159672798906624542 376377384897549674 140531263502222342 200351391906469858) (.w4 149680205267277378 302093961786595299 46374671041627926 192886635698655686))))) (.seq (.seq (.seq (.w4 159808361122661671 46380434984473026 39900849683504786 215122119635959826) (.w4 153197555845899506 150098711378725598 250446799516405538 188663076497463626)) (.seq (.w4 132087881810251874 422437669916182426 186702909246223482 192892305023636670) (.w4 202732371356061355 42011675775280226 375703606524973498 149679187564626798))) (.seq (.seq (.w4 144895130890473846 232007259541121463 329115898617069570 159953028188025914) (.w4 375703602229874574 159537520315404662 375112057467377002 50033910438888946)) (.seq (.w4 42010915820863506 211430698951903 379363786159892562 98876612491707338) (.seq (.w4 29626171306480002 421724365834752054 114351320329685858 167701346790344602) (.w4 27339188227609250 312227460329181230 8875 0))))))))
def a12 : List (Nat × Nat) := [(108,21559580210917580343188187294426399972282876657697),(1946,8302016730598544121994),(2301,20463453982919402769134975252445460662627319775264),(2322,393618656360670323110720952496968225771140498552586284),(1324,153414924781128938393267733283441605347692179328737324),(1634,345748155015744427883843282939544399642653),(363,384643666461900347804748839511535282254666798295605292),(1197,21783650491531588627672979655026375255490153179924471437741143867770781701),(1249,47136260270816307665159831662341441502113639530501),(706,386137047103695531042855849654863019279663409505198124),(1623,675159432882769228482101454566804892778513),(2364,371174741749526304105539757371740391927024484232732701),(1528,3040663484412309050460458459167562874252182838966768369693),(938,4442342931204442803756176308183084),(2669,2865992883247885225673567611960368528504389661),(2359,37220980330022557095611173142882680861),(2580,106692426510477179350425629),(216,33234554015489153607419264297765011460),(2218,1888263507943551577669207732979704454613676337420577185796)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 59758253296001705 26389127328761202 70375187218454 39478083144197138) (.w4 146579024018867294 316453862703301890 193730274857390198 379363786262777954)) (.seq (.w4 184335385877222458 42021640215795301 45107771757505054 64670844419014910) (.w4 362189594936673934 158123367846576970 46097151799135314 167842161662567202))) (.seq (.seq (.w4 192885587683906946 149539489274735134 38633727201940599 215272490532016298) (.w4 129556252090635462 36240833259180406 146583718518129662 190500188619221638)) (.seq (.w4 131945280267818174 68754161135847314 69317085101895710 183878646375188398) (.w4 167842161662567202 182196255908630626 421872121268737406 339077419333129602)))) (.seq (.seq (.seq (.w4 212161766025004390 35542471486276850 45107771757105262 40923988180140286) (.w4 377255524343415069 71586373370154 36389795763519506 184300467969917034)) (.seq (.w4 140812734072951194 149680222649389498 8938207090512954 192885403043311318) (.w4 158550721478300791 179098549665071106 203019983934653798 139686829872195662))) (.seq (.seq (.w4 126878477318820294 69315320018308978 69174578090543010 413851291573223678) (.w4 167693839516774098 159250165484950914 147567772838079006 153194132654724154)) (.seq (.w4 203156120464495978 160090493263349434 325601052080541258 308150690060243062) (.seq (.w4 51581911126447754 353331947046286 10766424302223362 213578220572967210) (.w4 193590318836945958 149397411940210050 45107771789348962 158511221773242626)))))) (.seq (.seq (.seq (.seq (.w4 35541015579932350 315475658400400394 159248950052598406 181345693501565470) (.w4 29498875864781862 68752851040670094 118857565727822246 342631988917902102)) (.seq (.w4 186690892241512078 472671259296994258 118010821446934362 118581789043305810) (.w4 186699456406292370 155839030448034962 19084711013195330 412159439127253110))) (.seq (.seq (.w4 110693429910376902 200213029464641602 140818493770634806 306034710107196990) (.w4 144331734021248950 45108802478871698 86065825433325826 147566857950403350)) (.seq (.w4 379362760057495386 384395375914855762 293935125798654098 483936400452298418) (.seq (.w4 415542494735960426 160093417855848334 49481805027680822 10485275742502934) (.w4 186692760282011194 79870721689981990 86065825433325826 147566857950403350))))) (.seq (.seq (.seq (.w4 379362760057495386 8063332052708690 48491106382841494 44020165682201458) (.w4 326028392652277133 48523765319407022 148130465077600661 202737233355280770)) (.seq (.w4 24569775264957370 71650929743210 146022601689498982 140392699223675098) (.w4 483934072244998134 158966345399470418 68754053449199042 415530898371710682))) (.seq (.seq (.w4 8096930391986238 361247833923850 50033910129688582 634802654217582) (.w4 159667962892064394 79870004581832250 193731060621182974 178537081211392078)) (.seq (.w4 147567772867695578 150097908002260254 48523653779105142 109848236165634481) (.seq (.w4 140811961128356915 34129865424834946 159670582619214246 277892366384170154) (.w4 73832763032934 416384686642890642 379362759791150434 147568795069780954))))))) (.seq (.seq (.seq (.seq (.seq (.w4 337422708956529950 103240324738028906 158121559711757146 159671531853785622) (.w4 42011241967977498 4019855620772290 45111091961078734 379362759791153230)) (.seq (.w4 46096030847407142 337459199270916266 10916559179154833 193590318874829858) (.w4 225008459871097890 419481997853660817 126737606644272426 137150789147494290))) (.seq (.seq (.w4 128288369009823550 160093770088255210 149676348301051786 379362759791284302) (.w4 115348752394589546 128286758389493902 494766877736744019 412411125418100946)) (.seq (.w4 118012762821965458 126315789619998155 95115944221280910 157699729524202169) (.w4 34129865423131074 13023082027100810 154886281237041270 79870949472808594)))) (.seq (.seq (.seq (.w4 118585698870298858 186692738725645550 255063207461336186 115344329737440534) (.w4 157664692569706614 136449562966432442 382176186651181930 147992545077699502)) (.seq (.w4 93383797172408394 383159893075889378 167835358432409130 110553697436243330) (.w4 37647631483113846 10918985852459478 19632903524384974 643199576900094))) (.seq (.seq (.w4 67907257923346470 178672145048208554 13023751904891866 403288029702728338) (.w4 117870495173808258 251007451657077930 155867165818426018 70584388397771974)) (.seq (.w4 199930283163716558 471548963088438838 383444112522807298 143074704475360462) (.seq (.w4 68190854457144442 157278604014987914 387098481074931659 157697380079968774) (.w4 70134268089928442 479425512017958062 414405410776492794 471552575012933966)))))) (.seq (.seq (.seq (.seq (.w4 383444112522808526 146724533353382258 68190854375871634 193448138522307210) (.w4 157278509530550578 181345714963297402 159391117741200422 81841489055230535)) (.seq (.w4 68189630319766514 416384660889480530 105909063954008826 107880982234598330) (.w4 167842160549399954 105909063954011098 105661961611316154 257203345581225793))) (.seq (.seq (.w4 34551438070187094 65232888902385682 484499723617636398 337855418421028610) (.w4 402162241401325410 181352333796641046 408214206793845030 416373940344140922)) (.seq (.w4 47221982281281170 160092112326426738 110833798028530038 105627954027236422) (.seq (.w4 107879844106014778 193731056296332690 159353245772877894 342629940333327818) (.w4 484527615309065762 120133978519178681 188663106538900682 159527366894368202))))) (.seq (.seq (.seq (.w4 107879651038803526 82405044343868818 69033896358119314 106188524581227474) (.w4 154884859437321578 315045730726023622 433414446681495038 106329270717977786)) (.seq (.w4 106470016729024422 500393830132779987 147995087644468354 123643533721937854) (.w4 383442953055706126 153196542200971634 106610805713995698 188667221128842186))) (.seq (.seq (.w4 193590318800637130 317579745309562242 493893343707642 57632214142878938) (.w4 80294445851410438 4015478980939506 43558263394861330 159386646657182102)) (.seq (.w4 154886109357343750 63967205231201663 145320534312560574 128288909307118598) (.seq (.w4 219238261357089210 144469671323701465 272505602539330526 284755441702735422) (.w4 148980022649357098 63967136514901718 181769642 0))))))))
def a13 : List (Nat × Nat) := [(2677,21270224078382086415889589923284754443),(290,21270224038766191327243090469182480395),(1309,2865990157000697918753701708873672887047127072),(152,85406955636991638994462763093311455237),(608,1477488847089189242899403542511377014062111814582792355845),(1733,2431064375634640480176131988902950291492659216),(312,2596448040076840404199290628677637),(780,1109269539724171678598470819985),(2397,22746849560041821182018962283858429068717016195077),(1598,539771176974108180984365293573),(481,344401980843819828997738147016614387130412),(3348,348491185451050296743624824195091088670895),(3515,18727720065551606943219299296926738479005020815499),(2930,27118630562715342469894495614822105302498398344939218593169440),(675,852707465946745942427911699413455029544951832052254973970668713533472),(2722,5999179523180105933162931700157566635353841708),(819,42020993437430563452165303266307685185390698029085),(2705,189335895212975115604623348680001832730184031536513053),(750,2709641452054704854801636714580051473279994124029774790684),(756,133896098588204894750572588),(863,22247605755016999064326757166575470159438871219044555793227820),(2543,157164468164042087463184497836760328010924280915419575637650817030),(1557,45309372140486390732660141693658417129173985648684),(614,3122376582269491756662835608691748840514248724),(1936,149916136806244126821785745),(1386,707805840756253038432742634917232050961809563767440741341915156600256610789875726)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 65096991978886569 502298868778606 55522646751118782 50737065131972394) (.w4 210614757413163162 56084638643979774 133920470437695618 413843259694057374)) (.seq (.w4 383870117539161566 148693668518236598 186692841758327998 147001953729974346) (.w4 213995759976650238 159950206399352902 383867931345328323 147576079483077042))) (.seq (.seq (.w4 305908227522372986 10489416290212034 146724528924329054 183738707415598086) (.w4 193589279492216274 24560403470422138 224445647336572790 497007194997385)) (.seq (.w4 61579121584316638 196968929127891882 24559797722360110 159950206501195810) (.w4 418594486760572474 159497608162915882 121678431801904538 418636481877576898)))) (.seq (.seq (.seq (.w4 159250169817018810 68190854537710979 115066767684215274 143072114539836538) (.w4 158545455913176450 186693077960033226 335838545809183934 68472345405391270)) (.seq (.w4 80294476263791470 303363167418913938 36389455399323650 272683322686253554) (.w4 154884515884119562 305474345649506210 303363631454955018 143065354371534022))) (.seq (.seq (.w4 383159893026223226 158553238331405866 30763444327850475 479427011132732390) (.w4 17950246943531254 148266963412661338 230607727108755558 181345792350692238)) (.seq (.w4 154886727695674002 159400253160494466 186693117038371306 472671220648187070) (.seq (.w4 144186757281153322 146719873153831350 408213884667764570 200064556988806235) (.w4 249180548757130334 496597105059238342 377812727736111438 283098184640694674)))))) (.seq (.seq (.seq (.seq (.w4 282395424883278758 159529540333810810 146872026797901826 19070249827635874) (.w4 186274635574248542 159956202167799006 496594317312202782 298867586507410734)) (.seq (.w4 203583316334814730 86917135244531266 217373725950293410 146724533353382430) (.w4 117882071408252050 72132831375462470 146864029802500470 95351944411416466))) (.seq (.seq (.w4 129129233392143862 115868772326246306 186837062674486446 116332335339212874) (.w4 96382676106284630 19352600797578341 159809482221749102 266209432522266654)) (.seq (.w4 68192967773719946 86911938292297362 282393367490147450 384575643139377050) (.seq (.w4 68754100763438418 157668652263222818 146297613506381922 146441795834288950) (.w4 203723727405654318 483084081108948546 282395424852086154 159529540333810810))))) (.seq (.seq (.seq (.w4 146168339356125186 95352172044683154 159573808377826806 316629050014507813) (.w4 111539186490216845 203616430486391914 154886487177501809 199923707726076350)) (.seq (.w4 308150943613923038 43278287702139450 72643098252326 75228025158177442) (.w4 193449585652340770 417228965268752290 282395424883414202 266207160530187386))) (.seq (.seq (.w4 144198014482452590 147567781437150875 43281259816494130 147576052470482302) (.w4 459863494993063818 143064525407063238 472671370866659362 203757374218505494)) (.seq (.w4 116895130674859541 316595197274425898 115066161995262450 266217416843924986) (.seq (.w4 159258892895719534 488822699611722778 186127843310899262 9361123944108058) (.w4 374582070478442934 153196477853667762 43277750614699346 147993592969233790))))))) (.seq (.seq (.seq (.seq (.seq (.w4 159637714374562222 308017335609796890 148274655745085482 326030033584333490) (.w4 146161536161747022 49470032469623126 159250006600254446 321378558289839014)) (.seq (.w4 181063178975248626 428170331093933454 115059186859184234 383584888835749538) (.w4 8523966341124194 117873863597031794 282394136387850670 12045512874201122))) (.seq (.seq (.w4 266209685868576890 273671924154732654 47640007040106738 8555675964740994) (.w4 68189402809182545 121107050536308234 186843440826756610 308289993158758830)) (.seq (.w4 147994087030071966 197953314128987342 123087391199661326 311845001994244402) (.w4 342628973909445933 186691789826497390 151757737892320758 278320806564400450)))) (.seq (.seq (.seq (.w4 410040697504076174 212586564050686394 68751347811297118 204284293433989042) (.w4 61022120163487338 180927754726346870 147568816605827502 154884236717138590)) (.seq (.w4 72133617240834290 44544388012383630 194008596986398026 117592212576605582) (.w4 64575780516073906 77056139347825025 84236212564864274 79036475904958122))) (.seq (.seq (.w4 28782785753843678 72136580771814798 181063900970552590 74946468578398638) (.w4 158547294127983418 418062807330008450 69316251838780922 125474087584992570)) (.seq (.w4 197818997845591954 66358209133970227 143908838655988110 214284098419888582) (.seq (.w4 70863737385725190 282394286791004418 86206116216113154 74955651252825426) (.w4 68752851188909970 64569359543905898 155879191813230809 158123453924575070)))))) (.seq (.seq (.seq (.seq (.w4 32874717021932650 16115642920144898 159671518846582786 213430989006646658) (.w4 68189411269480102 266210613958094442 197953314015481966 144331154444061966)) (.seq (.w4 236511430201213747 190351428100626322 147988099787719474 28828458402908162) (.w4 411739052157775117 486047904916774006 272683395700687882 145315973132917314))) (.seq (.seq (.w4 192470972988065794 28785543148802722 12318062963003490 148276657097211914) (.w4 144479415321334190 223147111453764082 160090003705899002 147993593073962406)) (.seq (.w4 167835328366849362 147564135005623322 318279348186841438 159642486062911606) (.seq (.w4 146438437259523702 360083343049827674 12316499582060434 115766297287131146) (.w4 266210768305457706 408212673555140718 154886465859162786 278698206403035954))))) (.seq (.seq (.seq (.w4 159817608294118950 486886213981901134 160092872673403282 8666993126609294) (.w4 86908064229298394 408211286283197838 159249993705787470 439736363304685874)) (.seq (.w4 418062807380593302 147569293301451306 13019221002200339 486886165741798382) (.w4 330241459198562750 153201477154839734 214277265014863406 130401604633299014))) (.seq (.seq (.w4 487740598597915078 212308988880828018 147993593072788754 72136580803662910) (.w4 181063900897807630 74943591014273454 439736363400760814 418062807380593910)) (.seq (.w4 147569293301451306 415672696904258619 75097887633903722 320852330133786722) (.seq (.w4 296745988497810701 493918217546302558 159913485499048562 66082665465591430) (.w4 18542729155385898 0 0 0))))))))
def a14 : List (Nat × Nat) := [(2635,702363909354848414349692696134855126515752),(1399,47136237976881409034537757162401930751206171705384),(1594,37887196833890597726885933093507940396),(864,47136059573642079724915178707220361515614050041900),(105,85737741269510870129658913657498869776),(2386,37388979741723099253515608542239883403),(2170,239472982935476292763762440259020110798272861969940509),(3350,5753871325995964753316092701252052815251341341),(1544,386138417462232159636148614199443959364551425420279852),(684,12656108469378465917115467864083311323250418819707619828129852),(1741,98742025510210535513442057690121788453116877444090785251197321260),(2249,699662753435223458218322172385847859838981),(1446,2636067450432292012450418283844461556221884904590388068381),(2725,46953249205344565700524828954564191352387157598213),(30,699657934983746183373347620935232091684869),(60,155350509888108414636367879),(2215,699657934983738746665467064592680175779847),(1755,67103426701385891113476235),(204,306290355890693684019246104204037377818668),(650,319902813642027534359169879321487514075180),(3467,316938039897611725937460879367),(1294,306291020504691576477182556096569180487724),(2279,545852963733376148567074625829809561001991),(119,15347194592130303650050207780331822847623235166212),(131,13529073281652584633492734917455504158237604916619145132534128397285875569299823056979227296408804642054278807556)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 19071130162758157 71543453450722 310270656273646046 214277625792106534) (.w4 86907561826125894 180926659269172190 181063900698449254 379362764021762054)) (.seq (.w4 266206039557090642 182189477478895726 325882539831266726 153193153737728442) (.w4 266206039707164130 146731289300504686 159390731194143766 406776317319391774))) (.seq (.seq (.w4 486742766135607542 68189411348777622 182198098690641318 147993593073699370) (.w4 72274741326188618 145323914632827314 334186833762355755 68754775013526774)) (.seq (.w4 439747040805848978 364284105130258 308295164171587702 377813754346539562) (.w4 147993593069506594 194012501244974098 197953314116932258 408220662207416326)))) (.seq (.seq (.seq (.w4 491249083346162106 410616493740330922 266215411479286978 117592208278229102) (.w4 62984551140364722 180786711958847498 141101488080393610 486747542145512971)) (.seq (.w4 157285162171176066 13027488507431466 43699005188674910 308286797535053566) (.w4 181063900698317842 391614153978217482 379362763979558986 159676376565886290))) (.seq (.seq (.w4 485729528584805774 361071451853755522 410603785060422006 160090003536154882) (.w4 185292854280399870 147993593170038754 192464036643020634 379362764021762054)) (.seq (.w4 317719404858912082 43699005214623114 167835375644516922 147852571189285914) (.seq (.w4 143062309306185194 117592045068030062 352137937628498 194012144870425814) (.w4 68189600346870434 317719404993130706 367508982019854770 153200579495400606)))))) (.seq (.seq (.seq (.seq (.w4 408213601366515170 12324226268473886 308286797535053134 181063900698317842) (.w4 487869390926225850 35400278299184750 95357862622069762 148276215058597794)) (.seq (.w4 197811056289456966 379362763979560442 182158766213246290 36385440514903462) (.w4 146723348016464898 257733741102698930 349634972890497394 410463537070021842))) (.seq (.seq (.w4 68191142311563522 143064182070784046 146727449600138638 117588377155211938) (.w4 157278646659001682 303791659243604522 159388957365442090 190359420178901534)) (.seq (.w4 275922243596128294 354006258758350 49755111051694338 325887389128796170) (.seq (.w4 199641013082989398 180922518921874854 197812065515148686 159388794074895866) (.w4 147568129561143838 269163240502268314 209603976736088990 70869788641792038))))) (.seq (.seq (.seq (.w4 360641332324139018 167834976340616090 91554535868404762 349676727650164194) (.w4 147569293497274810 318324591520457146 212306656939807169 86909966818414394)) (.seq (.w4 153205282410399650 148274810624487018 266209325197632342 181063900780630126) (.w4 486330848673994234 379362764096475234 269163240502267978 486364246513099678))) (.seq (.seq (.w4 148281815638023377 160098820951969382 91554536126756350 303786372186971618) (.w4 181063900686127546 379362764021765622 490977633020783954 489003366343577610)) (.seq (.w4 117588377009466242 35407936227316146 266210484855846514 303796701433630830) (.seq (.w4 280845895106737739 115619551167323718 253412666748667870 151790262452297286) (.w4 153197164871235202 157279703388725694 146160767296812618 117595442664519158))))))) (.seq (.seq (.seq (.seq (.seq (.w4 192605126362728454 180788881033073074 266209432601169994 303821457856204910) (.w4 154882003252489337 414410543390200066 68754122155297974 225535383578544026)) (.seq (.w4 146873993920450170 115065964305913338 154853305701959686 137864500014066810) (.w4 86204153501526562 116572214635204718 252521798079938930 232852453337401514))) (.seq (.seq (.w4 116605684255230166 225536624748205886 120686238351430042 69034265705647442) (.w4 434672236171440402 72272211520728970 282394286791004238 159248065549374650)) (.seq (.w4 51722922363432274 140527389348794810 279719570038657182 109115275306540430) (.w4 353335472582625386 496453579823975458 86907828123930098 146583748589192466)))) (.seq (.seq (.seq (.w4 472672388844559758 314200967881493782 45952712126304930 146167312753033226) (.w4 379362759730074866 374444763334151582 91703188993413146 125612058859080874)) (.seq (.w4 115865988933686418 186832561407335750 214138398998761546 91692563230296150) (.w4 80017278816685978 283098184505297298 43559646363189554 374577947183617606))) (.seq (.seq (.w4 256076724293416250 472670451783765362 251010964980174922 408217702964338062) (.w4 415425624454272238 84656608219051781 225226593655130198 310086746509216874)) (.seq (.w4 225255149771489978 481254283407069626 72272288823314834 167834319058441610) (.seq (.w4 180782825326191034 147993593084580890 310153983164493138 154883802891095553) (.w4 10489175836398878 263671686623727514 190494308856699754 139414181296280226)))))) (.seq (.seq (.seq (.seq (.w4 193739783635406418 159387295128553362 256075693438209518 117871162041118238) (.w4 310120757296706682 185286656665914782 149546039068007822 68189646637994042)) (.seq (.w4 342636051997988066 148693445320710546 186692038681628782 331370460123400319) (.w4 118722527965682066 145454528878675866 186702703274428486 185285767823561134))) (.seq (.seq (.w4 282394286791004230 472573759144792070 352912285501954493 190634754357659994) (.w4 84796675426554306 90286103226423218 68752352928139346 415672971632117650)) (.seq (.w4 28795503418879594 181063256428846114 472532153913908334 185285307975798190) (.seq (.w4 408213601380667462 277189880406057582 93806211209570790 19076563512801058) (.w4 145311587723444522 472387654311416142 136167765900070074 69034033815423734))))) (.seq (.seq (.seq (.w4 118574965398243218 342631228825996594 147993593072789086 472672552295669594) (.w4 167835109336491678 303789683456415106 4332138239168818 448895020437550145)) (.seq (.w4 483085150485677970 380770155340341734 43286186095484610 181346157558563158) (.w4 13023081903755938 121823034567723627 159638573385717298 147712994353811354))) (.seq (.seq (.w4 125467473275073626 374582675828704462 256222504283612678 167833979778307106) (.w4 159391109175387190 186696896291740782 144476302631963926 153193797685678298)) (.seq (.w4 147993593316444582 326163654402153587 197812933090674578 199957324399973942) (.seq (.w4 114211970278306801 68752344037527214 342629042611359030 141374687647045170) (.w4 127197202755425426 326452451930350057 326486335208236214 0))))))))
def a15 : List (Nat × Nat) := [(1937,1563334041025270606294398725795890885513383906423832928316),(2158,557133470315707859203661332511),(1602,190833934558505772444242714389381756027047424066805804),(828,2230308660376576314356214482508716745116975133),(1819,5172571584518145016612354362245164),(896,43939236635814765705835979270222577863465395912843),(651,90060308475930119745114004667812380812),(2660,6066149821895992782479836953675349600538574988),(1600,42373645575621829826799041439098683534),(2203,5172571588144922475456241617821740),(543,1563325809848038009640020139435395560711002193624218828934),(3357,23295191475556888015595004100151767363252476510252),(631,2843651301506868093391200560206773636378877996),(30,1563325061559199704384835030768857901568031710137475883052),(3344,172126987609926469270848589101428435048901029838020684),(666,46953037355075480269777605637500508214872611479581),(1647,5132006768635941244192777483460684),(1820,347125403218799205093096544774295891836959),(903,186345937117585043085331276530689982767022937425051677),(2319,1919280046239894958537178684468529181398201740113014436281733330690792308896772478667751044669469)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 185286716796118077 34133249846744250 36382691667677442 147993593174888902) (.w4 326488246245200178 54266170995184025 439598409023038518 343761277873108514)) (.seq (.w4 69316694181480586 185291359628627262 381333050268521658 413276560267743286) (.w4 86910074163102730 154889425072099298 146723240456948114 87332243784539534))) (.seq (.seq (.w4 84758069357906 375981856213369530 197811404284306486 67207036248853818) (.w4 147993593174885322 86206438363697226 256260239556546818 380766475211579785)) (.seq (.w4 31042243499196418 167830565162920750 140954506759442878 237217900812767110) (.w4 147993593120493658 86206438363696406 87332243727651074 299810530439408978)))) (.seq (.seq (.seq (.w4 17944753495941326 299996436912224042 54114313748153438 93813156022912002) (.w4 87332244001853450 86206438366977422 193456135377981698 193730274606388606)) (.seq (.w4 283093459983959555 8657007096441494 439599079262192950 193729634626900642) (.w4 186833532197737850 86910074211602738 342629042564959466 408212682459517018))) (.seq (.seq (.w4 256217478917852550 115066216635012282 256217478918377906 409341862436516986) (.w4 115057455951711806 285629457868959091 343757863083117482 102390206136133366)) (.seq (.w4 98870407070944062 158542887388523902 122522998430052126 127159308016225650) (.seq (.w4 30333805821104514 413280090612892522 409339866143590222 115066161886069770) (.w4 159391242206256238 146724529017787538 158122977060926586 266207624392682070)))))) (.seq (.seq (.seq (.seq (.w4 153195386886492270 297417379223767462 54536113930966158 231728709164400754) (.w4 41729977849027670 17944753467752450 321374074027443406 322509307206378454)) (.seq (.w4 282397430490932110 151797018539659338 154886122341075378 408211737259608466) (.w4 146865477006463106 167834993392948186 491500268099147138 458600749146650014))) (.seq (.seq (.w4 159951872941428286 185284784059523982 117872124174996666 30760157534203218) (.w4 4025499179628330 17804011717591738 158540795664738886 200763360766526962)) (.seq (.w4 374582517152036534 151789884910938770 87335430656692482 185285312284002726) (.w4 186700735993814414 193590318801949886 492833412027060302 279156516960281817)))) (.seq (.seq (.seq (.w4 157700790622556186 33570287226392306 321378880202805310 13029919574924582) (.w4 146872026899353606 181344813033792186 146723347948966562 185295534412731970)) (.seq (.w4 43276779990750394 10767751446987422 147574687636586506 148417518264094722) (.w4 63968725498140086 66367155468447298 214136974121698290 14294959119999598))) (.seq (.seq (.w4 71989667097018662 143067669318937154 117882071408254350 121813834712165714) (.w4 193453223416510134 193730274638499990 479428067457306734 53556316062160018)) (.seq (.w4 49892760324481858 9641851540145590 374574154550413110 310120421126803554) (.seq (.w4 193730274607439246 374574145960223554 138841201482895458 158549012291324198) (.w4 121820753838546214 51444227173070518 216954812055330087 256916695303396366))))))) (.seq (.seq (.seq (.seq (.seq (.w4 36382666091725126 120123958288650694 68189604590194010 353323979357620122) (.w4 134618699945424638 266209325206021046 472671332407775342 146865472911510806)) (.seq (.w4 121814208350327842 53554129925650102 43699005219349314 353825857274206) (.w4 43417521606558934 153195185016220054 159674692944856502 47226857003451831))) (.seq (.seq (.w4 310116135924336478 64958363281720758 317575471816048650 147993593073707414) (.w4 181346161653518778 262586881077744678 40752142395053965 80073232549142)) (.seq (.w4 316591005182534222 181346161653518790 147993592969237542 98276160701793590) (.w4 78193227619965254 81846557048381058 277042156139516122 115898071430146834)))) (.seq (.seq (.seq (.w4 72133634459636086 203447560671399914 116322547127749126 68752344043292974) (.w4 200768141135514922 231875464190174730 185285462641030558 193590318928302150)) (.seq (.w4 167834993392947278 472672556384327042 159674499907259670 146160286499279278) (.w4 203475740195750894 185846793341843237 342625546574957866 146864042479789662))) (.seq (.seq (.w4 408212682449949882 33007401491569778 121953550065930690 4339254999585026) (.w4 295628532508598173 21322539116462978 56928324777608082 220889006291095998)) (.seq (.w4 191342565017718674 148274707135795322 139413283648123350 126034249850095506) (.seq (.w4 121949164842720610 60447037006619110 167833928205412614 256225055213294978) (.w4 146871146331448990 35399938779321490 159949162834364278 9398743753758358)))))) (.seq (.seq (.seq (.seq (.w4 45952686439734865 60306024556331314 374582516891977150 67208062868466206) (.w4 145036614257443754 148268187826331662 309702547604579462 9363928795776506)) (.seq (.w4 67202281742468406 266206039597846978 193590318814007406 167834989282398638) (.w4 384571763789108610 124204555136742878 68754938210225646 419480765290448786))) (.seq (.seq (.w4 317996357224431914 36382283841479430 193590318801818054 167834993392947278) (.w4 408212682449950082 144337871541050482 266207010260455834 74632632165273710)) (.seq (.w4 252563909189503146 121951458379901418 186696896293048578 60494393283130490) (.seq (.w4 146579294763824217 93772853155268470 159248950070806318 60411853713254942) (.w4 82687215111970118 118573432094394458 483091885054954802 186834713202600626))))) (.seq (.seq (.seq (.w4 305334853865901334 379362759997460738 220889225436768947 148412146236067730) (.w4 346714316845547522 419477329378216214 82546160053587834 125469560434919314)) (.seq (.w4 79458048291704318 9363718331895178 266209840517027822 117882071319122030) (.w4 347837575349218642 185285385571471790 81810244112159130 185855555154283514))) (.seq (.seq (.w4 145314839475196302 139826794579698050 147993593072783514 203440878022243450) (.w4 185291449898700166 98729871444611150 114634311429328754 231875468274108330)) (.seq (.w4 159674499636860910 379362759791160658 153195181035654331 408212682449948742) (.seq (.w4 266209844811204910 65352187091161198 306034057182773270 144185954459131586) (.w4 451917278 0 0 0))))))))
def a16 : List (Nat × Nat) := [(1820,37388959454360223733963755558275711020),(2908,626470505961001391512261632139),(903,4888617849462558720881877112651820),(1865,344405636727947713024782786456081488478252),(30,41873501431678923096588262619495227423),(1445,326708461203542897284482141344031006097439),(1513,47135713902558943259165443800404753661314424102941),(66,2230308657219375927578132199558633818056548381),(1531,343044507260261481778660276427616892059679),(814,347127895663312743340220771716798110597151),(3447,20593324215215938184803984205311890082045093731946939989768836367765352676052327226341420650609962805398088179717)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 315463082305730013 123498256342648314 68754053476979142 342495134054288690) (.w4 158547358488140222 147993593070687894 167834989065868666 408212682183611778)) (.seq (.w4 379362759765990514 290421404612335255 15840232431748006 55952315198280834) (.w4 39618103377069730 31878795659904578 351863048963570 19783020944883718))) (.seq (.seq (.w4 19070515953205806 50328807156027802 145326504207778670 143908958923861190) (.w4 366275943166719750 68189402679806710 118856427536582562 121815372449129994)) (.seq (.w4 266209432666312674 193590318928302190 167834993392948190 117882071319123330) (.w4 159255083234434162 71992879754979870 118618976053563698 160099344840203201)))) (.seq (.seq (.seq (.w4 203582457440311698 98448783023879942 415529515344791634 148268578273570450) (.w4 146865472667853766 186694190482134050 159252287171802234 203440766096189982)) (.seq (.w4 118576215232294226 144190429598260622 98590804739004059 483795714514822666) (.w4 186692644211996350 403290751953242110 160103309239321586 79038520387646530))) (.seq (.seq (.w4 158541787991707906 71990843952674494 146585913299505458 159675298528828814) (.w4 117882071319121998 203483681695666606 80013009688405805 185285630098344338)) (.seq (.w4 188671060955959406 157664790992586882 403295541912351958 206828155657457658) (.seq (.w4 167838072852126686 67211842333250946 43417521640374274 26671087631139322) (.w4 70028331553062930 86910237431892054 147563387545784578 91692563275518402)))))) (.seq (.seq (.seq (.seq (.w4 186693933074289958 121112621098538174 159258892831495830 147993593084979742) (.w4 138840045984001362 146307565151391066 185004314026249630 157274893075557086)) (.seq (.w4 261422536854145026 158541066322383106 62981428456259706 492592010429086) (.w4 43559831131850614 317579955860997338 121119239780379030 117873855010245834))) (.seq (.seq (.w4 159250165522183290 147993593108834846 342596440626638162 125900169952169370) (.w4 69034059545251126 144189278483199366 186694319359070318 142194761202341054)) (.seq (.w4 248901264101805378 120686238245923386 122525472022400338 117588377124408690) (.w4 330631902943973450 69045273771967498 436501844992922050 153197113707669002)))) (.seq (.seq (.seq (.w4 186694315016402310 66361314274251966 159671158281015750 115066162176928966) (.w4 159387411468328794 147993593316447894 383870014569098439 42715539313465478)) (.seq (.w4 154891697401430018 247071371808804986 155871134336492746 399346254667396210) (.w4 417220809114191534 146579101740631130 145465515205265230 408217703231326278))) (.seq (.seq (.w4 256076745620927610 127723787088498762 197816996091987874 330667403093841082) (.w4 236231630266896690 136171463730605430 35540654722452714 148271825323362126)) (.seq (.w4 436507776381028422 197814354981236306 408217702964338062 158555205416588474) (.seq (.w4 145461495113357419 63967462893098434 213187204548690 54263946410012306) (.w4 322226466225459318 408217702960799598 159949163125870666 181346161761128602))))))) (.seq (.seq (.seq (.seq (.seq (.w4 315463082305721382 193449589923185650 63130833223327599 220902234879363806) (.w4 305336893874966066 72110617071874 408213648410485510 181346462301229130)) (.seq (.w4 159391117741200422 147993593085232042 299983457557584007 159811869764821162) (.w4 157286588009222450 147848491872358398 280846414779588770 74535242675722950))) (.seq (.seq (.w4 366272743105705074 68189411269479918 127872809707838186 146583748560105918) (.w4 193458102772244314 159949162824144258 347555743899521434 347591276105502618)) (.seq (.w4 200491828838994225 366275874329142790 148279745195871726 140536988687213510) (.w4 408217702964338062 347837541191062714 181346462301230226 159953019746718370)))) (.seq (.seq (.seq (.w4 68195884056487575 153198440638394678 347556113282439302 408217702963025042) (.w4 33007805259265146 147993593083924930 366272957949060759 127872809384349166)) (.seq (.w4 148694810885435838 342495954493546351 125478648721389334 322223004728231826) (.w4 160093770203205890 347555795252479854 147993593108828610 472672552295669594))) (.seq (.seq (.w4 181346462301229466 347591276096459426 347554945237464721 408214739447518870) (.w4 115059606866858058 420460480583935638 146724486056840846 32876546716896911)) (.seq (.w4 146579178807431230 403288110526861758 119419759780246574 124911536883830878) (.seq (.w4 82827673473981346 74533988574103466 434671471703569522 147993593073048686) (.w4 472671332524957530 252806730473868490 62147277111623958 47223064506991490)))))) (.seq (.seq (.seq (.seq (.w4 340805352430440554 35537223262870230 9642439980159386 27656245754529590) (.w4 634132634206210 159957220094837982 193589949469103482 297453108024082707)) (.seq (.w4 260439478944863682 36248882024880854 34143231570546722 54266759492734946) (.w4 181345856710844666 260475814481564322 157700884845105777 266217417094137574))) (.seq (.seq (.w4 159391117741199470 241687433873002946 68472406628697406 261425865498240826) (.w4 146158332178403586 159809074013995282 141093646519964098 266209325197758362)) (.seq (.w4 117882071281897582 193447373739470162 190494399002645886 186834713238385978) (.seq (.w4 167834989224858722 493300632851842 10767626951132378 43558263443883290) (.w4 374574145960215314 304243768904454578 118572444232391381 195981417482356634))))) (.seq (.seq (.seq (.w4 146726779590089990 188671060802745466 146862019513748850 43699005188669946) (.w4 45951118549911294 27656245754529590 54265732856741890 297030985579956046)) (.seq (.w4 147572948305253754 159954067694621730 62389840804517210 34129869814309614) (.w4 71997892284942063 382744840348701006 62284673274295386 297034417069033190))) (.seq (.seq (.w4 27656658095900494 19494064145106202 70388220498374 128291233625210890) (.w4 43845330576412794 200622623278433486 317579264639571522 193729634965989782)) (.seq (.w4 282395424889574782 186834713203645838 408212682449948746 146159577583652962) (.seq (.w4 192330085204822250 192319983517338827 307694351199833366 62278299542821426) (.w4 62313530875511794 0 0 0))))))))
def a17 : List (Nat × Nat) := [(3503,1471358865199824171206093429131914683530418086572985507870),(1445,594279228313808179883745542188),(3425,306288694355701424824921161572665529557129),(2865,39881403923324167110803234780864905260),(2011,12857030899988789461012736158540084608317854275206693608579088),(2469,2509130595622736441371706767431319512498634796),(68,42151969348686329504739092749184218552508803141705789023869860106356641686703971483336709),(2161,42706013449031248493652788466488008748),(443,156341615733701466536322452059286844756955145083797157144682831933),(818,348486532706777756414434684062989980131372),(1633,4564084441128308072890312275615788),(442,2385305542584890150669971471412370506021705101150431636762065810356545942490829864077146992315171199017587238026135384307387774864396499707242823685)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 60307020980618985 128291684745286086 115207307394879610 147993593316446178) (.w4 193590318778102906 200627103078224002 186834713238385978 167834989224858722)) (.seq (.w4 353825906955650 72110379173078 43417521653744846 192324793815083414) (.w4 229936887712911458 47218731081605773 157278869848655378 143343333127693062))) (.seq (.seq (.w4 282394608989307890 117872124138823054 167835358510394706 160093460840387970) (.w4 203440345271308186 154855706387616178 143343329055540542 159391117741206866)) (.seq (.w4 100812725607535046 158123032881597178 222442517664436610 96902517797622134) (.w4 74526811978534950 101123937906533006 68189445629217238 185290608036490898)))) (.seq (.seq (.seq (.w4 472672556458384350 159814434236730646 181345792382799794 304209988938961346) (.w4 42720899416130078 193730274763407362 193448245572997574 203440577188405082)) (.seq (.w4 315502742203077042 74532193261914193 157276344498075178 472679312457012570) (.w4 36249529703829562 160098176932840978 117872162903625626 192322642077494610))) (.seq (.seq (.w4 125896244215450903 75367014580161838 317963463143393366 159952680325161210) (.w4 342631465078435330 147993593054039342 408212686485001594 193730274638631970)) (.seq (.w4 127163336732120250 192329355070215830 145042468411642010 68751506520350734) (.seq (.w4 415529266233942582 127870460122704338 147852533463585998 238767774182094482) (.w4 126454722904395250 266210613905392646 148695064355082350 181486525679734042)))))) (.seq (.seq (.seq (.seq (.w4 472672552095912610 203439920030357894 192322642241327534 255656933137944730) (.w4 126454722904395250 158551387087112190 147993593108830234 117874662706842906)) (.seq (.w4 379362759806750238 217127323742048690 157285836352726677 408212686442536334) (.w4 159250676567710086 217054593839606302 192322641955194386 151793591166338579))) (.seq (.seq (.w4 299982160583006506 154890872564948674 158551387086850046 167835358434106766) (.w4 117869938302850434 118012264662768006 379362759997462166 643010473694662)) (.seq (.w4 49750712882496910 326019901456187934 192322641955194382 157705596469419103) (.w4 82416958748433886 128295021934872466 121958351802404402 185989317731094786)))) (.seq (.seq (.seq (.w4 147993593003316386 75097874865656482 127162018217266454 159256925816163610) (.w4 352219826301470 71212723012998 49891454679057790 159387406783947826)) (.seq (.w4 277084727848801626 153197568719788885 302805860996032682 159952882190854406) (.w4 298437943718522514 110845832511688542 223849892295020942 74534916277342542))) (.seq (.seq (.w4 26536814204231362 492587669455634 49892953598525442 326028083415418238) (.w4 148554404178363918 147993593199270878 181486452423595386 347847127298282146)) (.seq (.w4 229898284333470866 203439640866133178 72139540014771538 192319446581449138) (.seq (.w4 79448693971129311 369512016043387370 366275874326259378 159950236504231406) (.w4 319548992466005650 266210613552284674 148695064355082350 145317368905667618))))))) (.seq (.seq (.seq (.seq (.seq (.w4 178949385187690498 74524939002384442 186695294242195542 203439920183577882) (.w4 379362760057498962 76461102852805042 185286364614953182 229909112256269594)) (.seq (.w4 379362759806750238 192319446581449138 27938201804113427 119420636122257238) (.w4 246227595440361858 68189827928366382 128294541140234690 305336893987294770))) (.seq (.seq (.w4 193730274606124426 229898284333479034 203439640866133178 185848288280252846) (.w4 71991951938884774 159387407113324050 72167663491423630 118012101729924753)) (.seq (.w4 496737202526008979 305336893803925042 186700735998659978 203439920134698106) (.w4 192322642241327534 72164815922205858 231314863391313389 369516229582590070)))) (.seq (.seq (.seq (.w4 154883807137562994 147993592987191294 193730274638501242 491530559421093050) (.w4 203440899291552134 185293361120881182 369516125220476250 379363803428618610)) (.seq (.w4 68195884177982995 305336893855837842 154883274672508298 33005138068182182) (.w4 159951752698603158 186702703165126290 167834314729131550 159391117938202262))) (.seq (.seq (.w4 266209432812721298 154852631149745498 69036413418156350 36244342549186382) (.w4 159951787286276746 160091167258906742 417229605389543062 229898198602690626)) (.seq (.w4 186693980009084026 147991338326368090 203439627930113526 129412992323530066) (.seq (.w4 332214395589040706 212307386772817742 190351977856441378 180789761454573574) (.w4 123080459198469142 149399052547330354 45533093888984010 115797637831266734)))))) (.seq (.seq (.seq (.seq (.w4 77769791475756261 286762886890064022 400894547693865306 84795442749446162) (.w4 101123538369845170 68189411348777042 115770004186934670 146583748580812394)) (.seq (.w4 197953314086133134 167841912525883398 28785616109245466 154884043468117654) (.w4 192324793814950330 146439364986703067 474366976854790598 145456031847490762))) (.seq (.seq (.w4 214285202033280938 190351080211289854 157706898018477710 397949213510803938) (.w4 79872057394923486 147993593072787290 408212673487115766 28784572486193826)) (.seq (.w4 159253738905212566 207062468389575046 287742470149834718 482520486723532442) (.seq (.w4 159681367620391366 158541856552332162 266213577215117534 408212673604030574) (.w4 123080459198469142 154887814337073526 192324793814950330 125612402779785439))))) (.seq (.seq (.seq (.w4 197810845849168618 287711165186119162 280283580761834170 36244741981536258) (.w4 122094656809798650 185285578948946990 147993593072787290 180930498942928902)) (.seq (.w4 157277899354608290 303786595415950130 79873406086091182 493783844372976986) (.w4 55952439542485130 51863540488806794 775256676566586 359233167024005978))) (.seq (.seq (.w4 66368087829841406 194152886515729414 339569174803972794 98448585549231877) (.w4 186973990412945494 253412719517576590 146583748762734470 72273182206664078)) (.seq (.w4 181063900897807630 154887814337072554 159955171493224890 282394170758072542) (.seq (.w4 302095035689903539 16960068065624922 493918930495143946 97892073923613006) (.w4 279285798 0 0 0))))))))
def a18 : List (Nat × Nat) := [(2722,328066765798064287879323677164568811257900),(533,121204259162762091209293984),(3492,5132046384832929232144417307017292),(388,4421874807623020046570385316225029),(1445,8301962684655243190316),(1633,68009641419207606206029868),(567,557138911515062457584615137324),(1991,344405802881449665948612782505819190321286),(2006,557138911515062457584614473756),(2412,594279228978017085474233999404),(2130,258733535755221528804137229456165668568703358304708929420356532047791618089124090330558291972)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 190918054576595273 487316415033050118 280283593944934274 339533728738381738) (.w4 157276580779990874 147993593108824882 117592212576604238 192745863838903634)) (.seq (.w4 154885362052567714 192324793814950330 398362298023515798 359092330890727874) (.w4 36241563703653534 220802300452238 43699005188670674 353301906392886))) (.seq (.seq (.w4 146865086271390934 203445310248783274 159249993705788810 147986347463874950) (.w4 407625415204344262 481266304879889090 154894063677147142 185281782153159098)) (.seq (.w4 481292895090053550 180786733426224409 121256952671867926 159963147241826875) (.w4 114071426190608350 409901321495850778 157286540807845418 160103356368356846)))) (.seq (.seq (.seq (.w4 147993593069507730 115619602813621642 62567509606861026 28785319932264450) (.w4 159253738929590946 408215293417167238 311844959344333242 105353617275292693)) (.seq (.w4 109286334453452862 145032071623543754 53700343577119078 158545580361846526) (.w4 159676196327987458 43699005188683118 115618288668713530 194010383673528418))) (.seq (.seq (.w4 167834181654484326 159249993717850554 266209432605104518 117588377124410714) (.w4 400720469498074774 414413511096471262 80294420240994050 380215813284366250)) (.seq (.w4 256217100936875418 127161206403040266 256077562071813318 153197388479926702) (.seq (.w4 86204363841278258 72272288888197130 266211167736108538 192357478546877778) (.w4 471154676145140813 356429404043026577 71672315840058 66362263831262986)))))) (.seq (.seq (.seq (.seq (.w4 420855404700828346 495752181683395354 68753825805570422 148272989534226334) (.w4 153197238021465286 383901410621850634 388788353453596689 150100906111861466)) (.seq (.w4 383874335392477378 153196452003120990 214558697010831034 159248950180908802) (.w4 413840678369430882 160090003432347134 383901410610584974 236235177865059129))) (.seq (.seq (.w4 68753825845282810 245276303383136158 436779897208639937 143484087797617014) (.w4 68611623773081678 159248877042478578 59186103240132659 184160615058582322)) (.seq (.w4 493365008879517702 159808459765654026 140249436545814666 25693270047527070) (.w4 150104153016839866 400331756457494578 245239946457059482 135183032837017598)))) (.seq (.seq (.seq (.w4 331229374801714874 120546140723023102 68611623794313262 146583963379379698) (.w4 147569009787084174 144471492264529306 227222502792136755 232996463366440782)) (.seq (.w4 2608035211845234 88035136662211010 62571688603226182 181063359736119298) (.w4 180781820198457354 192608805977297202 253257258690223154 316167796567638898))) (.seq (.seq (.w4 1201785705146270 39336366371963038 334146178280654054 155871207604951854) (.w4 132226433328423442 68190068393576354 69174590880941966 266210828481408498)) (.seq (.w4 193880567529705582 149263352778659214 120124078671726414 488713361493660098) (.seq (.w4 5561817426365818 150110406607175682 68753941829193806 122516486951602078) (.w4 391607578402820106 68048656637828590 277468843851713802 413843045289234874))))))) (.seq (.seq (.seq (.seq (.seq (.w4 73821290324891134 88071210087685518 34130230683053781 431291143648773966) (.w4 141101492537234458 157285114880003446 88033951528980738 190774538364457414)) (.seq (.w4 146732350384715382 132224946990024754 198100644275357602 188522382058001754) (.w4 144471492264530018 31035264171018291 358962219360129282 160093774383350794))) (.seq (.seq (.w4 219766155896229926 159670702898618062 197679226772198702 199358154908701102) (.w4 132227279162512918 68190798538016674 69174590916200334 266210828481408498)) (.seq (.w4 154886109383823470 75508163316125754 244819433444183018 13726344339591338) (.w4 489700903508318038 141381761515850010 432282116972155038 153196460797135066)))) (.seq (.seq (.seq (.w4 132226707940116570 68190966041741218 147569009785767822 117457385191574938) (.w4 159675148216239114 198100644347590262 147993593072915802 157278109833535387)) (.seq (.w4 358962219346890790 433658358574679050 117451479336816554 159950163747835091) (.w4 277468844082924754 391617031605914890 68611623787892810 266210828481408498))) (.seq (.seq (.w4 284681215031709806 146023753564356897 71560744468778 321525115417993098) (.w4 145033179451294730 143353563821838710 129412409457053670 116323432028510866)) (.seq (.w4 68190798568295670 121109112139483022 144045216754241694 266206000879572946) (.seq (.w4 331234125040128110 68753941815169102 192323823389443998 314305894774410430) (.w4 401327347268648966 59181910662939746 493360885565554694 25691427350848370)))))) (.seq (.seq (.seq (.seq (.w4 439175878775476346 294920206826942130 400331756457505890 127724143455309978) (.w4 142642003587701354 68048656655126386 146580179392466098 121108180131188834)) (.seq (.w4 153193153497338014 266208461884038842 135184905377091694 120546518668616902) (.w4 198100644275357602 159635622705698138 159952461350775454 147426167639052034))) (.seq (.seq (.w4 121113054899540226 117036280723999934 146861822074229166 68611623777013238) (.w4 266210828481408498 73856723740069998 412719906589574797 146865107629976370)) (.seq (.w4 143354026626351494 146871073530777974 159250337331359218 377005063337869702) (.seq (.w4 147569009820115469 56515054641910879 59461595273037278 181209276810331794) (.w4 211610317982995510 159671222615868122 13726472943636574 125196254570549042))))) (.seq (.seq (.seq (.w4 371197601725624194 144055516286093562 422711727296679910 125753144324991622) (.w4 68753812927221090 147569302092449694 73821650955996570 117027737973494066)) (.seq (.w4 331230203705101502 383056740908601774 357412706480891965 160090729163992150) (.w4 399378814889296878 289994467484179529 112383452212047750 68611623794314926))) (.seq (.seq (.w4 35399951714299378 331229649685778842 133356596808486990 86908047117453946) (.w4 125339796846092338 68330140235935618 119701479538494586 69035369496512402)) (.seq (.w4 149537320322140070 130115920524684402 120549413666230270 80717452951883122) (.seq (.w4 198100644275357602 150109366987169843 140531254787113658 145456951027507250) (.w4 413845549068256342 33004021340116478 399354840368220786 270110838))))))))
def a19 : List (Nat × Nat) := [(2886,23203814049590796314923411204067840093860856815646),(2702,1173643630102665878596325171339),(1366,1013419878865002540),(3347,170159960388125831402256849902205787152400),(3522,104499985553896206561793399721169177003209171512988683804629770256),(1742,2687559698738385296424069630221024730815742028),(582,8356897506845734290988082297774108),(2554,204054668763896953169659981756490535776417147269007494239932899357),(820,76473450434692552607400074),(3352,240223371801405039403988111549134889801853823390834717),(524,4564084441128123546902779889516588),(1303,1520399470704157240518704177263661508664754308849848074244),(2721,37388979741721587542762181557421146156),(2837,190083635620110144864342688914169391845906738823135263),(668,859451155199691612761033934520355840513954995702677252188193444864044),(2060,2670223174606158675302797887634364138465587072393781444338213012397457137111763904464100536877087)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 154886444485780677 117034910457729122 188521604489744814 290030648338881934) (.w4 419337609423290693 39336130154005834 149534661675917362 144048390969823210)) (.seq (.w4 148278633107758134 266209685904363930 68611623777013870 114775117757623794) (.w4 192322637901533282 59754378094547022 211129895297766 143763685816205674))) (.seq (.seq (.w4 146019956749830326 69603379053798426 24563448842756618 159672296355338386) (.w4 140530881249881778 248898068771049642 144467450568585090 144055516035358770)) (.seq (.w4 400335540315688938 149393851430932634 114775117711223430 146864428963275974) (.w4 80716628328388090 119699636944308130 198100644274833298 147569009785771354)))) (.seq (.seq (.seq (.w4 73821650955996570 383056775337152818 11201001980891509 205979551465673038) (.w4 325182434521722134 146719911931482566 232853823207444638 413840678369431030)) (.seq (.w4 13022893147360666 117592217099900250 147993592949051562 313927841949487114) (.w4 73821651067278362 72170535191070 212345341944410 383022591613018854))) (.seq (.seq (.w4 115479989389987938 486048720901441198 314337186744435842 158541860953989850) (.w4 180923558302910514 13022893147361438 198099704026174810 266205378123205902)) (.seq (.w4 313954561076826222 54409696005928421 157275734924132938 159670204980203970) (.seq (.w4 68754298320139766 192323823389443998 181063295175164910 20632693698564170) (.w4 221314457492590966 465916327989674922 313929624501558990 147426167766323646)))))) (.seq (.seq (.seq (.seq (.w4 117593277657329662 13722302538912002 68754100751634442 69174590916200350) (.w4 413840686959627574 122516487023039834 154883858793038830 198101533407518094)) (.seq (.w4 119603369620089722 289853657350869161 39491741468268886 33017614775287970) (.w4 434119628535443158 146874401917445146 413840678369430166 266206039587493374))) (.seq (.seq (.w4 180923558334894190 150099179378877467 157284208515682522 57070960762103706) (.w4 403986962665642798 39065560230727718 33004777452673366 132225166108993498)) (.seq (.w4 35399951593703330 180923558304095630 413847052185963786 60204938326513150) (.w4 145465356436842717 219769239697559678 60170157633645118 325178839743795654)))) (.seq (.seq (.seq (.w4 35397572181954222 146724357223685518 69317085337687058 192323823389444014) (.w4 56658432556373294 431304896152940446 148552385496813942 277471880593215942)) (.seq (.w4 149689203223760138 391607883288224794 383022600171106606 154883858793038830) (.w4 413840678369431214 147993593115383294 313787318196080738 158545361353900118))) (.seq (.seq (.w4 398505369179729622 157279024801975670 148552385496811342 277471880593215942) (.w4 68048656680160522 68754298300469062 69174590916200350 147993593115389426)) (.seq (.w4 181061031616910574 190775711044670482 250763587711478650 66362607394165189) (.seq (.w4 266210828530419574 250765065456128110 413557116143871957 33003690752279650) (.w4 72975018828275491 157278122896854122 95354109071007522 68611623756696114))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147993593072791026 250726088349782114 434112674983383170 280460675499103578) (.w4 45540919513916649 153203465670165450 85928734422667710 473794981699193214)) (.seq (.w4 197953314069752938 68190399112875890 69174590922098574 147569009787084174) (.w4 258610016219900794 42436474172813362 160092288519835818 158543226750569882))) (.seq (.seq (.w4 413840678369429866 135075057338488318 135042420102477401 111264256826344630) (.w4 160097450874177766 413840678369429866 144330033256535550 280462281572943922)) (.seq (.w4 55947977044592025 317860430009672146 38779463862780686 24560339037267938) (.w4 106331654397308730 146580187982662194 69317085337687062 50740428093327278)))) (.seq (.seq (.seq (.w4 68048656983197242 71569372032498 146016326457468934 255793093086615878) (.w4 447477466674958506 106334682306119706 197808986319032654 69878256829008234)) (.seq (.w4 76633639089670662 266209432496179098 73821217245433966 69317085340578006) (.w4 192323823389444014 39340605863433522 250732393563095042 32869167198474338))) (.seq (.seq (.w4 85502604901155546 84797736457939202 198100644275357602 122516500019352922) (.w4 111431159183642630 146301075267850625 25691555950441638 417081794148765866)) (.seq (.w4 69316251798540686 146727058756798382 413840661189037230 90113425170830846) (.seq (.w4 145464523054844378 32863391359370326 204706076353302786 68048656615542818) (.w4 144330810714427462 126888364571559986 198100644275881906 146730782534735194)))))) (.seq (.seq (.seq (.seq (.w4 280430447106786398 485056592034733014 60734220303111867 313083631926707650) (.w4 205978958949988110 24560339172534490 485056592087945590 71569236624954)) (.seq (.w4 148697714309015558 147567772946600014 280462281572684826 33007822381066997) (.w4 147993593115381822 20477306992241399 359233626978321502 359273144748150854))) (.seq (.seq (.w4 159812050484010901 141093646435684802 24430588077609130 359236878251928782) (.w4 68048656615542862 188522382057998818 126888364571562082 190916224846596018)) (.seq (.w4 160092477387910010 192323823389449934 157279016237862986 143202874928966391) (.seq (.w4 336013027962198318 188521604489742350 125751138496353782 119699327706794346) (.w4 68471126757934994 192323823389443990 151760452267085070 259876499060228478))))) (.seq (.seq (.seq (.w4 336023576247343122 125751241568880530 198100644275357602 144471548202784090) (.w4 405650881260096782 406098772263764338 150100953312727482 192322216691313882)) (.seq (.w4 336050415461670286 420182390967314921 144341127046697414 68611623781863534) (.w4 413840686959627574 209042748960740862 157702637240653742 492243837551051594))) (.seq (.seq (.w4 207951933388948574 35118635603399110 39759535993491854 159817328692101134) (.w4 149543762838756534 68754508753866830 192323823389443998 151795635560190022)) (.seq (.w4 13726631840776618 324791463637884302 155866770537649877 324756640363654330) (.seq (.w4 158553508916560870 147006381928550798 83248550160699454 234684286697148574) (.w4 77569646 0 0 0))))))))
def a20 : List (Nat × Nat) := [(524,557139214004897885661753311276),(1781,37388979741721587542631551329435631660),(755,6460732251500599704845675726516250190552154542310293491859033490310135840),(1992,306290522044183245148647372680377988907040),(2749,20554808988352095430470143027389251761124720082976),(2387,4564054728450527000331511612669985),(2885,306288694355689040891056286020934836781087),(591,27622380359304189839645917137169436623856496232993464384002613166348479959518343055829707564866443204667432531172886062069026805262702875969916569321489)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 431436532329426101 146872392081286818 68330140282459638 101122288534620462) (.w4 69317278294281946 68893107342215086 68048656637828590 146726354558586890)) (.seq (.w4 413840678369429498 14571005295793662 154885361897902298 147993593076056454) (.w4 136589939581684495 198935001850122386 147989285200664094 83989500779106402))) (.seq (.seq (.w4 280845323894861821 221462564953069086 79308072347961682 246506386067623290) (.w4 68191691840881066 125751138503296910 68754418521410914 192323823389443998)) (.seq (.w4 144471548202782790 73821217245433954 634536357303847 15842173717778494) (.w4 143906442064233286 212454510953435534 232863366748641582 82687674715801806)))) (.seq (.seq (.seq (.w4 68752850896488442 68048656642934686 146583963379379698 188522274573720974) (.w4 72553763826765210 29521941078675626 221316918253261241 119422293811074330)) (.seq (.w4 68473270020541906 266209432541267862 372184692558729326 155869042602084242) (.w4 68611623734810570 117592040778182130 149676571716028430 137997103921141707))) (.seq (.seq (.w4 189228770924628598 235528655875673574 10355563504540566 197951952640225558) (.w4 71848783528789906 130818083252801014 198100644275357602 144471548202784090)) (.seq (.w4 150098745496112538 400152180588877350 155875665578897258 292805244530136982) (.seq (.w4 10347909877275098 199499970435811342 391606466247333170 188521604489752878) (.w4 98729935916173402 119699989131626402 89020333361137554 198100644275881906)))))) (.seq (.seq (.seq (.seq (.w4 147993593072784730 199540828484735050 100557461659259277 296749793959417734) (.w4 222447912180191618 16960067968369518 155879505228009918 115479423490270590)) (.seq (.w4 402871568123758522 153197388524622266 11904711080088006 377532880223011198) (.w4 117594029307795346 188805957163880430 347976478823879874 336016841955814050))) (.seq (.seq (.w4 197953314085081098 132225333590690094 88596652017780642 68471126813117242) (.w4 68893107342215062 180923566894030222 68190798610767342 192323823389443982)) (.seq (.w4 421866623945182011 115484835297965538 147849617191273482 68193792417934614) (.w4 68611623781861262 347976526061182350 188801443079458102 149678801021898870)))) (.seq (.seq (.seq (.w4 420177477486714006 192323823389446218 159667464827088151 406101611204645034) (.w4 266211004775996566 186972839350702190 192329496793919142 25699548152959054)) (.seq (.w4 117589755810877882 384006761863388558 420177468907262030 25699547884918106) (.w4 159950172386276971 206958988909285822 68193354312260126 68611623787890574))) (.seq (.seq (.w4 186971864321035798 384006186348253302 277468843851714638 186694323855233466) (.w4 147993593115389606 356992937999767291 149678624702271938 403987705647273722)) (.seq (.w4 71917472779554 196686165875435446 160090003550057954 150111488703274702) (.seq (.w4 413843066664849526 186974269686093310 192330600636289454 141381709976218843) (.w4 357301814968127646 86769336650771097 206959233303646426 204848214096422826))))))) (.seq (.seq (.seq (.seq (.seq (.w4 2193760156328466 1196438338868694 318700044980137686 277468843851720630) (.w4 150110406679269818 147993593120763378 146871288055141570 186693138437051418)) (.seq (.w4 154885216034172582 42582275307121883 42715436181292878 232146489200945142) (.w4 318712916713613238 283209927844758538 3593605669263098 357129303201490870))) (.seq (.seq (.w4 118293696579307410 86911839505551342 68752456020602074 181071653072078750) (.w4 318714853758539142 36385122895859830 198100644469871046 154887311936920974)) (.seq (.w4 192330600636289454 70688999380439 149678624945803714 421860696514827734) (.w4 277468843851719522 147993593120763378 181063260925137014 406110351433863426)))) (.seq (.seq (.seq (.w4 420177468907262258 401319937327600986 486600946203440610 486051886597879418) (.w4 153197388493820346 403991339124066738 68754100759112982 266211004775991198)) (.seq (.w4 384006761899692142 420177468907262030 332356416336270682 333621005876534454) (.w4 3030655729743226 98730258322362346 25689116509409138 150101047736996282))) (.seq (.seq (.w4 429047980947570775 111819329816433050 67207032044986102 139128716405702742) (.w4 25689451419866138 150101047736996282 317435102574121414 429051107700310078)) (.seq (.w4 430314403475299510 153201979656441734 347978325605023830 188801443079458102) (.seq (.w4 181063260925137014 159245763121320982 266209831888426170 406104639186210926) (.w4 68611623781871270 130152861613895154 38926209934361693 79169301966029810)))))) (.seq (.seq (.seq (.seq (.w4 153195365522676238 146580617478735762 246506570747682190 68752455821497530) (.w4 240882649539643294 180922514519819250 481646221496091354 240877049704159466)) (.seq (.w4 421865421092367546 430314403459837858 42433136691840862 146581107130438074) (.w4 148272649984220558 159249993686264482 406104639186212026 68611623781871270))) (.seq (.seq (.w4 130152861613895154 39336400725811801 407234833956548310 45529619181146182) (.w4 323603098691502154 267901744184102978 145452939538532378 45528656968756534)) (.seq (.w4 159953032593871066 141093646450493834 129419916868128926 216810681515183370) (.seq (.w4 148271804116045226 420183490476971202 95351725040930894 68611623773474294) (.w4 266210828481408498 129975869406023790 406137645892841586 62707967826667517))))) (.seq (.seq (.seq (.w4 39476867631358554 155867711134827614 141373751284797886 380491455954227650) (.w4 68754203817217646 69174590916200350 147567772946600006 180923558275648922)) (.seq (.w4 160100612187173166 198100644348108494 121251935940220250 368810510451283490) (.w4 1196438338873258 358118348132782490 180922841306301446 129130680800062742))) (.seq (.seq (.w4 69317084991915938 73821329048405934 442976770183204994 277468844175469434) (.w4 192323823389446218 159949197380981783 115479908966666686 72558381035100470)) (.seq (.w4 68191894037399954 266208796847441806 73820551548833902 211044331465936138) (.seq (.w4 68611623731662850 192322255525457394 266206104066369875 75790467187708014) (.w4 109179612841323550 0 0 0))))))))
def a21 : List (Nat × Nat) := [(596,378678002521551766448272869795339794325215546474487962),(718,557135586969058471720155185185),(3482,356560887379650188979141337105),(1711,2576145817386861009824594117402635),(2893,2810068140358363904494708665217101398079119377),(2728,557138911773442981998688043040),(2885,3040839355216798081680400598717612181462571357807613149201),(1285,2687546084951000231917661615992966702606557201),(2644,328069590691526400366235518925622709821456),(266,37388979741721587542631578817561952300),(775,15130124438704568103158981090282787169857675653058350655732766705666064412)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 81845770920070629 85501728659023186 143487390788292866 109427234816461102) (.w4 68190966041741218 147993593072781198 117447686856971502 146727299287548970)) (.seq (.w4 384008106234818034 155881712966208551 358957537747997118 400902007826091330) (.w4 292811450695615494 115479908934551758 86203925983858946 37509880123566418))) (.seq (.seq (.w4 75228665287741894 84798174392027438 68190966041741218 192323823389443982) (.w4 188522382058000454 73821217245433954 38879876950076066 159953041071879550)) (.seq (.w4 336152566951514270 24420563701274318 143206422535803050 236235311007863158) (.w4 114775117796023738 117446578789622982 120545496396533838 68611623773474026)))) (.seq (.seq (.seq (.w4 146583963379379698 73820551549230478 481544557445884578 79310374456853482) (.w4 254108542613524458 427921084470865010 122516487023037686 159667464508738814)) (.seq (.w4 158545661893346346 68753941807962894 73822858194257822 121109090707252422) (.w4 140284607924218530 244115008342792145 116745425309871802 198100644275357602))) (.seq (.seq (.w4 121108111384579482 299564114277478075 120543851750825042 413840678369430762) (.w4 116358221152589310 427915883274243985 73822857942478522 192322637901540002)) (.seq (.w4 495752477121810510 400339989809140166 150109366908293494 148274380865875642) (.seq (.w4 117033329879879026 68753941837844910 192323823389443998 73820551549230478) (.w4 114807750883355298 79317809133990165 86203926017285042 84798174425189646)))))) (.seq (.seq (.seq (.seq (.w4 68190966041741218 188523911203850126 158094657144950170 83814012667233254) (.w4 84798174518253870 68190966041741218 192323823389443982 122517736859835790)) (.seq (.w4 280423914530213894 384003381735001278 157278122972842319 35537292085760454) (.w4 98730150636228666 198100644275357602 336693957253730374 45543032500458482))) (.seq (.seq (.w4 25685886620082446 146728540776890442 49188002530694170 196259606706324590) (.w4 314764269670564018 107457640188285314 143778254705070142 481678892251416906)) (.seq (.w4 146862126831833306 146580681903245202 272824025779868910 68611623785017646) (.w4 2604427550600690 369370118939808194 73821290406940738 37511413393986906)))) (.seq (.seq (.seq (.w4 147993593293901922 36244702945414518 181063660403757510 442975748009434510) (.w4 146448628915181054 146719976367922978 192329496724573374 82122684618145867)) (.seq (.w4 121388504037136686 147985548605196670 119699821681117486 122517736785381266) (.w4 146448629004963846 73817957399863074 71849990487878306 198100644275357602))) (.seq (.seq (.w4 181063658928182618 85501827512080378 198947139463486342 369370118773610014) (.w4 146732350281158722 73817957399858366 84798015731208290 198100644275357602)) (.seq (.w4 384041937755641178 56094766310432913 370636734691608026 24559767756414934) (.seq (.w4 157279016250314878 420608511744350122 116746421676216490 117027737973493830) (.w4 144480090784206966 158545185235341410 68753941808093966 73822858194257822))))))) (.seq (.seq (.seq (.seq (.seq (.w4 420175467440972998 101124745317913786 361345396950018722 45811660983180550) (.w4 148693956531257346 160099340824806314 422709158884741570 476048954834882706)) (.seq (.w4 73820508688683418 114916727077277082 331238738083647606 101124745312668926) (.w4 266209432790175754 142641282138181742 68611623773474146 266246012853497330))) (.seq (.seq (.w4 397377192594054957 246512137080868926 15837440782041242 226803030316351934) (.w4 71851004366097894 119699327706795510 198100644274833298 16127484252722522)) (.seq (.w4 144479824356902458 147572746384905454 144193681140946210 397409903091846522) (.w4 246512137093712209 397378378006996782 68193349819107534 125751138503296910)))) (.seq (.seq (.seq (.w4 68754418521410914 68330140169471902 427355252648259058 419051680635359242) (.w4 397411187286941070 259028925959836113 246647003398214102 158686021531667798)) (.seq (.w4 144193324415392954 259032244884180346 51722867513826502 180218870146741238) (.w4 468025822957712375 157837731222852894 151934015213998494 160370786752598442))) (.seq (.seq (.w4 117589755811011422 71850686212937238 68754418554703350 68048656637822878) (.w4 296476561056542194 419186611272095230 310963219465703434 144198345262436450)) (.seq (.w4 32590238812441978 157841948684910850 434390567958155678 137575454379423218) (.seq (.w4 198100644275357602 38215082927820154 51725934028591006 207672992592501194) (.w4 427355278401674758 62559525302903018 190916225069687430 147568756380474630)))))) (.seq (.seq (.seq (.seq (.w4 147998261565785366 136176712115228026 45849646005949730 158684793129082957) (.w4 477036127166468486 160797435940380386 115479397852451286 119420657322365390)) (.seq (.w4 136176712092424494 147989173785006390 119699327706795510 296469461488964610) (.w4 68190798872124910 192323823389443982 144479824356902542 190356942844925166))) (.seq (.seq (.w4 43558263413354118 269625967384797766 158683732250926761 288586950919000466) (.w4 159104127883747042 343896951356198846 147989053367328462 68611623743720950)) (.seq (.w4 198097062606738434 144479824356902542 352825410522522 397411986304074966) (.seq (.w4 150239543072067893 427354883375432050 70538579878122 160620815174676106) (.w4 286897680161774026 207662603043803562 75228704004313246 180216447699586550))))) (.seq (.seq (.seq (.w4 419186611266072434 96206727465111562 110280494515423874 155035350925647194) (.w4 14566723442643370 199219990107721902 147997595995148062 91833798958454266)) (.seq (.w4 69315929645713314 180220399390885806 419186611219017586 147572746384904202) (.w4 150214212751398178 397376935161823634 68048656642936310 211039602733420554))) (.seq (.seq (.w4 413840678369429498 269587338490615294 397415606841847666 159108461770780497) (.w4 400930328749736302 253552022293647821 150250061379470906 130647312421164034)) (.seq (.w4 235528183317466962 213160418823311486 155026979908167938 253543440744776086) (.seq (.w4 160664077311872270 397375998661825802 190355680206983430 147566995699868294) (.w4 251105390 0 0 0))))))))
def a22 : List (Nat × Nat) := [(2624,4564084441128271179412060394102922),(1286,309519165296509928174268948497),(1891,8301967188254870011948),(1915,8196549718318465747724720364000298896929765492493549773055696698833670475815399555105)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 68193354116439533 125751138496350094 68754255312653558 192323823389443998) (.w4 144475156125389826 270155614170943111 159117300727878094 155026782421844338)) (.seq (.w4 117592787987409386 125751241689993198 75868513699746 257483802819636874) (.w4 427353792312710338 267896744839780099 158264204387359602 145315431997706714))) (.seq (.seq (.w4 151934543389855146 159108461889138558 150237713360421266 95354048751277826) (.w4 68752850854545402 68048656604792734 419186611268817922 69035369757224886)) (.seq (.w4 257483802819757990 144471548346176706 207277181527207794 160656741584408965) (.w4 15699593804975102 149678727787647402 323309675254714630 270147303581361122)))) (.seq (.seq (.seq (.w4 160370846874804142 146301461918715146 234682177886031274 150244791709804090) (.w4 80716787191974190 194716248700815266 56084380888539370 347986232518706830)) (.seq (.w4 188942180567813430 149687433686619382 259878096730266774 68191829657588930) (.w4 144473077348632462 180227395686305414 149120759040023950 149678856730906570))) (.seq (.seq (.w4 469402313489190982 158654527494888910 157422485416379306 309694799733534190) (.w4 180359573264860842 71569205302638 353825987702410 49891454708286854)) (.seq (.w4 9223813962736182 148276433897070826 156012412986393610 160336952229441394) (.seq (.w4 160660104434752162 74241149114058350 197806950194292494 68611623797590678) (.w4 89018538064939198 68471126758983602 194434885714773910 72080337737118)))))) (.seq (.seq (.seq (.seq (.w4 149678843748494986 78783309210521910 108019155593923733 157419697678650042) (.w4 160521110812171802 201610775102951894 78747480209830238 155032851198579162)) (.seq (.w4 117592788034595306 207240631225356270 188807271525585054 429752540175602882) (.w4 147989877911400102 82686746953189266 68611623739919862 413840686959627574))) (.seq (.seq (.w4 427354883275691518 419186611268813258 146307052709715342 197395019887221542) (.w4 261562840689610726 82685570150238906 68752726292236950 144332339860277150)) (.seq (.w4 429746724735233702 153336150321040059 96620870863106210 147576079341393142) (.w4 232296744630821430 68752726292236590 180360591418394526 427355278413337610)))) (.seq (.seq (.seq (.w4 56084058945298666 327887568375185410 138421549744594665 156011485231916402) (.w4 145452973894603130 143488202715503322 160806017382157734 113792300391015526)) (.seq (.w4 133210126588907378 194863682043709362 5565176232613270 180219209689923586) (.w4 87053340405772146 438049871497468226 141806589607097146 68191829415628042))) (.seq (.seq (.w4 68611623781861262 194856921885257202 427355317068305410 266217751784259742) (.w4 469715951321842122 87481583294977026 108302177070419214 198092531149779130)) (.seq (.w4 70538793391106 104222339312234122 157419641839488066 241858153712652326) (.seq (.w4 440302130863478538 149676318235234778 141806413523128010 413840678369430690) (.w4 296469452899292506 419186611219011070 427354883244753354 29350884262649230))))))) (.seq (.seq (.seq (.seq (.seq (.w4 88739884965237138 228632617662876670 420184886569277038 95352171791850238) (.w4 413840678369429866 59052418201097726 86346205445292034 243162560680759330)) (.seq (.w4 429752458516569533 68611623739918998 72976822450466290 160656153274000983) (.w4 249463003047729610 72080464220258 123084062587694730 427776502958852458))) (.seq (.seq (.w4 155024978611868110 159108246849794034 68754100678231954 192323823389443998) (.w4 110311130596978546 145456955412915797 150244791647797974 160373733479094290)) (.seq (.w4 86351578208738034 155035522928938410 68191829414448290 84798174354278286) (.w4 192330407252789154 427355317056116130 70538579878122 159139406979477130)))) (.seq (.seq (.seq (.w4 150240853354549709 188805957142384798 147998291954577382 118995640265018870) (.w4 180226983254493098 123080979009318770 125049572847687699 278172544255729550)) (.seq (.w4 352907680957403538 197808767053140382 72170535196158 47360147248590474) (.w4 308709010000119118 123080824251813966 147990969109254454 115480011011231898))) (.seq (.seq (.w4 54401737597063630 125754982568625158 76633656270063978 198100644275095450) (.w4 123087726126892602 310964980624724278 24565027939913826 160375270832670582)) (.seq (.w4 160801048378289258 79315064595744898 216810604474862970 413840678369429886) (.seq (.w4 419186611266065918 121426768182186294 146449565342962137 117588385920530182) (.w4 75228725437730990 56084059036912374 211040337387651074 413840678369429498)))))) (.seq (.seq (.seq (.seq (.w4 310963185073198590 47360147349247266 308709010000119118 159110347120250958) (.w4 123080824293491146 266210459327729974 54405468548206702 158689028017554438)) (.seq (.w4 160656750019026954 47785271519420110 308709010000118674 146866185633342086) (.w4 413840678369429866 123080979009311754 159107435137798454 180227395686302154))) (.seq (.seq (.w4 278172543272721806 250869480140902322 129974654904770378 157419774974169426) (.w4 427499258781303502 150241905429780962 153340110040533386 95354379381837178)) (.seq (.w4 192330407252789154 194434739468309922 5565176232619890 266217751784261262) (.seq (.w4 285877755350155722 96908088131137874 180361038123707066 5565176232613270) (.w4 36384225280458754 427354277627236386 148280259868857346 221886525419496534))))) (.seq (.seq (.seq (.w4 153336145845367610 194856565339533662 198097062389814646 117458226592678046) (.w4 36386140843479502 147563512450036063 87340382752542942 150241793586694566)) (.seq (.w4 431302632788534754 160793691109134714 129130680837152462 69317084991915938) (.w4 427354883264808878 129166234611556586 418637083211008513 126876922432522758))) (.seq (.seq (.w4 198100644275881906 286620628999375363 148270919264182838 275777816504896002) (.w4 72699157060715218 219482138313829854 68189445648222298 10490837893187470)) (.seq (.w4 286335005074982458 194441632723042462 71852928384964002 198100644275357602) (.seq (.w4 211076548264530182 160515866464168265 111538439120167314 19082971508181010) (.w4 130432219377631234 0 0 0))))))))
def a23 : List (Nat × Nat) := [(1907,49184640779229584624866135258700177434),(114,8301967188254869782561),(2453,539804425533632988218005872778),(1130,8301967188254869946412),(1101,8301967188254869782558),(917,526794492729878880193035899409438991450143),(640,579418507085917571291987132456),(1499,155662988776948442356444686590858156409166953426812959),(926,381666588239999939357642707934845566372908613356584996)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 434111833198106097 36099915503964630 211040770910392698 285068612501446898) (.w4 87332291032853078 286335005046016422 139122844881325654 68190798538016674)) (.seq (.w4 180642435762292622 194434348626285986 5565176232619890 71569203331294) (.w4 159104222607388298 147576026658476342 212303834948641338 160802482607554574))) (.seq (.seq (.w4 36112327894827706 413840661189038190 193026969448158554 150240857370854970) (.w4 419186611219013578 194855783682610582 427354883281068266 208934290153643406)) (.seq (.w4 418496169588625878 147989220857287970 192330407252264850 150240857370854970) (.w4 419186611219013578 194855783682610582 427354883281068266 179803077548940686)))) (.seq (.seq (.seq (.w4 9219742195590230 61582140886157018 207668036302215510 160794605556932574) (.w4 296476561056533926 72080325285374 159104222607388298 244499954511450422)) (.seq (.w4 158691987421859902 308159692422316294 130257375515189894 347981688619077750) (.w4 405398972016046006 156011876154941390 122938634950740038 117587273326594066))) (.seq (.seq (.w4 75228703950704814 125751138515093806 118995640265017590 192330407253051306) (.w4 180501332984141218 427355317068174702 7811100439421162 16122566737723394)) (.seq (.w4 114213202841244074 36394962693556471 413981445999997979 297453442745707090) (.seq (.w4 20765649472529210 145324619038656010 193167706936120334 17804402802103670) (.w4 308709014295216798 150241708097708267 157418847438316894 190914906341318890)))))) (.seq (.seq (.seq (.seq (.w4 418636430607848642 160794588780236918 117448958311600598 155025828864528846) (.w4 70538410398122 193308874143772530 89024585496859650 68189428463635990)) (.seq (.w4 198100644274833326 160198929171681358 159214784660968450 180255038065158686) (.w4 11340773333995965 3734124236836786 421875724988389362 148413215678730910))) (.seq (.seq (.w4 7116651424056266 43427344639525222 65233026296250386 321798219187160882) (.w4 146723390779492006 159670273459688826 147569013994754202 416384557433818482)) (.seq (.w4 148280638549069478 144332163549041854 36385122686666046 158545245668149055) (.w4 282007417626498998 307731643166691713 63685730106675646 265083897885689626)))) (.seq (.seq (.seq (.w4 213088413622094 43417835158437898 308295013807228118 429324825850360454) (.w4 65236707202502570 193448550521442414 54259904685086078 69035941051568226)) (.seq (.w4 180220055546179730 146864433193227610 213083119518730 65796603614660378) (.w4 146303399151079874 153197337084364782 137716041151742342 193448155291780106))) (.seq (.seq (.w4 149538454127587114 416376362720888326 146865068983521398 15832973897535307) (.w4 494626367576941506 146723231878295742 84937602198474850 144472733773268906)) (.seq (.w4 97895770606112762 268883771438731598 143908756928794794 159679486107129406) (.seq (.w4 439598409323976058 68191340027778290 154887105814671826 143944147585142794) (.w4 153193050293604521 181342712688484922 167696824372892618 159812299313582074))))))) (.seq (.seq (.seq (.seq (.seq (.w4 226802106903760810 147989877906148830 159670273427707258 84947780995977314) (.w4 154892173819317586 69035369607008074 180220055546179730 151754765769707598)) (.seq (.w4 64256698872039818 210333261211176958 147990144376701898 154886169505632330) (.w4 178812431582431054 57633330774214454 181349661912137734 146864433329410718))) (.seq (.seq (.w4 85500444636652091 455074670754210362 180220223067984930 154886109345026482) (.w4 403709954619515451 436924345188290894 146298932057284062 439034415374350058)) (.seq (.w4 144188166086534918 159398170057838702 82826333439724818 68191339757242734) (.w4 416092473912799698 186693005237366330 186842366761831734 95249964454056962)))) (.seq (.seq (.seq (.w4 421024625510521477 145456951027503502 376411258127851238 146583593964344510) (.w4 34130848967627186 35966075611294155 154887475358404674 147989289490256318)) (.seq (.w4 146865068978280750 321381057905465647 205547125375411119 229371481056811382) (.w4 253969372827951189 427497119694787546 86204333834965210 64819421079607598))) (.seq (.seq (.w4 6966748376007914 34138669959020706 68753065616412930 419612852422121022) (.w4 59893209806484298 146723347907675982 159670273459688826 147568120641557602)) (.seq (.w4 439607239444598130 119981833490732274 416092473892605434 137716359289712186) (.seq (.w4 437484589344822458 146865068978409590 153159817036240218 429325976888879682) (.w4 149676563135270826 125893886103594610 437486985890041142 192322294133763642)))))) (.seq (.seq (.seq (.seq (.w4 193448155421807802 180219226589041074 228914362145149006 32902269269640102) (.w4 157276159757983913 215406111272931662 124768415689018690 380065996463997342)) (.seq (.w4 193448155385627558 131945224406118186 141093247052353338 71569197307362) (.w4 181485855453557382 180219235469169310 233944698760007758 283662251278541098))) (.seq (.seq (.w4 137152734877914298 128286526573841798 496842571751427750 157700987852620202) (.w4 132790371059573998 124768458754035882 455087306783522818 250447478150730790)) (.seq (.w4 121812211165638570 193449379451310530 131945224406111614 192330634885664570) (.seq (.w4 146864433317090490 24431300986965931 159398097074589734 205127305344621519) (.w4 144471758544634866 376553116883559210 153201116368411598 181349842536966830))))) (.seq (.seq (.seq (.w4 193448795364201430 65799335053167890 433403193560731562 180220051292237542) (.w4 49750712876467966 146864433329545782 34135358847877287 144471539441537282)) (.seq (.w4 361343679994997086 351845878400482 147994872882857342 68191142251794506) (.w4 65799335087779526 422429384665010090 159670582665352538 331613036712760322))) (.seq (.seq (.w4 153193797899454254 431160666640025890 10771956375695062 125473383027904622) (.w4 149398541555664786 190492393245837134 127864872400400102 10806084197487034)) (.seq (.w4 34138511105270993 146723339292184834 137715938121683094 159670582696029926) (.seq (.w4 159391117977785346 45256771628011598 63550205538312886 85924868792065942) (.w4 273248690915447090 59181494685468402 229382 0))))))))
def a24 : List (Nat × Nat) := [(3334,2576175538527417499184176482746399),(1043,1013423729035018284),(1280,927853686847537196),(676,2611552760622545637737756206747190761789209583878643482654),(2283,116744752183955174426628990242129958836907751789273114),(1629,11693407061296543742570919250315008315473510105092),(978,4564037388825836218383854897471532),(233,46405531800543562406684547605449819817760489046045),(943,163214320817501450129907917),(1002,40047557410409416507499614191615483948),(1779,23386713756990858643591682202640140942888149549073),(76,42540062788507636391125288782609784876),(584,319902813925971356825727087228256472367108),(321,1272668251528575922841386721291),(1,7877508180334620363665625907810917092930797996543817431815472790526069030631527129099)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 34138897592296653 193590318833143882 159391117977782094 158093441669337166) (.w4 145453944499544614 501247970283819418 74322298209934 36393235877921650)) (.seq (.w4 261002399114268890 273948130357088426 146724361687732482 393154479486603414) (.w4 68752511650960678 192322642281443358 167693199341589690 148127749529636874))) (.seq (.seq (.w4 217657571983425566 154886238091150194 273948130357088426 59049497487282434) (.w4 71577785140642 49474799877292050 308154388034291086 82269138764236846)) (.seq (.w4 146723347924723294 68191142181148030 65799335087779526 422429384665010090) (.w4 180218255965230426 10770732302667854 195281912012575162 85502750790457930)))) (.seq (.seq (.seq (.w4 159386633778302986 309277074188636238 146442195120756926 129551750904482342) (.w4 145452939668296054 65799339345388610 181349318440588234 32168104647267706)) (.seq (.w4 49750712931517022 308146253320356594 158506407115559974 146438441304000714) (.w4 5423120263881514 197249605056397702 150096632509179486 64955026203020682))) (.seq (.seq (.w4 362871407444318 5560331282482930 297035873004881286 181345792398799494) (.w4 159809928602129366 68752850789404594 190501082199437342 193448155421806702)) (.seq (.w4 125472034381174142 186694147768518546 149397325835998210 159670883296020302) (.seq (.w4 13724810802659635 146304660474528158 146723347902837478 57355350961131670) (.w4 216248027964573322 80156929850023810 151790953968510578 404275279540457778)))))) (.seq (.seq (.seq (.seq (.w4 144190231923720562 147989877866172586 159398170101355706 121109112064249106) (.w4 437484589344819566 416377616876908182 158542582412149878 146865068941064102)) (.seq (.w4 68611623750275222 44162256200478194 157281099072083937 80158205269708118) (.w4 154886161070360978 153193797962635510 424820624898461698 121106616749853970))) (.seq (.seq (.w4 437484589346393398 186841821417123542 501241403095586034 52998691735408790) (.w4 62985143615557706 312648332826837002 193456384542581310 125471776583521662)) (.seq (.w4 137724489403796810 159390705441903962 159776635071828046 141371986166612846) (.w4 227930944641632950 346287036194034894 224832937417838738 146579135849769654)))) (.seq (.seq (.seq (.w4 121106616749853970 120686028047058842 193738027293018026 188664305100194918) (.w4 149408140562859126 146720449002144998 353765874929322 308435747000624006)) (.seq (.w4 193590319053082722 119701062940950834 192321980855420818 146864433317090490) (.w4 101508140897472954 6689856195595002 11334000254980470 47218537662720374))) (.seq (.seq (.w4 79732252227866630 40185228242782866 91832557758382170 361345595296516002) (.w4 413851390076860326 70744612472290 356961567190742 308435747072052062)) (.seq (.w4 121106715820630918 416385210380783714 141093891245277490 68189827922988526) (.seq (.w4 192322294123933382 180218831516406970 193731060628787642 39305147459244466) (.w4 421872027061258030 158541719426237422 129838414133931222 144471831564067362))))))) (.seq (.seq (.seq (.seq (.seq (.w4 154893002703968542 131947663954611678 68190974685024118 122666072425433002) (.w4 192322294133108454 159391117758895290 137716518011866386 180218075561791930)) (.seq (.w4 402302836192809038 69036146834999206 342630863677891650 497021679477789342) (.w4 132225458119579338 127863953331523062 433413802115010678 186694147489732302))) (.seq (.seq (.w4 180217946727583814 137716518011867214 326552427068592570 381895999278388178) (.w4 291115591403639090 167701587637776378 205278831790859330 250446395742031730)) (.seq (.w4 68754787928706650 186694147779800634 117731773240119366 160093181665809410) (.w4 14570708912639818 312650304260836087 111679636104352142 435667135170940994)))) (.seq (.seq (.seq (.w4 167701587637775166 147569168961179722 124908345656936898 117731425281576442) (.w4 146582979778252146 422436922268649930 146865068978409906 143486544463730010)) (.seq (.w4 403855605338114507 226238203671819530 131945220117825722 69033819061685754) (.w4 422427314769965522 14569343101767026 143488138025698250 186834713244930158))) (.seq (.seq (.w4 146865068914053554 159670883313717146 158554054506483695 153204458013790606) (.w4 124912537552752946 68198666971451254 147566952474150826 147998176073822674)) (.seq (.w4 146724533353387354 180217946727585146 230574545248784462 308434566027215818) (.seq (.w4 193455031628541670 455074670754207102 146864433317090338 154847464345375782) (.w4 188247667228216750 68194092856708590 435947528100191850 147991282381958886)))))) (.seq (.seq (.seq (.seq (.w4 159398170101486970 308465872069006682 122654827900374493 308438912798887282) (.w4 192322294027456522 146865068914054334 195845368727310234 32440006098889254)) (.seq (.w4 157274768403923862 383439400987987042 158545507386458362 164456310036302246) (.w4 455929674308196994 125753191538822454 69315302580882554 68330153119385506))) (.seq (.seq (.w4 413852923321059246 34133958772469462 186694147509784746 193448151120680126) (.w4 146864433329673598 159670883313717146 68191498584364419 372044225945217586)) (.seq (.w4 146723347903089062 10488660307547514 159390740051591170 159963293284242470) (.w4 192322259803770130 137571897950906703 154883704034623858 123228897794663942)))) (.seq (.seq (.seq (.w4 121814199777955230 455074670754206146 146864433317090338 10524802505577510) (.w4 482942781186321969 71424595431722482 186833532296304810 140531246568902730)) (.seq (.w4 496034395346636166 180217946758255042 145465364005228622 98731160119357158) (.w4 147990144087294366 178531557848584090 455074670749619158 167694255884145698))) (.seq (.seq (.w4 180217946728118034 372044131229044814 159670883313718658 69035580002833927) (.w4 147998176073813406 402447026757801150 433411491422605618 122665612566404046)) (.seq (.w4 140530855505106438 5565146011209094 159390740051591170 159963293284242470) (.seq (.w4 192322259803770130 160094805373161642 131912227285176138 157287837959260050) (.w4 273387010001673166 372044131233501194 372088622616215710 0))))))))
def a25 : List (Nat × Nat) := [(978,557133470315653835249586544684),(2320,3911065554387413901317),(1376,557133470315644828050331803692),(74,23386869848598446145867507961272440191647530450949),(871,5192928278685325645665951890538634),(2643,3885810270685760663202272165969542386874368116684381902252855784738253786000096591880)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 178671775701477709 496033192727221202 160093181709455810 159390078312451914) (.w4 146865068978410842 150389540585247155 313499088248963330 416385154507935782)) (.seq (.w4 167694651054167402 5565030095859414 144472531892371458 156152751245796047) (.seq (.w4 361350680853024806 148270846085635146 144471878698083022 162204578998194322) (.w4 455929674629844838 186692794600722330 193315814557160638 57070660029975826)))) (.seq (.seq (.w4 161227572586284786 192886227646492586 68754508759895542 69174590916200350) (.w4 240029888840797494 413840669779233970 159390718309111130 121953716312182862)) (.seq (.w4 310970508196653742 190492715356073626 72277906231370 68611623781871230) (.seq (.w4 180360986446605810 161357538464699758 167701819323254694 180220223061693454) (.w4 127900056773005390 153479039301266905 86204363850191162 192885136768176306))))) (.seq (.seq (.seq (.w4 180649440649614754 207557049862002038 96902349917990349 36382593090130302) (.w4 162204467307024698 353366347290378 308709014335324174 416385154507935782)) (.seq (.w4 5562723915599410 193171267686170626 65800284281443334 429324628177129962) (.seq (.w4 192322689300894366 159391091951866882 241721148459614367 43558263443890822) (.w4 206251895199343174 180649440519193166 493300905874806 158787706105824474)))) (.seq (.seq (.w4 146438441486846714 401422971296224258 312053570929363706 110554144004440658) (.w4 296327547094110274 421866567746654590 114356534373193078 167701346790344602)) (.seq (.w4 193026969459826938 192885549150835094 194571379834298610 70886455842206) (.seq (.w4 17812782175432318 147572677592023054 312050830805118522 146195526383370834) (.w4 54403704783180089 101695086877673594 146160728619682886 144892382010609730)))))) (.seq (.seq (.seq (.seq (.w4 240030915453726422 297028554444311730 180501719531328882 200767913538687382) (.w4 69174590916210178 186834528538406386 493300632855174 416376362859955418)) (.seq (.w4 295901137298494466 23578294583362222 43699005183296078 414406037922456134) (.seq (.w4 194856939054640698 126875427900429682 167701346791131058 59053934433083106) (.w4 16964375823717786 180642066399690754 85512345888784867 153477952887132170)))) (.seq (.seq (.w4 345590392723286702 16964680723148442 65794945588990434 125751048382259450) (.w4 62559907520645026 413851686416221658 418769514204692482 180360599802680690)) (.seq (.w4 147990333224326506 180218831516276058 384147657202438222 150380637056078138) (.seq (.w4 142228389749926590 146865068942233750 421866507736256582 68611623797593462) (.w4 192323290584264178 190493054601203866 380875353821487750 152075555653100634))))) (.seq (.seq (.seq (.w4 495468992916689162 121812202584349514 345585427554708162 146724529061965466) (.w4 180501332995936386 56084127661626778 418764398803748438 68754100751635458)) (.seq (.w4 180641684143015838 149116233024738650 14293554829233655 495467274938165834) (.seq (.w4 202604463020380386 145452969506574678 385136381363687602 16963370807005670) (.w4 201188077545008642 148693634124812430 194434348626417002 56084127661626778)))) (.seq (.seq (.w4 418764398803748438 68191198042854402 69174590916200334 192323290584264178) (.w4 157944672606029662 14289702204155182 495470968610037770 148412446766867778)) (.seq (.w4 25407705821024166 219622180021016190 308717200552171278 439879523240583814) (.seq (.w4 194716248773570106 56084127660322518 137576394962960386 68191395538470818) (.w4 3873104922510 0 0 0)))))))
def a26 : List (Nat × Nat) := [(461,2576175541247648221312877330939934),(785,2743310197946483925473567171323416837052514358),(1132,8301935647660289040428),(471,557133470315653840197455978540),(901,1873875508438385100036558987378586469809970979189152334538525657890820)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 55 then (if page < 27 then (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d242807a18f421e4a3c586d40d3f15f02a1c5420a7714c8290048d08d8108c197c329860d0bf215fc2a0053f0a7814ec29d05390a3011e01530014 else (if page < 2 then 0x28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a else 0x29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a)) else (if page < 4 then 0x29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a else (if page < 5 then 0x2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca else 0x2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b))) else (if page < 9 then (if page < 7 then 0x2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b else (if page < 8 then 0x2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b else 0x2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc)) else (if page < 11 then (if page < 10 then 0x2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c else 0x2d1a5a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca05938b26964c) else (if page < 12 then 0x2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168e else 0x2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x2e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f else (if page < 15 then 0x2f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17542ea65d48ba89750 else 0x2fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc91791)) else (if page < 18 then (if page < 17 then 0x30246040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d2 else 0x30a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0c9818302e6058c0a1813) else (if page < 19 then 0x312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c42988431066208c40187e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b1855 else 0x31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca3192631cc6318c53188630cc6118c1318062fcc5f18bd317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898))) else (if page < 23 then (if page < 21 then 0x32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da else (if page < 22 then 0x32b66568cac995732ac6554caa195332a46544ca8194f329c6534ca6194b32946524ca41947328c6514ca2194332846504ca0193f327c64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b else 0x3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc1198032fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c)) else (if page < 25 then (if page < 24 then 0x33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d else 0x343e6878d0e9a1c34366868d0c9a18342e6858d0a9a1434246844d081a0f341c6834d061a0b34146824d041a07340c6814d021a0334046804cff99fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de) else (if page < 26 then 0x34c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50349e6938d269a4c34966928d249a48348e6918d229a4434866908d209a40347e68f8d1e9a3c347668e8d1c9a37346c68d4d199a32346268c0d179a2e345a68a8d149a28344e6898d129a2434466888d109a20 else 0x354a6a90d519aa235426a80d4f9a9d35386a6cd4d1a9935306a5cd4b1a9535286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a64))))) else (if page < 41 then (if page < 34 then (if page < 30 then (if page < 28 then 0x35ce6b98d729ae435c66b88d709ae035be6b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad435a66b48d689ad0359e6b38d669acc35966b28d641ac7358c6b14d621ac235826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6 else (if page < 29 then 0x36506c9cd931b2436466c88d909b20363e6c78d8e9b1c36366c68d8c9b18362e6c58d8a9b1436266c48d889b10361e6c38d869b0c36166c28d849b08360e6c18d829b0436066c08d809b0035fe6bf8d7e9afc35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb8d769aec35d66ba8d749ae8 else 0x36d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4d36986d2cda51b4936906d1cda31b4536886d0cda11b4136806cfcd9f1b3d36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b29)) else (if page < 32 then (if page < 31 then 0x37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6dacdb51b69 else 0x37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda37b26f60deb9bd637aa6f50de99bd237a26f40de79bce379a6f30de59bca37926f20de39bc6378a6f10de11bc137806efcddf1bbd37786eecddd1bb8376e6ed8dda9bb437666ec8dd89bb0375e6eb4dd61baa) else (if page < 33 then 0x385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f383c7074e0e1c1b38347064e0b9c16382a7050e099c1238227040e079c0e381a7030e059c0a38127020e039c06380a7010e019c0238027000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee else 0x38e871cce391c7138e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce311c6138be7178e2e9c5c38b67168e2c9c5838ae7158e2a9c5438a47138e269c4c38967128e249c48388e7118e229c4438867108e209c40387e70f4e1e1c3b387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f))) else (if page < 37 then (if page < 35 then 0x396a72d0e599cb2396272c0e579cae395a72ace551ca93950729ce531ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c993930725ce4b1c953928724ce491c913920723ce471c8d3918722ce451c893910721ce431c853908720ce411c81390071fce3f1c7d38f871ece3d1c7938f071dce3b1c75 else (if page < 36 then 0x39ea73d0e799cf239e273c0e779cee39da73b0e759cea39d273a0e739ce639ca7390e719ce239c27380e6f9cde39ba7370e6d9cda39b27360e6b9cd639aa7350e699cd239a27340e679cce399a7330e659cca39927320e639cc6398a7310e619cc239827300e5f9cbe397a72f0e5d9cba397272e0e5b9cb6 else 0x3a7274e0e9b9d363a6a74d0e999d323a6274c0e979d2e3a5a74b0e959d293a50749ce931d253a48748ce911d213a40747ce8f1d1d3a38746ce8d1d193a30745ce8b1d153a28744ce891d113a20743ce869d0c3a167428e841d073a0c7414e819d023a027400e7f9cfe39fa73f0e7d9cfa39f273e0e7b9cf6)) else (if page < 39 then (if page < 38 then 0x3af275e0ebb9d763aea75d0eb99d723ae275c0eb79d6e3ada75b0eb59d6a3ad275a0eb39d663aca7590eb19d623ac27580eaf9d5e3aba7570ead9d5a3ab27560eab9d563aaa7550ea99d523aa27540ea79d4e3a9a7530ea59d4a3a927520ea39d463a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a else 0x3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89db03b5e76b8ed69dab3b5476a4ed41da73b4c7694ed21da33b447684ed01d9f3b3c7674ece1d9b3b347664ecc1d973b2c7654eca1d933b227640ec79d8e3b1a7630ec59d8a3b127620ec39d863b0a7610ec19d823b027600ebf9d7e3afa75f0ebd9d7a) else (if page < 40 then 0x3bf877ecefd1df93bf077dcefb1df53be877ccef91df13be077bcef71ded3bd877acef51de93bd0779cef31de53bc8778cef11de13bc0777ceef1ddd3bb87768eec9dd83bae7758eea9dd43ba67748ee89dd03b9e7738ee69dcc3b967728ee49dc83b8e7718ee29dc43b867708ee09dc03b7e76f8ede9dbc else 0x3c827900f1f9e3e3c7a78f0f1c9e373c6c78d4f1a1e333c6478c4f181e2f3c5c78b4f161e2b3c5478a4f141e273c4c7894f121e233c447884f101e1f3c3c7874f0e1e1b3c347864f0c1e173c2c7854f0a1e123c22783cf071e0d3c18782cf051e093c10781cf031e053c08780cf011e013c0077fceff1dfd)))) else (if page < 48 then (if page < 44 then (if page < 42 then 0x3d047a04f401e7f3cfc79f4f3e1e7b3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e673ccc7994f321e633cc47984f301e5f3cbc7974f2e1e5b3cb47964f2c1e573caa7950f299e523ca27940f279e4e3c9a7930f259e4a3c927920f239e463c8a7910f219e42 else (if page < 43 then 0x3d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f5a1eb33d647ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea73d4c7a94f521ea33d447a84f501e9f3d3c7a74f4e1e9b3d347a64f4c1e973d2c7a54f4a1e933d247a44f481e8f3d1c7a34f461e8b3d147a24f441e873d0c7a14f421e83 else 0x3e047c04f801eff3dfc7bf4f7e1efb3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf3dbc7b74f6e1edb3db47b64f6c1ed73dac7b54f6a1ed33da47b44f681ecf3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec3)) else (if page < 46 then (if page < 45 then 0x3e847d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f273e4c7c94f921f233e447c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f173e2c7c54f8a1f133e247c44f881f0f3e1c7c34f861f0b3e147c24f841f073e0c7c14f821f03 else 0x3f087e0cfc11f813f007dfcfbf1f7d3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb49f683ece7d98fb29f643ec67d88fb09f603ebe7d78fae9f5c3eb67d68fac9f583eae7d58faa9f543ea67d48fa89f503e9e7d38fa69f4c3e967d28fa41f473e8c7d14fa21f43) else (if page < 47 then 0x3f8a7f10fe19fc23f827f00fdf9fbe3f7a7ef0fdd9fba3f727ee0fdb9fb63f6a7ed0fd99fb23f627ec0fd79fae3f5a7eb0fd59faa3f527ea0fd39fa63f4a7e90fd19fa23f427e80fcf9f9e3f3a7e70fcd9f9a3f327e60fcb9f963f2a7e50fc99f923f227e40fc79f8e3f1a7e30fc59f8a3f127e20fc39f86 else 0x400a8011001a00240028000fff9ffe3ffa7ff0ffd9ffa3ff27fe0ffb9ff63fea7fd0ff99ff23fe27fc0ff79fee3fda7fb0ff59fea3fd27fa0ff39fe63fca7f90ff19fe23fc27f80fef9fde3fba7f70fed9fda3fb27f60feb9fd63faa7f50fe99fd23fa27f40fe79fce3f9a7f30fe59fca3f927f20fe39fc6))) else (if page < 51 then (if page < 49 then 0x408a8111021a0424082810101fa03e407a80f101da03a407280e101ba036406a80d1019a032406280c1017a02e405a80b1015a02a405280a1013a026404a8091011a0224042808100fa01e403a807100da01a4032806100ba016402a8051009a01240228041007a00e401a8031005a00a40128021003a006 else (if page < 50 then 0x410a8211041a0824102820103fa07e40fa81f103da07a40f281e103ba07640ea81d1039a07240e281c1037a06e40da81b1035a06a40d281a1033a06640ca8191031a06240c2818102fa05e40ba817102da05a40b2816102ba05640aa8151029a05240a28141027a04e409a8131025a04a40928121023a046 else 0x418a8311061a0c24182830105fa0be417a82f105da0ba417282e105ba0b6416a82d1059a0b2416282c1057a0ae415a82b1055a0aa415282a1053a0a6414a8291051a0a24142828104fa09e413a827104da09a4132826104ba096412a8251049a09241228241047a08e411a8231045a08a41128221043a086)) else (if page < 53 then (if page < 52 then 0x420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee41da83b1075a0ea41d283a1073a0e641ca8391071a0e241c2838106fa0de41ba837106da0da41b2836106ba0d641aa8351069a0d241a28341067a0ce419a8331065a0ca41928321063a0c6 else 0x428c85150a22143428485050a0213f427c84f509e213b427484e509ba136426a84d1099a132426284c1097a12e425a84b1095a12a425284a1093a126424a8491091a1224242848108fa11e423a847108da11a4232846108ba116422a8451089a11242228441087a10e421a8431085a10a42128421083a106) else (if page < 54 then 0x430e86190c2a184430686090c0a18042fe85f90bea17c42f685e90bca17842ee85d90baa17442e685c90b8a17042de85b90b6a16c42d685a90b4a16842ce85990b2a16442c685890b0a16042be85790aea15c42b685690aca15842ae85550aa215342a485450a8214f429c85350a6214b429485250a42147 else 0x438e87190e2a1c4438687090e0a1c0437e86f90dea1bc437686e90dca1b8436e86d90daa1b4436686c90d8a1b0435e86b90d6a1ac435686a90d4a1a8434e86990d2a1a4434686890d0a1a0433e86790cea19c433686690cca198432e86590caa194432686490c8a190431e86390c6a18c431686290c4a188)))))) else (if page < 82 then (if page < 68 then (if page < 61 then (if page < 58 then (if page < 56 then 0x44168829104a208440e8819102a20444068809100a20043fe87f90fea1fc43f687e90fca1f843ee87d90faa1f443e687c90f8a1f043de87b90f6a1ec43d687a90f4a1e843ce87990f2a1e443c687850f021df43bc87750ee21db43b487650ec21d743aa87510e9a1d243a0873d0e721cd439687290e4a1c8 else (if page < 57 then 0x449e8939126a24c44968921123a246448a8911121a2424482890111fa23e447a88f111da23a447288e111ba236446a88d1119a232446288c1117a22e445a88b1115a22a445288a1113a226444a8891111a2224440887d10f221d4438886d10d22194430885d10b22154428884d108a210441e8839106a20c else 0x45b68b6916ca2d845ae8b5916aa2d445a68b49168a2d0459c8b3516622cb45948b2516422c7458c8b1516122bc45728ab5154a2a645488a8914fa29d45388a6d14c229745288a4d147228d45168a21140a27f44ec89c9137a26e44ce8995132226044be897112da25944b0895912aa25444a68949128a250)) else (if page < 59 then 0x463a8c7118da31a46328c6118b231546288c4d189231146208c3d187230d46188c2d185230946108c1d183230546068c09180a30045fe8bf917ea2fc45f68be917ca2f845ee8bd917aa2f445e68bc9178a2f045de8bb9176a2ec45d68ba9174a2e845ce8b99172a2e445c68b89170a2e045be8b7916ea2dc else (if page < 60 then 0x46bc8d751ae235b46b48d651ac235746ac8d551aa235346a48d451a7a34e469a8d311a5a34a46928d211a3a346468a8d111a1a34246828d0119fa33e467a8cf119da33a46728ce119ba336466a8cd1199a33246628cc1197a32e465a8cb1195a32a46528ca1193a326464a8c91191a32246428c8118fa31e else 0x47408e7d1cf239d47388e6d1cd239947308e5d1cb239547288e4d1c9239147208e391c6a38c47168e291c4a388470e8e191c2a38447068e091c0a38046fe8df91bea37c46f68de91bca37846ee8dd51ba237346e48dc51b8236f46dc8db51b6236b46d48da51b4236746cc8d951b2236346c48d851b0235f))) else (if page < 64 then (if page < 62 then 0x47c48f851f023df47bc8f751ee23db47b48f651ec23d747ac8f551ea23d347a48f451e823cf479c8f351e623cb47948f251e423c7478c8f151e223c347848f051e023bf477c8ef51dda3ba47728ee11dba3b6476a8ed11d9a3b247628ec11d7a3ae475a8eb11d5a3aa47528ea11d3a3a647488e8d1d123a1 else (if page < 63 then 0x48449085210241f483c907520e241b4834906520c2417482c905520a241348249045208240f481c9035206240b481490252042407480c901520224034804900520023ff47fc8ff51fe23fb47f48fe51fc23f747ec8fd51fa23f347e48fc51f823ef47dc8fb51f623eb47d48fa51f423e747cc8f951f223e3 else 0x48c49185230245f48bc917522e245b48b4916522c245748ac915522a245348a49145228244f489c9135226244b489491252242447488c9115222244348849105220243f487c90f521e243b487490e521c2437486c90d521a2433486490c5218242f485c90b5216242b485490a52142427484c90952122423)) else (if page < 66 then (if page < 65 then 0x495492a525424a7494c929525224a349449285250249f493c927524e249b4934926524c2497492a9251249a49249229241247a48e491a9231245a48a4910921d24324854908920d240a48048fe91f923ea47c48f691e923ba47648ea91d1238a47048de91b9236a46c48d691a9234a46848cc91952322463 else 0x49de93b9276a4ec49d693a9274a4e849ce939927224e249c2938126fa4de49ba937126da4da49b2936126b24d549a6934926824cf499c933526624cb4994932526424c7498c931526224c34984930526024bf497c92f525e24bb497492e525c24b7496c92d525a24b3496492c525824af495c92b525624ab) else (if page < 67 then 0x4a6094bd297252d4a5894ad29525294a50949d29325254a48948d29125214a40947d28f251d4a38946d28d25194a30945d28b25154a28944d28925114a20943d287250d4a18942d28525094a10941d282a5044a069409280a50049fe93f927ea4fc49f693e927ca4f849ee93d927aa4f449e693c9278a4f0 else 0x4aec95d52ba25734ae495c52b8256f4adc95b52b6256b4ad495a52b425674acc95952b225634ac495852b0255f4abc95752ae255b4ab495652aba5564aaa95512a9a5524aa295412a7a54e4a9a95312a5a54a4a9295212a3a5454a88950d2a125404a7e94f529da53a4a7294e129ba5354a6894cd2992531)))) else (if page < 75 then (if page < 71 then (if page < 69 then 0x4b7696e52dc25b74b6c96d52da25b34b6496c52d825af4b5c96b52d625ab4b5496a52d425a74b4a96912d1a5a14b4096792cea59c4b3696692cca5984b2e96592caa5944b2696492c8a5904b1e96392c6a58b4b1496252c425874b0c96152c225834b0496052c0257f4afc95f52be257b4af495e52bc2577 else (if page < 70 then 0x4c229841307a60e4c1a983130526084c0e9811301a6024c0298012ffa5fc4bf697e52fc25f74bea97d12f9a5f24bde97b52f5a5ea4bd297a12f225e34bc497852f025df4bbc97752ee25d94bae97552e9a5d24ba297412e725cd4b98972d2e525c94b90971d2e325c54b88970d2e125c04b7e96f92dea5bc else 0x4cca9991331a6624cc2998132f265d4cb6996932ba6544ca69949328a6504c9e9939326a64c4c969929324a6484c8e9919322a6444c869909320a6404c7898ed31d26394c6e98d5319a6324c6298c1317a62e4c5a98b1315a62a4c5298a1313a6264c489889310261e4c38986d30d26194c2e9855309a612)) else (if page < 73 then (if page < 72 then 0x4d5e9ab9356a6ac4d569aa9354a6a84d4e9a99352a6a44d469a89350a6a04d3e9a7934ea69c4d369a6934ca6984d2e9a5934aa6944d269a45348268f4d1c9a35346268b4d149a2534426874d0c9a15341a6824d0099fd33f267d4cf899ed33d26794cf099dd339a6704cde99b9336a66b4cd499a1333a666 else 0x4dfc9bf537da6fa4df29be137ba6f54de69bc9378a6f04dde9bb9376a6ec4dd49b9537226e24dc09b7d36f26dd4db89b6d36d26d94db09b5d36b26d54da89b45367a6cd4d989b2d36526c94d909b1d362a6c44d869b09360a6c04d7e9af935ea6bc4d769ae935ca6b84d6e9ad935aa6b44d669ac9358a6b0) else (if page < 74 then 0x4e909d1d3a327434e849d053a0273f4e7c9cf539e273b4e749ce539c27374e6c9cd539927314e609cbd397272d4e569ca9394a7284e4e9c99392a7244e469c89390a7204e3e9c7938ea71c4e369c6938ca7184e2e9c51389a7124e229c41387a70e4e169c2938427074e0c9c1538227034e049c0538026ff else 0x4f2a9e453c8278f4f1c9e353c6278b4f129e213c3a7864f069e093c0a7804efe9df93bea77b4ef49de13bb27754ee89dcd3b8a7704ede9db93b6a76c4ed69da93b4a7684ecc9d953b227634ec49d853b0275f4ebc9d753ae275b4eb49d653ac27574ea89d4d3a927514ea09d3d3a7274d4e989d2d3a52749))) else (if page < 78 then (if page < 76 then 0x4fbe9f793eea7dc4fb69f693eca7d84fae9f593eaa7d44fa69f493e8a7d04f9e9f393e6a7cc4f969f293e4a7c84f8e9f193e2a7c44f869f093e0a7c04f7e9ef93dea7bc4f749ee13db27b54f689ecd3d927b14f5e9eb53d627ab4f549ea53d427a74f489e8d3d0a79e4f3a9e713cda79a4f329e613cba796 else (if page < 77 then 0x5070a0c1416282b504ea09541228215040a07d40d28195030a05d40aa8145026a049408a810501ea039406a80a5010a01d40328055008a00d401280150009ffd3ff27fd4ff89fed3fd27f94ff09fdd3fb27f54fe89fcd3f927f14fe09fb93f6a7ec4fd69fa93f4a7e84fce9f993f2a7e44fc69f893f0a7e0 else 0x515ca2b545628aa5152a29d45328a55148a285450289d5134a26544ba896512aa251448a890511ea239446a8895110a219441a88250fea1f943ea87b50eea1d943aa87450dca1b5436286b50d4a1a1430a85f50bca16942ca85850aca14d429284e509aa131425a84a5092a121423a8465086a0fd41ea83a)) else (if page < 80 then (if page < 79 then 0x5248a489490a920523ca47548c2917522ca455489a912521ca42d4852908520ca41548128ff51faa3f147da8fa51f2a3e1478a8ed51d8a3ad47428e751cca39547128e051bea36d46ca8d851a8a345467a8cc518ea319462a8c45186a30546028be517aa2f145da8ba5172a2e145ba8b6516aa2c9458a8af else 0x53a2a73d4e729cd5396a7214e329bc5376a6e94dca9b85364a6c14d429a7534ca68d4d0299f532ca6494c8a990530ea6054bda97a52daa5b14b5a96852caa5614ab295352a4a5394a6294b5294a5254a42947528ca5154a1a9415280a4ed49d29395268a4cd4992930525ea4b9496a92b5254a4a1493a926) else (if page < 81 then 0x549ca9355262a4b5494a9255242a47548ca9155222a435484a9055202a3f546ca8d551a2a335464a8c55182a2f545ca8a95122a235442a88150faa1e543aa86d50caa125422a841506aa0b5414a825503aa055400a7ed4fd29f953eca7d54fa29f053dea7b54f5a9ea53d2a79d4f1a9e153baa7714eb29d2 else 0x5524aa455482a8f551caa355462a8b5514aa25543aa86550aaa11541aa825502aa0153faa7e54f8a9ed53d2a7954f0a9dd53b2a7554e8a9cd5392a7154e0a9bd5372a6d54d8a9ad5352a6954d0a99d5332a6554c8a98d5312a6154c0a97d52f2a5d54b8a96d52d2a5954b0a95d52b2a5554a4a9455282a4f))))) else (if page < 96 then (if page < 89 then (if page < 85 then (if page < 83 then 0x55a6ab49568aad0559eab39566aacc5596ab29564aac8558eab19562aac45586ab09560aac0557eaaf955eaabc5576aae955caab8556eaad955aaab45566aac9558aab0555eaab9556aaac5556aaa9554aaa8554eaa99552aaa45546aa89550aaa0553eaa7954eaa9c5536aa6954caa98552eaa5954a2a93 else (if page < 84 then 0x5626ac49588ab10561eac39586ab0c5616ac29584ab08560eac19582ab045606ac09580ab0055feabf957eaafc55f6abe957caaf855eeabd957aaaf455e6abc9578aaf055deabb9576aaec55d6aba9574aae855ceab99572aae455c6ab89570aae055beab7956eaadc55b6ab6956caad855aeab5956aaad4 else 0x56cead995b2ab6456c6ad895b0ab6056bead795aeab5c56b6ad695acab5856aead595aa2b5256a2ad415a7ab4e5698ad2d5a4ab48568ead195a2ab445680acfd59f2b3d5676ace959cab38566cacd559a2b2f565cacb55962b2b5654aca55942b275648ac855902b1f563cac7158dab195630ac5958aab14)) else (if page < 87 then (if page < 86 then 0x574eae995d2aba45746ae895d0aba0573eae795ceab9c5736ae695ccab98572eae595caab945726ae495c8ab90571eae395c6ab8c5716ae295c4ab88570eae195c2ab845706ae095c0ab8056feadf95beab7c56f6ade95bcab7856eeadd95baab7456e6adc95b8ab7056deadb95b6ab6c56d6ada95b4ab68 else 0x57d2afa15f3abe657caaf915f1abe257c2af815efabde57baaf715edabda57b2af615ebabd657aaaf515e9abd257a2af415e7abce579aaf315e5abca5792af215e3abc6578aaf095e0abc0577eaef95deabbc5776aee95dcabb8576eaed95daabb45766aec95d8abb0575eaeb95d6abac5756aea95d4aba8) else (if page < 88 then 0x5854b0a56142c27584cb0956122c235844b0856102c1f583cb07560e2c1b5834b06560c2c17582cb05560a2c135824b0456082c0f581cb0356062c0b5814b0256042c07580cb0156022c035804b0056002bff57fcaff55fe2bfb57f4afe55fc2bf757ecafd55fa2bf357e2afc15f7abee57daafb15f5abea else 0x58d8b1a56342c6758ccb1956322c6358c4b1856302c5f58bcb17562e2c5b58b4b16562c2c5758acb15562a2c5358a4b1456282c4f589cb1356262c4b5894b1256242c47588cb1156222c435884b1056202c3f587cb0f561e2c3b5874b0e561c2c37586cb0d561a2c335864b0c56182c2f585cb0b56162c2b))) else (if page < 92 then (if page < 90 then 0x5958b2ad6552ca95950b29d6532ca55948b28d6512ca15940b27d64f2c9d5938b26d64d2c995930b25d64b2c955928b24d6492c915920b23d6472c8d5918b22d6452c895910b21d6432c855908b20d6412c815900b1fd63f2c7d58f8b1ed63d2c7958f0b1dd63b2c7558e8b1cd6392c7158e0b1bd6372c6d else (if page < 91 then 0x59dcb3b56762ceb59d4b3a56742ce759ccb3956722ce359c4b3856702cdf59bcb37566e2cdb59b4b36566c2cd759acb35566a2cd359a4b3456682ccf599cb3356662ccb5994b3256642cc7598cb3156622cc35984b3056602cbf597cb2f565e2cbb5970b2dd65b2cb55968b2cd6592cb15960b2bd6572cad else 0x5a5eb4b9696ad2c5a56b4a9694ad285a4eb4956922d235a44b4856902d1f5a3cb47568e2d1b5a34b46568c2d175a2cb45568a2d135a24b4456882d0f5a1cb4356862d0b5a14b4256842d075a0cb4156822d035a04b4056802cff59fcb3f567e2cfb59f4b3e567c2cf759ecb3d567a2cf359e4b3c56782cef)) else (if page < 94 then (if page < 93 then 0x5ae2b5c16b7ad6e5adab5b16b5ad6a5ad2b5a16b3ad665acab5916b1ad625ac2b5816afad5d5ab6b5696acad585aaeb5596aaad545aa6b5496a8ad505a9eb5396a6ad4c5a96b5296a4ad485a8eb5196a2ad445a86b5096a0ad405a7eb4f969ead3c5a76b4e969cad385a6eb4d969aad345a66b4c9698ad30 else 0x5b64b6c56d82daf5b5cb6b56d62dab5b54b6a56d42da75b4cb6956d22da35b44b6856d02d9f5b3cb6756ce2d9b5b34b6656cc2d975b2cb6556ca2d935b24b6456c82d8f5b1cb6356c62d8b5b14b6256c42d875b0cb6156c22d835b04b6056c02d7f5afcb5f56be2d7b5af4b5e56bbad765aeab5d16b9ad72) else (if page < 95 then 0x5beab7d16f9adf25be2b7bd6f6adec5bd6b7a96f4ade85bceb7996f2ade45bc6b7896f0ade05bbeb7796eeaddc5bb6b7696ecadd85baeb7596eaadd45ba6b7496e8add05b9eb7396e6adcc5b96b7296e4adc85b8eb7196e2adc45b86b7096e0adc05b7eb6f96deadbb5b74b6e56dc2db75b6cb6d56da2db3 else 0x5c72b8e171bae365c6ab8d1719ae325c62b8c1717ae2e5c5ab8a9713ae265c4ab891711ae225c42b88170fae1e5c3ab87170dae1a5c32b86170bae165c2ab851709ae125c22b841707ae0e5c1ab831705ae0a5c12b821703ae065c0ab811701ae025c02b8016ffadfe5bfab7f16fdadfa5bf2b7e16fbadf6)))) else (if page < 103 then (if page < 99 then (if page < 97 then 0x5d02b9fd73f2e7b5cf2b9e173bae765ceab9d1739ae715ce0b9bd7372e6d5cd8b9a9734ae675cccb9957322e635cc4b9857302e5f5cbcb97572e2e5b5cb4b96572c2e575cacb95572a2e535ca4b9457282e4f5c9cb9357262e4b5c94b9257242e475c8cb9157222e435c84b9057202e3e5c7ab8f171dae3a else (if page < 98 then 0x6760e4f1ceeb6476f12dc55cb02f276e7ee849a20b682776aca3d8e5b20463fec851aafb7f35d6cbad575a2eb35d64bac57582eaf5d5cbab57562eab5d52baa17532ea25d42ba8174fae9d5d38ba6d74d2e985d2eba5974aae935d24ba457482e8f5d1cba357462e8b5d14ba25743ae865d0aba11741ae82 else 0x758aeb11d61b8b27160eb05d603abe757aeaf1d5dbaba7572eae1d5bb8ac69c2ead9d5abab47150e29dd583aaf755ceaadd5538a4754eea99c51baa57548d031e0e340b6814cb3597032de65baea81e10bc1f783cf081e0eb59a6daccb8596fba9c7534e279c4eba0c761cc4d5d05b8647a08cd9d8673605)) else (if page < 101 then (if page < 100 then 0x7192ebe9d7c38c8718eebddd7abaf4718cdfa1d773aed75d8d7b5aeb38c56be4d75dd74bae875cee311c61b8c27180e2fdc5f3ae675cae2f1adb3ae36b64eb85c5dbae07174eb7dd6f3add75b8eb6dc5cbad875aeeb59c5c3ad4716eeb4dab13ad2759eeb39c5b38b5759ad5c1a9738b47592eb21c59bac6 else 0x6ce2ece9d9cb8d8766cecd5d993b31765eecb9d96bb2c71aeecadd953b297650d939d93b8d46ca8ec99b2c3b247646ec89d90bb20763eec79c69b6576caae349d8db8d17634d921b193b16719eec55d89bb117620d865c673b0c719ae47dd85bb0a7612ec21d83b8cc7196ec15c653b017600ebf9d7ebafc) else (if page < 102 then 0x6dbcedb9db6bb6b76d4eda5db436ea76cced95db23b636d6aed89c7538e971d0ed81c7338e576bcdae9c71bb5d6de2ed71dad3b5876aeed59daab8e271c2ed4db75b8e06ddaed49da8bb50769eed39b74bb4d6d7ced2db553b497690da69da338de768aed0dc6dbb426cf8ed05da03b3f71b4ecf9d9ebb3b else 0x7748ee8db96bba27742ee81dcfbb9e71eaee75dce3b9b71e8ee69c79bb997730ee5ddcb38f271e2dca9dcabb9471e0e3bddc9bb927722ee41dc7bb8e771aee31dc5bb8a7712ee21dc3bb86770aee11dc1bb827702ee01b9738ee76feedf9dbebb7c76f6ede9dbcbb7876eeedd9dbabb7476e4e3b5c7638eb))) else (if page < 106 then (if page < 104 then 0x77c0e3f5bc9bbdf77bcef75dee3bdb77b4ef61debbbd671f8ef55c7dbbd477a6ef49c7d3bd177a0ef3dde73bcd71f2ef31c7c3bcb778eef19de2bbc47786ef09de0bbc0777eeef9bc23bbd7778dde9dddbbb97770de1dddbbbb67768e3dddd9bbb27762eec1dd7bbae775aeeaddd53ba971ecee9ddd33ba5 else (if page < 105 then 0x747ce741d21b9d57808e909d033a47733ae8a5d0eba3d7826e9fdd133a7174d6e879d20ba5b733ce9f5cba3bfe77f8efeddfd397e72e6efe5ca23bf87202e455dfbb97272d6efd9dfab97177e8e435df9b88d77e4e21ddf7bbee77dae20ddf63beb77d2efa1df3b88677ccef95df23be377c4e3f9bc33be1 else 0x73f4f061d103a5774ace9b9cf2ba597812e7cdd243a8b744ae8e5cf43a757828e94de093a767480f005cedbc0874c8e871cf63c17780ee65dd0b39dc7450e6fdcfdb9fe73aee7a9d163a86745ae8d9cefb9fd73dae9d1d32ba857334e9f9d0dbc117470e78dd3cba73742ee865d223a2e7468e9c9d023a00)) else (if page < 108 then (if page < 107 then 0x6ecaf0f180fb88e6f78cd31cbc3c02705ad65d87735c279dadde5affbc7e708ec8c5e1fb8696758c069d79b52b707ee029a78355169c8f405a40303b6b40e1fdbb53a9d60c8e461d8cb9af79facee1890bc4972aee199a8e369e79fccee9e0dba1a7834e821d02bc007444e961cf4ba3574b4f019d453a7a else 0x70f2c8a182a35e162f8bed1a1cb03e7322bfd1c9838537312cb198ef33fd6792c21dabf3448705ce065b5b37955efec5d192eb66b66acf0cd85eaf9761b8d9119e0b114676ecefd81d39b3655adaf1894b5376efadc6db91afa96738cdb59a8357c727ac121c32b34f79c0e2599102fff5e60f129c95af74) else (if page < 109 then 0x7844c671c58b68f6844e571d30ba696b96f2d98b8320f6866f0d192831626bd4f379e17b4727354e9898503cc06262e6f986bb6f77996d415d3c358b636cf0b189db55c7300c69d94e32586abcdab5e53b5f75eb0f0c9c372f8564f8d24dcb3b6ac6304d4c5c85b2106414e6b58dfba8e79aef0c187eb55a else 0xca85879b388645ac3a5941af667058c175965b0056af2e01da0e332f)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<12060 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-12060)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg101 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg102 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg103 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg104 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg105 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg106 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg107 : ∀ i : Fin 64, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg108 : ∀ i : Fin 64, wantedMask (6912+i.val)=outRhs (6912+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg109 : ∀ i : Fin 15, wantedMask (6976+i.val)=outRhs (6976+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<6991) : wantedMask i=outRhs i := by
  by_cases he0_55 : i<3520
  · by_cases he0_27 : i<1728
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
      · by_cases he13_20 : i<1280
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
        · by_cases he20_23 : i<1472
          · by_cases he20_21 : i<1344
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
    · by_cases he27_41 : i<2624
      · by_cases he27_34 : i<2176
        · by_cases he27_30 : i<1920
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
              · have h := outPg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
        · by_cases he34_37 : i<2368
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
          · by_cases he37_39 : i<2496
            · by_cases he37_38 : i<2432
              · have h := outPg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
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
      · by_cases he41_48 : i<3072
        · by_cases he41_44 : i<2816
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
  · by_cases he55_82 : i<5248
    · by_cases he55_68 : i<4352
      · by_cases he55_61 : i<3904
        · by_cases he55_58 : i<3712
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
        · by_cases he61_64 : i<4096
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
              · have h := outPg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
      · by_cases he68_75 : i<4800
        · by_cases he68_71 : i<4544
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
              · have h := outPg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
        · by_cases he75_78 : i<4992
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
          · by_cases he78_80 : i<5120
            · by_cases he78_79 : i<5056
              · have h := outPg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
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
    · by_cases he82_96 : i<6144
      · by_cases he82_89 : i<5696
        · by_cases he82_85 : i<5440
          · by_cases he82_83 : i<5312
            · have h := outPg82 ⟨i-5248,by omega⟩
              rw [show 5248+(i-5248)=i by omega] at h
              exact h
            · by_cases he83_84 : i<5376
              · have h := outPg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · have h := outPg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
          · by_cases he85_87 : i<5568
            · by_cases he85_86 : i<5504
              · have h := outPg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := outPg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
            · by_cases he87_88 : i<5632
              · have h := outPg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := outPg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
        · by_cases he89_92 : i<5888
          · by_cases he89_90 : i<5760
            · have h := outPg89 ⟨i-5696,by omega⟩
              rw [show 5696+(i-5696)=i by omega] at h
              exact h
            · by_cases he90_91 : i<5824
              · have h := outPg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · have h := outPg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
          · by_cases he92_94 : i<6016
            · by_cases he92_93 : i<5952
              · have h := outPg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := outPg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
            · by_cases he94_95 : i<6080
              · have h := outPg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := outPg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
      · by_cases he96_103 : i<6592
        · by_cases he96_99 : i<6336
          · by_cases he96_97 : i<6208
            · have h := outPg96 ⟨i-6144,by omega⟩
              rw [show 6144+(i-6144)=i by omega] at h
              exact h
            · by_cases he97_98 : i<6272
              · have h := outPg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := outPg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
          · by_cases he99_101 : i<6464
            · by_cases he99_100 : i<6400
              · have h := outPg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := outPg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
            · by_cases he101_102 : i<6528
              · have h := outPg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := outPg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
        · by_cases he103_106 : i<6784
          · by_cases he103_104 : i<6656
            · have h := outPg103 ⟨i-6592,by omega⟩
              rw [show 6592+(i-6592)=i by omega] at h
              exact h
            · by_cases he104_105 : i<6720
              · have h := outPg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · have h := outPg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
          · by_cases he106_108 : i<6912
            · by_cases he106_107 : i<6848
              · have h := outPg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := outPg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
            · by_cases he108_109 : i<6976
              · have h := outPg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := outPg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2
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
