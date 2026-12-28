import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3a80e803980e503700da03640d703540d4034c0d2033c0ce03300c803100c002fc0ba02cc0b202c40af029c0a602840a0026809502500930248091024008a022408601c406f01b4065018c05f015c05601500490118044010403f00f003b00ac02a0094024006c01a00640180058014 else 0x7601d707581d307341c907201c6070c1a5068419906601970654193064418e063418c062c189060c16f05b816c058415e0544150053c14e053414b0514144050c142050414004f813d04ec13a04e413804dc13504c012f04b812d04a8127043410b04281090420103040810103fc0eb) else (if page < 3 then 0xa382870a0027109b826d09b0269099c26609902630984260097c25d096c2590960252094024e091c24108e023708c0225088021c086c2170844210083c20e083420c082c2080818203080820108001ff07f81fd07ec1fa07e41f807d81f407c81f107b81ed07b01eb07a01e5078c1e0 else (if page < 4 then 0xd343330cc83310c943030c083010c002fe0be82f90bd02f10b9c2e50b842e00b7c2db0b642d70b582d50b4c2d20b402cf0b382cd0b302cb0b282c90b202c70b182c40b042bf0af82bc0aec2b60ad42b10ac02ad0ab02ab0aa82a90aa02a70a902a20a842a00a7c29d0a582950a50290 else 0x103040b102840910203fb0fe83f90fe03f70fd83f50fd03f20fc43f00f9c3dc0f5c3d00f3c3cd0f303cb0f283c90f203c70f183c20edc3b60ec83b10ec03ae0eb039d0e7039a0e643950e5038a0e243880e1c3860de43770dd836e0db036b0da83690da03620d843600d783520d4434e))) else (if page < 7 then (if page < 6 then 0x13ac4ea13a04e713904e213044bf12f84bd12ec4ba12e44b512cc4b212a84a712984a0126c496124848e122c488120c47d11f047b11e847911e047411c846a1188461117c451114044e113444c112c44a1124448111043910e043610d443310c842f10b042b107c41e107041b105c416 else 0x169c5a5168059e1654590163c585160c582160458015fc57e15f457c15e057615a85671594564158c560157c55e157454e153454c1518541150053f14f853d14f053b14e853914e0537148c522148051f147451b1464518145c516144850e143450c142c50a1424508141c50514104ec) else (if page < 8 then 0x195c65619506531948651193864c19286491920646191064018fc63e18e863918cc63018b8628189c6251854614183460c182c60117fc5fe17f05fb17e85f817cc5f217bc5ed17a85e917785dd17645d817545d217445ce17345c817085bf16ec5b516d05b316c85b116b45ac16a85a9 else (if page < 9 then 0x1c2c70a1c247081c1c7051c106ff1bf86fd1bc06ef1bb86ed1ba46e81b986e01b546d41b306c01afc6bd1af06bb1ae86b91ae06b71ad46b21ac46a71a906a21a646961a546941a486911a3c6891a0c67c19d067319c866c19a06671994664198c662198465f197865c196c65a1964658 else 0x1f207c61f147c31ef07bb1ee87b91e787971e587951e507911e3c78e1e3078b1e287891e207821dcc76e1da87691da07661d8075f1d547541d3c74e1d307441d0c73e1ce07321cbc72d1ca87291ca07271c907221c847201c7c71e1c7471c1c6c7191c607171c587141c4c7121c4470c)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x22b08ab22a88a922a089c2268899226089722448832208857215884620d082b20a08272098825209082220848202068814204c810201c80220047ff1ff47f91fe07f71fd87f51fd07f31fc87f11fbc7ee1fb07eb1f907dc1f6c7da1f647d81f5c7d61f4c7d21f447d01f3c7ce1f307ca else 0x27849de27749dc276c9d727589d527509b926d89b026a89a92668994262097c25ec97525cc97225c497025b896c25a896625909582550953254094f253494024f892f24b892d24b092b24a891824488fa23c48f023bc8ee23b48ea23908e323888da235c8d423388cd232c8bc22ec8ad) else (if page < 13 then 0x29b8a6d29b0a6b29a8a6929a0a672998a64298ca622984a60297ca5e2970a5b2968a592960a542944a50293ca4e2930a4b2928a462914a432908a4128fca3d28f0a3b28e4a3828dca3628d4a3428c4a3028bca2e28a4a28289ca1a2848a10283ca0e2830a072818a0228009f027b49e2 else (if page < 14 then 0x2cbcb2c2ca8b292ca0b252c90b222c84b202c74b1b2c54b132c3cb0e2c2cb0a2c24b042c0caff2bf8afd2bdcaf22bc4ace2b34acc2b14ac42b0cabd2af0abb2a3ca8e2a34a8c2a2ca8a2a24a872a18a852a10a832a08a8029fca7e29f4a7c29e4a7729d8a7529d0a7329c8a7129c0a6f else 0x36acda7368cda23684d7335c8d6f35b4d6c35acd68359cd653590d633580d5e3564d58355cd54354cd52353cd4e3534d493520d473510d433508d3e34e8d3934e0d153450d1333f8cfd33e4cf833d8cf533c4cef33acce93394ce4336ccda3364cd532b4cac32acca53290ca32cc4b30))) else (if page < 18 then (if page < 16 then 0x3d84f5d3d70f5b3d60f573d58f533d48f513cf4f3c3cecf383cdcf363ca4f243c7cf1a3c54f083c1cf033c04f003bf0efb3be4ef83bc8eee3bb4eec3ba0ee73b70edb3b68ed63770ddb3768dd73754dd4374cdd0373cdcd3730dcb3720dc63700dbd36f0dbb36dcdb636c8db136b4dac else (if page < 17 then 0x409d026408d021408101c4065018405d01440490044000ffe3ff4ff93fe0ff63fd4ff43fc4fef3facfea3fa4fd83f5cfd33f48fd03f3cfcb3f24fc53f0cfbf3ef8fb23eb8fac3eacfa73e8cf9d3e60f963e44f903dfcf7e3df4f7a3de0f773dd8f733dc8f703dbcf6e3dacf693d8cf62 else 0x46e51b746a51a7466d199463518b45fd17d45c116e458d160456115144d5128446d10f44190ff43d50ee439d0e643890cf43350c6430d0c142e90b342b90ad42a90a9429d0a5428508741f907d41cd07241c506a41a506541910634181058415d056413d04e4135044410d04240fd028)) else (if page < 19 then 0x4fcd3f24fb93eb4f8d3e24f8536a4d913564d2133a4cc132e4c893204c6130a4bf52ef4ba92e94b752d84b592c84b192b94ad92b34a9d2a44a6928d4a2128749f127649d1266498d258494d2524919243490923a48e52244885219484520148011f647c11ee47851df474d1d1471d1c5 else (if page < 20 then 0x518945f517145b516945951614565155454514d451514144f513944d513144b5129449511d445511144250d943350c943150c142f50b942d50b142b50a942950a14275095424508d4225085420507d41e507541850514135049411504140f5031407501140350093fe4ff53f74fd93f4 else 0x539d4e453854dd53694d8535d4d653554d353414cd53314cb53294c953054bf52ed4ba52e54b752954a4528d4a2528149f527949d527149b5269498525d4965255494524d4925245490523d48e52294895221487521548151e947951e147751d947551d146f51b946d51b14685199465))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then 0x58115fb57d15f257c55ee57ad5e857855d957555cd57255bd56c55b056a55a2568159d566158e562d588560157b55e957755d956c55a156655915625581556555154c55255475519545551154254ed53754c552c54a5521547951c546150b541550254014fe53f54fc53ed4f353c54ee else 0x5bfd6fe5be96f95bdd6f65bd16ee5ba56e55b916e35b716da5b596d15b216c55b096b85ab96aa5a896955a4d68f5a3168a5a256865a1167e59e567559d166c5995663598965f595964358f163858dd63458cd63258c563058bd62e58b562b58a56275895623587d61d586d615582d60a) else (if page < 24 then 0x600d8005fdd7ef5fb97ed5fa97e95fa17e65f917e05f517d35f3d7cc5ef97bd5eed7b25ec57ac5ea17a55e917a25e717975e457855e117815e0177f5dd976a5da17655d8175f5d7975b5d657585d5d7565d4d7525d357405ced7345ccd72e5c9d7245c8d7205c7d7185c4570f5c0d702 else (if page < 25 then 0x6431908641590163fd8fb63c58eb63798da635d8d562fd8bd62ed8b862d58b462c98b162b98ad62998a5627589862518876219884620d88061f587661d187361ad86a61a5861618185f617185a615d8556151853612584660fd83e60f583a60e583460c582960a1825608581c604d80c else 0x6845a106839a0d6831a0b6829a096821a0067d59f467a59e567899e167819df676d9d967399cd67299c766fd9be66f59bc66d59b466b99ad66999a366719956651992664198e65dd96c65919636571951654194b6521944650993964c592964a192764999256491922647d91e646d91a))) else (if page < 28 then (if page < 27 then 0x6c4db0f6c35b0a6c21b066c05b006bfdafc6be9af96bddaf06b9dae66b85ae06b7dade6b75adb6b55ad46b49ad06b15abb6ad5ab06ab5aaa6aa5aa46a8daa26a85a9f6a6da9a6a61a976a49a8e6a2da896a0da70696da556935a496911a3c68e5a3868d1a2e6889a1f686da1a6859a12 else 0x6f6dbda6f65bd86f55bcf6f01bbe6ee5bb66ecdbac6ea9ba86e99ba56e8dba26e6db996e55b8f6e39b8b6e15b806de5b786dd5b6d6dadb6a6da1b676d99b626d75b5c6d6db5a6d65b576d59b536d39b4c6d2db476d19b426cfdb3e6ce5b356cd1b336cc5b2f6c99b256c79b1a6c55b14) else (if page < 29 then 0x721dc827205c7f71f9c7a71e5c7071b9c6b71a5c687189c617171c5b7165c587155c547145c4f712dc4a7121c477119c45710dc4270f9c3d70edc3a70e5c2a70a5c267095c247089c1b7059c157049c0d7011c037009c006fe9bf86fddbf46fbdbeb6fa9be96f99be46f85bdf6f79bdd else (if page < 30 then 0x7511d4174f9d3d74e5d3874d5d3374c9d3174c1d2e74b1d2a7491d237489d1c746dd1a7465d157445d107439d0d7431d0b7429d0673fdcfa73e5cf873d5cf473b5cec738dcdd736dcd97361cd37335ccc7321cc77319cbf72f5cbc72e1cb672bdcae7291c9f7275c927245c8d722dc89 else 0x79ede7879d9e7479c9e6f79b5e6c7999e5f7979e49790de3c78e5e347899e237881e187859e107839e0a7819e027805dfc77e9df777d9df377c9de9779dde37771db676bddac76adda07665d97764dd8d7631d8a7625d867611d8175d9d5e7575d5c7559d51753dd4e7525d48751dd46)))) else (if page < 36 then (if page < 33 then (if page < 32 then 0x7f19fbe7ed5fb47e89fa17e79f9d7e3df807de5f5e7d75f5a7d5df567d55f537d45f507d31f4b7d29f457cf9f3b7cd9f1c7c65f127c05eff7bf9efa7bddef67bd5eef7b95ee47b8dee17b81edf7b45ec97b19ebd7ae5eb77ad5ea87a99e9e7a61e967a4de887a1de837a09e8179fde7e else 0x831a0c482fa0bb82ba0aa829e0a6829209e8276097825208f823608c822e08a821608081fe07e81f607c81ee07a81e207581d207181a6060816a055813204b8126046811603b80ea03880de0348066016804a00e8025ff37fc1fef7fb9fea7f89fe17f75fdc7f6dfd97f61fd77f31fcb) else (if page < 34 then 0x86d61b486be1ae86ae1aa86961a3866e1938646190863a18d8632188860e18085fe17d85e217185c216f85ba16c85a61658592163858a161857e15c850e14284ba12d848211f844210d840e10183fa0fd83f20fb83de0f483ce0eb83920e383860e0837e0d983620d5834e0d183260c8 else (if page < 35 then 0x8c7e31e8c623158c363098c223078c163048c0e2ff8bfa2fb8be62f38bb62e08b7e2dd8b562d48b322c58b122c38b062ad8a7e29e8a562938a3e28d8a262888a1e2868a0627a89ce26c899a264897a24888ee227889621a8866200877a1d387361c987221c587121bf86ee1ba86de1b6 else 0x90fe43b90ea43690c643090ba4259092423908a41f907241b9052410903e40d903240a901e4058ffa3fd8fea3f98fe23f58fd23f28f863d88f363cb8f223bb8e163838df636a8da23618d663568d523538d4a3518d3e34e8d2a3498d223478cf633b8cde3348caa3298ca23268c92321))) else (if page < 39 then (if page < 37 then 0x957e556954e550953e54d952e54194f653c94c252f94b6523948a517943a50c942e50a94064fd93ee4f393ca4f193964dd936e4cc932a4c6930a4b792b64a4928649f9272499925a495924a491922e48a921248091d647291b246b91aa4679186459914a451913e44a911a4449106440 else (if page < 38 then 0x9ada6b29ab66ab9a926a39a7a6969a526939a3a68c9a1a67c99ea67299ba66b99aa669998e662998665c996a659994a651993264a992664398fe63e98ee626988a620987e61d9872615985261397d25f197b65e897765d797465d096fa5bc96e65b896da5b596d25a2964a58195fe568 else 0xa0d2833a0be82da0b2827a066813a03e80ca02e805a012802a0068009ffe7fd9f667d89f5e7d59f4a7d19f427cf9f3a7cd9f327ca9f067c09e1677e9df27709dba7699da27679d9a7309c9e7239c3a7079c1a7059bfe6fd9bf26f69bd66eb9ba26dd9b6e6d69b566d49b2e6c79af66b9)) else (if page < 40 then 0xa60a97ea5e2975a5d296fa566955a552953a54a951a54294fa4da927a46e91aa45e908a40e900a3f68e9a39e8e1a37a8dca36e8d4a31e8b9a2de8b0a2aa8a4a28689fa26e898a25e896a20e87da1e2877a1c686fa1b686ca19e866a18e860a166851a14284ca12e840a0fa83da0ea839 else (if page < 41 then 0xaab2a9faa42a8faa1aa75a9c2a6da992a63a98aa60a972a5aa966a57a94ea52a93ea4ea936a4ca926a46a8fea36a8d6a32a876a0fa832a04a8069ffa7f69f8a7b69e1a77e9dca73e9c8a71e9c1a6ee9baa6ce9b2a6c69afa6ba9aca6a69a7a69a9a5a6929a3a68a99da66e994a62e987 else 0xae42b88ad76b2baca6b28ac9ab25ac8eb22ac86b20ac7eb1eac76b1cac6eb1aac62b17ac5ab15ac52b13ac4ab11ac42b0fac3ab0dac32b0bac2ab09ac22b07ac0eb01abfaafdabeeafaabe6af8abdeaf5abd2af1abbeaebaba2ae7ab92adfab7aadcab46accab02abdaaf2abbaae6ab8))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2688 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<11153 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2688) : refAt i<11153 := by
  by_cases he0_21 : i<1344
  · by_cases he0_10 : i<640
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
      · by_cases he5_7 : i<448
        · by_cases he5_6 : i<384
          · have h := inPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := inPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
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
    · by_cases he10_15 : i<960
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
          · by_cases he13_14 : i<896
            · have h := inPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := inPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
      · by_cases he15_18 : i<1152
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
  · by_cases he21_31 : i<1984
    · by_cases he21_26 : i<1664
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
          · by_cases he24_25 : i<1600
            · have h := inPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := inPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := inPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := inPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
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
    · by_cases he31_36 : i<2304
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
          · by_cases he34_35 : i<2240
            · have h := inPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := inPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6099, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2688) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6099, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 117456818195605765 208223332698335743 241017503973580838 137434897006135890) (.w4 371487877121905554 378270446425942378 140535777588220053 194995481745627554)) (.seq (.w4 373035989486605598 378205653650573438 65234005818288618 119702536009483818) (.w4 15977267622512230 182616660289585170 335317264513176642 345872821093473718))) (.seq (.seq (.w4 377670186031982594 176420057350089210 57356056622599450 171353087179694590) (.w4 371488044623270238 377954049349717182 377539791095376379 176283464620249250)) (.seq (.w4 156441102461899882 376695224498459686 285596203267992054 114776616535925218) (.w4 137441635823691367 373035989486604482 146580776586226115 10071043659730190)))) (.seq (.seq (.seq (.w4 20197008677208074 118721385332025678 136168135228596134 176285144007642242) (.w4 170227522283572402 115478611830838022 156441214138515810 106051502201312294)) (.seq (.w4 371488044739397214 120544383208499462 58203788439652858 193875848142593598) (.w4 260858113746468874 156433208132313066 306176156213122086 67627182873184566))) (.seq (.seq (.w4 369511655264161610 300659297813997930 324754943682745330 20200118373518638) (.w4 41455890061136966 374858911010068898 345873856010589470 152500594189347306)) (.seq (.w4 377954049169762810 170233376140758258 106047546628182366 371488044739397214) (.seq (.w4 377997204937189638 176283464800997377 181485765437761798 144232237018065314) (.w4 188096364027518141 143345493455733374 276625935033107866 238205953723662338)))))) (.seq (.seq (.seq (.seq (.w4 377396291926694830 170366331119534666 306176156178387694 373035289368661182) (.w4 371482139019913706 377434035997714850 246364536152856825 105632145995407846)) (.seq (.w4 17243466966173682 240309276700250986 260866703605828934 183878912449126378) (.w4 156434947598390386 57353762827080742 369517612592341502 245349335800285190))) (.seq (.seq (.w4 44411643320402390 119562979859959030 112669067585201166 57353763114126674) (.w4 145604453079261694 371482139019912826 369511655470868898 112664012483242471)) (.seq (.w4 342207637598444866 28921934297244986 106049299157290626 145596434534565470) (.w4 371482139019912826 369511655470868898 138843766601460199 116742363201085094)))) (.seq (.seq (.seq (.w4 330244139394211974 145314895159567374 57642556424390638 329822292146192738) (.w4 67627187445500422 135182801060433910 144197082687547882 183879144370153974)) (.seq (.w4 96058874308536682 371488044739397214 53386228017998086 105911241489714506) (.w4 377707917480236158 80435149027347605 194995331534490990 139544872761894518))) (.seq (.seq (.w4 377672612753906486 211615202084106 44545903998337026 267332626551604462) (.w4 119558873719573238 152358242084259330 118713684225490958 294071869081329586)) (.seq (.w4 181210900269699986 106050931052188706 237926067819449502 116612543349460250) (.seq (.w4 319837463819388634 375000576228796882 139587740986709098 287463967382773565) (.w4 38915137448517746 49328509041967358 182471717952888774 56517592778874806))))))) (.seq (.seq (.seq (.seq (.seq (.w4 114354588877129018 171493858852415850 377529448884014270 181485765441168258) (.w4 152394792302618942 330779774304462445 208223568790620578 152632999736445762)) (.seq (.w4 71568395214727630 57915235323283958 304347943252331886 260866703681070054) (.w4 171353422007309422 116604692205867358 371478973540803458 176285088115395178))) (.seq (.seq (.w4 119989985430806946 96619848760594675 119559685463417410 371487877252981778) (.w4 353641785433074082 352756410816209 372044208395325106 152359122360541162)) (.seq (.w4 139545791769414250 176283464829837730 373028202890859626 171353091289060382) (.w4 371488044623270238 140360222001277394 116744261402170982 377250039763769574)))) (.seq (.seq (.seq (.w4 133493701803050714 176280600086650802 181210900269698330 116612504742073070) (.w4 10214035745350530 29067825662853134 99152509210399070 324895504841771278)) (.seq (.w4 119564654689714182 377959499422966798 377293358823975174 50321153484981005) (.w4 268460948922898678 172619793136161074 120967318064137338 105911241706252782))) (.seq (.seq (.w4 119981240883284890 351845883914722 267333807667610862 119558873714599538) (.w4 22729956970792486 502492148859170 29070552825529822 184582595533938854)) (.seq (.w4 181351637663159430 57353762931675486 237928060980109822 116612543581195546) (.seq (.w4 47500406983598978 46796350949622346 61718819827385651 150945030165567926) (.w4 57916214566520114 502448943074142 260866703605828934 373030096798687210)))))) (.seq (.seq (.seq (.seq (.w4 319837476581741598 176280600086653410 181485765441162522 46841676036122942) (.w4 150945030389436225 17107054736638538 267332222783390170 46798837985512774)) (.seq (.w4 116612543584472242 225965559155598210 156441213896823698 369517719963243558) (.w4 38636063626134835 272401057286792206 46795595010612662 118013763642927594))) (.seq (.seq (.w4 181485765196851462 377962020804176290 373873751728171490 373027550062382814) (.w4 118015644797178206 57353762939800818 119565784337293822 120686058070285558)) (.seq (.w4 346116119276491666 136167726990296218 8799784860982042 119556507378712862) (.seq (.w4 176282476878693450 119982267315726698 306176156214957342 371482139019913706) (.w4 231587494054701318 353462204278708958 96617640985299446 267338377583855214))))) (.seq (.seq (.seq (.w4 104504068448914178 324761669423270054 176285225642167598 156434913417301274) (.w4 306176156214957094 376695164365646242 82976262153906678 71678016937329970)) (.seq (.w4 115766542253885046 346151886457605430 373872760745041142 176559368939841346) (.w4 377956063484253214 190211450790939890 306176156214953266 150803038491191714))) (.seq (.seq (.w4 377250439088122218 176281154017627502 371488096337994626 140245523698853699) (.w4 149111813720054562 357826247437516814 120967532809625578 181347720897305506)) (.seq (.w4 156434947781628682 353604226004227110 118015644855505210 319827370541263210) (.seq (.w4 375004381477538758 353649400465664318 263397276853538509 246362740856523254) (.w4 119559685678107382 215720978 0 0))))))))
def a0 : List (Nat × Nat) := [(2672,39880389721116969576524824210751864861),(1024,864786797510000685),(2685,94566322012205),(2683,675183359189591729709066817728223929663548),(2675,2118745039536302693412753792030458294799941637),(2272,864787347265814573),(2680,788224497085276205),(332,1080960129379598381),(1734,788224499299909677),(2512,788224498830147629),(1645,13693877017110469112713818803457966251823843229543876771168185830636625925)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 353606562513363981 377248265840431294 181351637720834946 57353762931675486) (.w4 237928060980109822 319872661138378010 49613613220174661 182610513991902222)) (.seq (.w4 56506731053394362 37235642162283834 369509877171165462 375000576228796778) (.w4 377962020565100862 175580261504492418 72280114378381246 130677496046226362))) (.seq (.seq (.w4 102394041433130606 323350295823188218 119560883730186250 260865909298889802) (.w4 176560563054649322 104080601930208362 120691740019461062 135185253269580278)) (.seq (.w4 376695409180223098 375006374457971038 246405918395405202 218499398157927953) (.w4 112101066854178286 176280187769916782 156434947777039642 306176156214957094)))) (.seq (.seq (.seq (.w4 44824905185306886 353529536382462 44965646893909238 51204598066781614) (.w4 209770946716569565 12888052365335026 116744304497856362 52857851248444846)) (.seq (.w4 181351637720826682 237926067819448170 319830342593875226 346567201304284498) (.w4 41036473504567646 353491192841338 44402679765861622 118721982176107950))) (.seq (.seq (.w4 371488044798384986 138846884879434555 329681129166547270 308569767223036074) (.w4 89722453103546358 98730365349725814 118721982367337798 346577586450668378)) (.seq (.w4 184864079155369098 74807513566882154 375004381477537918 144197052644141374) (.seq (.w4 246403053419832194 4159222737872513 293930246722093506 19359129260199026) (.w4 246370252778052514 377960285425703190 118013763654068690 181345783863650566)))))) (.seq (.seq (.seq (.seq (.w4 181485765250061062 6661343224474018 30751916788090046 74942993989832850) (.w4 115760778431242794 193595747634712274 286333982752973966 216248783871738662)) (.seq (.w4 156434917523401066 306176156175504422 352150843762950 38350967730930762) (.w4 38773193120753346 375002998795476970 242987346571667774 373030092460337602))) (.seq (.seq (.w4 375004381477537554 321068875028572478 294496044203182454 377109156253341918) (.w4 109144033251887642 77768739038103134 371307515513603978 133499860832420410)) (.seq (.w4 239891655604377822 181485765249934218 229618742186415214 155313162154871694) (.w4 38773193120753346 373030092683157482 85078936353442294 119566364140964538)))) (.seq (.seq (.seq (.w4 369517612592340214 13168269085018483 349101936289841730 38773193078539658) (.w4 369511655391173878 181485765248887146 349146020063422882 125751821423813233)) (.seq (.w4 373030092558632666 306176156194899730 77909695394425250 57915965737739278) (.w4 85122272822102774 134622956041473561 199357171361450014 85079537650832926))) (.seq (.seq (.w4 57352470324908946 352915666051582 324755403203609846 247392657072007430) (.w4 366414021927964373 94226950678320810 129693682237645986 358958512568602330)) (.seq (.w4 176275446106096198 77901758535898226 98729115563526414 324895509137000546) (.seq (.w4 15130643650642918 119564654689583106 375005962316227598 373036049777102126) (.w4 194573140512122767 28369476730031826 170233376140765118 57352470146519390))))))) (.seq (.seq (.seq (.seq (.seq (.w4 47217949532561918 119564654689845258 369516929453859854 358504492882143650) (.w4 371487877121772906 358575431490415010 137715788071243597 373036049616144754)) (.seq (.w4 324895504841771510 67631781968849158 129693622175999134 176284645926047450) (.w4 324895504841771510 44965646891428022 359095290036952494 119567880337565806))) (.seq (.seq (.w4 369516929453859854 156433277038176190 358575272872711206 176280750410109129) (.w4 204115416618182918 124064616567998150 324754131991729042 98729115536271678)) (.seq (.w4 89267273860326418 369517148449350806 329965476715669822 133775069465218714) (.w4 273669782173722510 117727864669144002 42996619260798654 29354707858948438)))) (.seq (.seq (.seq (.w4 20488263506267406 357976914912805918 181351637666567058 181485765250061062) (.w4 41028613653998034 98729115543865510 35115341237134354 39758523038105610)) (.seq (.w4 70830495039506 324755403203609838 375006314484534574 37231432218683710) (.w4 357969304196546934 267332222783389822 349102962972757318 376695331869370630))) (.seq (.seq (.w4 133496923094034115 176282416830156266 57352470146389022 118019768136704510) (.w4 156430622741571846 375006533548708902 34411121329479603 12035286779367318)) (.seq (.w4 137436241308879146 133496923021973022 369374250864152042 349101068929663818) (.seq (.w4 373028202656633746 57352470146519390 369517612592341502 349138082968702230) (.w4 85079537941548861 57352470324908946 369517612592341502 100989186386536130)))))) (.seq (.seq (.seq (.seq (.w4 133352483340617754 184723586487358354 155700887400294662 140671069131183586) (.w4 184582595639578938 306176156211161450 376695164365646242 128987886236377979)) (.seq (.w4 287318458055726290 193591078951396218 184160636526728330 306176156175509866) (.w4 61716947368356258 288163844184713534 12177420140219878 267049631401970906))) (.seq (.seq (.w4 184723586480153734 306176156211161450 15983478234752914 184160391709139846) (.w4 20486068436664754 57915660525048866 98869861608917750 156437765038744594)) (.seq (.w4 376684753364915238 224089733255604642 267052534620558198 137856327963708326) (.seq (.w4 85076277828456266 373030345899578506 349108683620157202 15983478234752914) (.w4 176560412728304518 20485033460831346 324895504841771902 181485765335911726))))) (.seq (.seq (.seq (.w4 375006533229160766 115765514562283782 372186371853717394 373030092388242974) (.w4 369515619431679762 211434802850258 371482139019911138 199252627803935778)) (.seq (.w4 34695491018100145 109004717410159158 100278860227089958 199217735257361910) (.w4 109145034270774162 371488044739397214 199260594728806662 115759103443144305))) (.seq (.seq (.w4 103236297276069262 133913582345718694 42016219913588442 115626839681466606) (.w4 10768185334630770 119697240380604578 287184618438730770 116320021715033118)) (.seq (.w4 319974726416148370 373030333014938514 156434951883133986 306176156175504422) (.seq (.w4 349110616648001954 267303722804642598 324751756638749934 205972876977314622) (.w4 360221795826603426 371093397435911890 0 0))))))))
def a1 : List (Nat × Nat) := [(2676,11543248941),(2028,8855211843242479280173),(2480,1080960129379868717),(2337,9736096403599607239969848330256400),(1873,594264115707829141814219481104),(2636,889373714897681228052641713383946162613843642149452795767564487239390799610380293)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 263676424275693869 156441102281933606 57353638267917350 369517612592341502) (.w4 373138314022169042 125189829265917962 176281119483561842 371100956577704198)) (.seq (.w4 176277430395801405 340482247468853510 155166673676469818 73124517952556626) (.w4 77759517588786394 150802737956719130 372186363242811702 156441102281934534))) (.seq (.seq (.w4 306176156175504422 20488581338311074 194432668238195154 355608311179146) (.w4 267341190716392258 349243700461112646 259453332911882722 31878752696207966)) (.seq (.w4 77761300220806478 100278237456705918 199358472745717190 373030092677909298) (.w4 181485765259236382 306176156217837330 116612285885000098 296290676128678470)))) (.seq (.seq (.seq (.w4 77760325224965278 131945464939227446 286340773140696334 176420057487319946) (.w4 171353422190422278 376695331692417374 371733146772637382 131099833061680286)) (.seq (.w4 29346504486620890 98737679679030086 324761669423270054 369511655436389678) (.w4 181485765259241834 116612504928332194 118715720304862543 181341153857447318))) (.seq (.seq (.w4 176283958520223267 376687446149114218 375006374457971038 56094533425277190) (.w4 355930398328354 38774357203025934 184019645738853258 171353422190416790)) (.seq (.w4 57353638377623902 369517612592341502 270430946472208850 277608228460364758) (.seq (.w4 31878752707483098 183879144318502222 133360265715715350 101686363816536426) (.w4 35123918368605806 51018703181252130 119564654689976334 371488044798387214)))))) (.seq (.seq (.seq (.seq (.w4 104926233903662415 131098428669102702 29346255339194466 98878417167386230) (.w4 324761669423270646 329829709356926122 133781236988577478 199358678911356290)) (.seq (.w4 184160382978558770 156435252719724806 376695224498459686 115762490919980274) (.w4 29490587883998454 372190198717025582 154751981791284550 373030092577901362))) (.seq (.seq (.w4 170367924585960478 63689251986805510 371488044739397214 349102898596620550) (.w4 94226950640934215 375004381477538146 77909695394425094 25553587895118142)) (.seq (.w4 101828325345660270 129411180960749478 67070881671745850 373030350202278802) (.w4 117876990252354386 12737101433743042 71567501794813330 356427604283819630)))) (.seq (.seq (.seq (.w4 245376951264939194 119564654689583106 369515013898445838 211237387570366) (.w4 181485765116764130 181351749471371842 272584667339762082 137293626904485885)) (.seq (.w4 184582595678375754 57353638556013698 11755113213403646 77857351607698) (.w4 324755403203609838 20347843770649902 181485765116763462 272584774863366462))) (.seq (.seq (.w4 277608653687295709 245386688206016206 119564654689583106 118715604049273870) (.w4 176274569867634066 20347221081139462 156441214032486670 272584667487605798)) (.seq (.w4 286339360065267689 156438804329209078 374155214111216678 374197181319680914) (.seq (.w4 100279933859204661 373035989486610798 373211971374876378 373170061108906473) (.w4 310262035926559114 373030092389812082 297739500370462638 338544923848935590))))))) (.seq (.seq (.seq (.seq (.seq (.w4 333900079925366002 37373742575195202 81560877216629314 324895504841771510) (.w4 353091446046970 324755403203609846 183882473140456750 263680001806897502)) (.seq (.w4 375006314510231234 64395944721099070 12737883136265754 338554218075983066) (.w4 118721982367337798 183878908255741930 156435252719724806 116612346017813542))) (.seq (.seq (.w4 376691934223214274 11760519213194818 324761235630788418 37370525814033734) (.w4 181351637900792722 371488044623270238 263672305381608690 89263893630757330)) (.seq (.w4 338545795727297014 324761669423270646 129693218387331690 293088192776579050) (.w4 37369877057703642 263672305333771842 373035989493683090 375000576228791330)))) (.seq (.seq (.seq (.w4 349102898596620606 137432204277882183 356848858987041090 133500865862772114) (.w4 4433752989569326 57914840176984074 119559509599919534 502492148859170)) (.seq (.w4 176282678751333678 156435252719717658 306176156175504422 349110616648001954) (.w4 372649180518351690 286334068744201229 369507712362552638 375000576228791330))) (.seq (.seq (.w4 47123369734515006 338547651155010573 137405305793355722 125338091602913594) (.w4 338547590932791874 29636612268560686 373030092657466694 57352470146519390)) (.seq (.w4 369517612592341502 335141798994848210 284080306137006962 119702536145010698) (.seq (.w4 286338462421159158 324761527688568810 184582595541543386 181351637728170906) (.w4 306176156214956810 369376191966685446 28369940638798174 336406452355803602)))))) (.seq (.seq (.seq (.seq (.w4 300267993980699802 140670545126035786 120971918077660894 194999029316388386) (.w4 38636093584900106 176282476878699842 106051235981764970 374584320764087634)) (.seq (.w4 349101876223872218 375004381477537554 173646213089143046 342494588779695833) (.w4 156441102281936174 306176156214957094 376695164365646242 284124458548275606))) (.seq (.seq (.w4 284087358374875973 371488044623270238 125581694801085222 369511655240043646) (.w4 200625358220011882 193587948115791578 119703184685083030 286338462493901378)) (.seq (.w4 156435248424752018 57353762821968934 369517612592341502 376684753344073042) (.seq (.w4 31035499451621258 155875893231688514 20346761303100914 77857128383034) (.w4 57914831596358278 104500598272364854 324896140515551706 284087547445322766))))) (.seq (.seq (.seq (.w4 181485765437756306 306176156214953746 117878923280198050 117456087810641138) (.w4 122485470057268006 83108010408093066 40327958702263542 373030092676335178)) (.seq (.w4 57353762922369798 52850588445647358 494232671290346 181485765259238926) (.w4 349102529229423398 44402679765860782 267332218488291738 294074605025824070))) (.seq (.seq (.w4 371488044798386058 123638830767441311 112810221691932142 176277524652565782) (.w4 55381814539790698 156435252624424974 20056636157793318 212446930547573314)) (.seq (.w4 57353763087781110 294074605025829374 369517719963246474 117737103202092583) (.seq (.w4 245527876648111822 55382063884998014 63695097455774966 117876990252354502) (.w4 77901784066624754 346295244067113882 181348515115893026 9536294))))))))
def a2 : List (Nat × Nat) := [(2636,8113397172464095067852927018680336),(1416,4076959944507377452545179868438533),(2387,29080351368527983200308282180218757150),(339,296754805521382654999947605270168804253724),(334,774687862968238125),(2405,497675774291530783450548510725),(2480,131953140793389),(1873,63475788847720097965995173395713974277),(1233,77682376015581761545961488),(2018,788224501111808045),(359,788224499299868717),(72,22399335047335295112396844842767168606222093445350247518019589)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 181485765099858385 98729115548584206 284087594689963026 50606403849627966) (.w4 366597159350731043 140255797139935133 310963172386868634 245097989038609830)) (.seq (.w4 45388280275861794 211615202083246 44404036933582850 35258389656700150) (.w4 270712181656855566 176274569865535654 156435252719717658 306176156214957094))) (.seq (.seq (.w4 376695164365646242 284124458395438322 330247515176248801 130119240512769750) (.w4 293230420435996326 184019645578807310 181205153573573758 306176156215741382)) (.seq (.w4 323347499843783638 70585676005386 38491709512942658 119566407105454058) (.w4 181485765259241582 284082178973051346 375006374633082194 293265274296150422)))) (.seq (.seq (.seq (.w4 133915678034831033 156441102461899666 493107693556774 38632451342402638) (.w4 229378365933428714 181485765142718137 38773193090345426 287457498934609442)) (.seq (.w4 230847984560056638 118856126919155766 225679561480672714 175153145213296782) (.w4 374578733166038234 183879144370144966 20058727839763634 106053237388280286))) (.seq (.seq (.w4 306176156213120246 102388290252245782 38632451300336614 119566407105454058) (.w4 181485765259241582 284082178973051346 371487877275651410 338969952902424994)) (.seq (.w4 108722155852081610 125751319122092586 293230390362181018 102389716140624374) (.seq (.w4 324761622297382190 373030092671487302 104080911144784930 375004381477538758) (.w4 119982267547461950 20058655030585026 251260551075267138 104642409292170110)))))) (.seq (.seq (.seq (.seq (.w4 640858564398414 171355853059329350 104080911144784650 193587947896114118) (.w4 299000807766558482 306176156134870642 375006374562048134 374584209178438098)) (.seq (.w4 376448873579226818 119562988312403261 181351740746441742 57353762931675486) (.w4 369517612592341502 376684401096206018 41448150479841739 55243121441574390))) (.seq (.seq (.w4 38636089128590190 171493858951372022 106048873773076830 123646832137276662) (.w4 57351138651742514 349110676780818942 20347951222297490 263363975073573330)) (.seq (.w4 324755403244244298 376406151648447790 176274316213551682 181485765259241834) (.w4 375004381477538758 349110835689498942 93808533914886026 175017145217784574)))) (.seq (.seq (.seq (.w4 194151447675474802 176275566382221626 358397357851608850 29628829853886826) (.w4 376689426089059734 57916214802320686 308570592094915422 119982267467901386)) (.seq (.w4 369517612592342722 108722572463872767 125611994487925138 338544932676768658) (.w4 118723567076708702 119566407057742590 116609678844437058 371488044779375954))) (.seq (.seq (.w4 13165974560286982 89731116374202743 125618076139849326 229335523603972938) (.w4 287457503229706370 308570592096226606 376413066384444658 181485765248887250)) (.seq (.w4 373036049653377442 369511655349886858 4581388141137282 118720843934531598) (.seq (.w4 358397430923994126 369509877171169738 156434913417304066 376695224498459686) (.w4 284089274023349490 126600661605067211 130115766017138994 184582595770257102))))))) (.seq (.seq (.seq (.seq (.seq (.w4 156434917712271362 306176156175504422 376413908430432674 349110771266815686) (.w4 299001356685642970 272405515733503902 119841164988457006 77908568637642)) (.seq (.w4 38633611043471370 114354589002964214 156435252541073770 349102576220181542) (.w4 16818742241861514 63689621316118994 369517719902422622 263363871989763318))) (.seq (.seq (.w4 324755403152756042 156435252642254126 306176156214957094 349110616648001954) (.w4 289895537135525770 377113111853338097 284082406331321554 376406233290837494)) (.seq (.w4 353091459157330 247067107059369034 104078609139567942 289852596323428034) (.w4 20337179447595922 375004381477546450 334079176002971966 59324577391519589)))) (.seq (.seq (.seq (.w4 334044141781459022 96618109036201798 102811185597056622 67915706048908126) (.w4 184022227044601158 170227522042663830 60593027242988294 376406233078500238)) (.seq (.w4 124062469063385642 122521108386488202 375004381477536314 369511655448586558) (.w4 289860352766716266 310963133636053227 80294360214080838 16818750751182234))) (.seq (.seq (.w4 181351637720826426 57353762931675486 369517612592341502 16861983947172306) (.w4 126596916586947977 133352302896163126 374575361616192846 63689247893558162)) (.seq (.w4 199366139430504030 181485765405639498 45669789578766802 70585676136462) (.seq (.w4 324755377452549186 284079133781200198 369516929455033586 125442542154099006) (.w4 125759814585091634 206816790880521614 173603525259503922 184723586480147942)))))) (.seq (.seq (.seq (.seq (.w4 109145033982683498 117597658696058462 156440049878106954 493107693556774) (.w4 38632451342402638 119566407105454058 116609678509548098 371487877275651410)) (.seq (.w4 374261465137752482 310682736591308962 67495009641367258 374337811392178494) (.w4 374295540199001929 173608649254833370 170233376177984402 376411756361091922))) (.seq (.seq (.w4 181485765405639498 38773193078548946 119566407105454058 116609678509548098) (.w4 371487877275651410 115767958481119650 121671628289284490 492721108620102)) (.seq (.w4 102254557814522958 29635152236973358 199364069286415686 119987378564956638) (.w4 369511655232054978 156434913417304066 376695224498459686 20477890954045123)))) (.seq (.seq (.seq (.w4 376695271737987986 358962415525930690 17107093384660566 44685507615326210) (.w4 324752821790645678 286339184050241542 181341119447640322 57352470146519390)) (.seq (.w4 20488242015052286 376695331870812478 358783755948854554 67486952246545774) (.w4 150944012437494522 339392887867248338 119560084803623294 260866703836382290))) (.seq (.seq (.w4 176420057487319018 181485765249930270 57353857348863762 20488242015052286) (.w4 376695331870812478 339432350226255130 277756829977087513 117730476058551206)) (.seq (.w4 90996318964353510 284223560485905566 347134781075164394 156441102281942422) (.seq (.w4 35125498889049126 267332222783390182 306176156175506170 371478432661580194) (.w4 135885638088040151 373454096092827162 135610635358898042 307058217971556886))))))))
def a3 : List (Nat × Nat) := [(772,76773135797500793709764639),(1629,673468700737250848313918455816),(2480,11745460269),(145,131952938459181),(2028,1080958475078950957),(2411,72541895509929228768067629),(1973,4929055447645829070175522740577159961599410221),(2181,59685497411066692825895359832805711788553519152459966090740377282803009851810403886407710)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 373030092618272577 352915410192302 330383085966656758 306176156175506170) (.w4 183877164572027298 277746328879436694 89723170390477166 119566411381802606)) (.seq (.w4 369516633101116430 307065510718283698 67352360838047421 142922546685486238) (.w4 347700162062520310 176275445808829774 171493859031059738 41035631690977630))) (.seq (.seq (.w4 502496233195118 35115341237126394 39758523038105610 119564654690107410) (.w4 375006314269975566 172661209331083582 220187741169586321 116321589615335958)) (.seq (.w4 147281873935082654 145316196496904386 29353135804453674 242985105707699470) (.w4 181485765437756306 306176156180612882 285486620371659218 84938087195937270)))) (.seq (.seq (.seq (.w4 10917070371751550 119564654689845258 369516633101116430 45220395671824802) (.w4 64813159005628570 193591353870322014 184864302437302642 57353105691972642)) (.seq (.w4 101686471136322046 324895504841770994 44402679765861350 49751833902257414) (.w4 131943459106521098 347695922850897842 171493858807973462 44965647025901918))) (.seq (.seq (.w4 118721982176107950 358398371735604866 118019879815152198 373035989486608086) (.w4 230184890664593726 170227526243259726 117873185003606794 48067631204992222)) (.seq (.w4 133490639754038914 118019768130543318 49762197632652178 119564654689845258) (.seq (.w4 369516633101116430 197495660832827810 29350348481563250 129691659427581198) (.w4 329828584288750922 133782134609086038 277749421270699686 89720159564531078)))))) (.seq (.seq (.seq (.seq (.w4 267332626551604478 324761669423270646 171353271835233582 100421736447546122) (.w4 306176156222032926 358391650111786262 375006421879554630 285497271675333074)) (.seq (.w4 242991947459896751 47087021523017690 176284061506274890 57352470146519390) (.w4 371477225765413374 118019879815162218 125724120126662918 78050445745530834))) (.seq (.seq (.w4 38922688111518734 285919157613563278 124063929358026618 181345633245538274) (.w4 358398667932242270 375006421879554630 285497271675333074 277186307244533166)) (.seq (.w4 373035989486604322 371488044623270238 286938912023194066 359236152070055889) (.w4 358396726754090970 371487877060432786 20488800384919914 73679135586557875)))) (.seq (.seq (.seq (.w4 356422119654232110 70890811234942 267332222824415242 286334043166281030) (.w4 184723586480145190 101969848819460458 371488044739397214 20487958572902662)) (.seq (.w4 364866325112659890 373030092467540010 375004381477537710 286939208394942782) (.w4 137293622855929629 373036049796109202 205975402500368355 101688446780115746))) (.seq (.seq (.w4 199540489139717742 373450861699078789 116885072095940750 329821080857938406) (.w4 176279792421635962 156434917712271362 376686999351268390 306176156175506170)) (.seq (.w4 324763091002010018 84938087195937270 369516190701127294 129270091093017915) (.seq (.w4 369511912985662602 11477395268282730 147423414893453199 129278328963797318) (.w4 243831274462584718 73681982960110822 116323075370062134 14426874877389038))))))) (.seq (.seq (.seq (.seq (.seq (.w4 351850196042202 96617649449535302 324896140535340462 38922688111518734) (.w4 48069662671962322 114354825122619326 170368264066897922 84514899888378206)) (.seq (.w4 20487958572895510 63691129076383830 371485944268654510 339397208808958214) (.w4 364866660042383282 339396263711543490 57352637828633490 369517612592341502))) (.seq (.seq (.w4 118862211989348274 145733916260376574 356422119640340450 245383093274088698) (.w4 10063239386957118 44685507615326210 118721982176107950 184582595450970058)) (.seq (.w4 181485765437756546 375004381477538642 349110835689498942 285880306678432326) (.w4 339248903360675858 373035989486608362 375000576228791330 225014713525283134)))) (.seq (.seq (.seq (.w4 369511655309119105 375000576228796778 199400490644613438 197395672683324325) (.w4 64815658652207730 227365348887040886 115756955909301106 67626220998165318)) (.seq (.w4 137293489444824222 183879161550016702 156434952072008818 57353105691972646) (.w4 349110835455140350 101685994368737202 98729115558676466 324895513432230254))) (.seq (.seq (.w4 267332222783390182 224972498243358022 199356119332628742 374995662956599934) (.w4 31738015219227267 198098011537345890 369511895806055314 131490938436790590)) (.seq (.w4 56091059824432534 131951434941268870 201469303053288258 105348948665111534) (.seq (.w4 100984493145001190 277614438992776502 72974245465888830 183879161550017674) (.w4 170233376086496370 63689251986805486 306176156211153250 285496649145978134)))))) (.seq (.seq (.seq (.seq (.w4 89723166095248574 98729115558677374 17100964192527378 267332222783391266) (.w4 224972498243358022 199356119332628742 374995662956599934 314762251334097215)) (.seq (.w4 127019214811766850 329821836582657746 227365370377216050 183879144370150018) (.w4 181485765250066794 101966348334729006 371488044739397214 238626495593523666))) (.seq (.seq (.w4 98729115555013646 324895517762717510 20487662078856494 290556407181322502) (.w4 176277279990032114 170374113666339950 66781911931097438 65524796594521694)) (.seq (.w4 7398633163000506 119564654690107410 371488044798387214 117586881534856406) (.w4 215686637154143886 93664318334379406 256498086404758290 116048124529549378)))) (.seq (.seq (.seq (.w4 133352796856845646 31604519034235118 176280990902452310 181345783863643314) (.w4 181485765249143530 89728861492816338 643233721550446 16677699477767422)) (.seq (.w4 23573991050117130 22730459431634330 211546508427278 324755403203609842) (.w4 371487877160045870 339395735471588694 54367142712246854 118998303193367430))) (.seq (.seq (.w4 115765056263621454 322790279350527386 48069138829741786 44402688313591330) (.w4 324755403203609846 184019645680651566 171500013543822462 57353638377623902)) (.seq (.w4 369517612592341502 238626495593523666 324723857512670638 339258309327916358) (.seq (.w4 238627698042798918 373035989486609838 371488044623270238 147256955598219730) (.w4 23858945083905558 192748664096228002 368662965452218590 343379278))))))))
def a4 : List (Nat × Nat) := [(2028,131952938852397),(2038,425898829202704969270420684845),(2552,8356778655836365190987952161243166),(1417,9736183075422801244963205073215582),(334,3122448729774563110077880162652499161874014239),(2019,84627205697468648084635656),(1598,6346382585026402713645),(1416,6346382554787014361133),(2411,1080958478300708909),(2619,8429305954182550699944076640477520708963831219196767301073111459279659419145967770429953449046963331622692156757988595531781)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 42015502884086897 137436176778462082 184584631294953518 114354829424661402) (.w4 66781881855973378 117876990252353890 36662684809756878 16687307394188918)) (.seq (.w4 154742223508931230 37932255767500486 285491529461596166 273950127690026314) (.w4 349103774743728450 352365827265426 324755403203609846 20478208912985390))) (.seq (.seq (.w4 181485765406435590 373036208711739810 288163540288183879 155452877688213202) (.w4 287601492151969458 267332222783390182 286334043166281030 176284061591077706)) (.seq (.w4 373030350202279022 101969848819454730 371488044739397214 20487958572902662) (.w4 293512156523503538 122938639414788218 15696677390454814 28368368843694030)))) (.seq (.seq (.seq (.w4 170227526578541458 57353638377623902 369517612592341502 285486620371659218) (.w4 238208388075595182 310684939880435242 100276356079751134 145603263381315722)) (.seq (.w4 183878908117978534 181485765437754650 375004381477537710 349110835689498942) (.w4 115485466775061062 307726256257213318 84798110190474906 58197689546901990))) (.seq (.seq (.w4 98730365646997102 90996697161337002 125611831469213562 38924904471793094) (.w4 285917100324225158 216248530602500234 156434913238788458 349109697257477158)) (.seq (.w4 84524357347115590 371488044739397214 29348260010109190 129137239243430202) (.seq (.w4 333908656879108542 359940320793660742 155307643212598050 183878908061224994) (.w4 181485765437754650 375004381477537710 349110835689498942 115485466775061062)))))) (.seq (.seq (.seq (.seq (.w4 89022940643756379 94086092724840774 137430546136245398 359946453858193730) (.w4 154744418251777714 287603927389638122 71567604841775590 57915261058746870)) (.seq (.w4 119559509369626030 286334043166286866 183878908061221706 170233376320720154) (.w4 375000576228791022 20487958572902718 359762776536063922 277607777537033786))) (.seq (.seq (.w4 73901468493210 44411527383685582 360085022364077442 324752095834213702) (.w4 285909674435739666 216254427458771194 171493824492808554 371488044623270238)) (.seq (.w4 339397165529115090 297734229584349530 373035989486603754 371488044623270238) (.w4 125364488606525906 285489747060002433 176284061557132778 181485765437761798)))) (.seq (.seq (.seq (.w4 349110835691334050 287459891469788591 76353710399496570 15975996595837918) (.w4 238910143691296070 307726948666508446 115758832655731898 20061000003555178)) (.seq (.w4 7107760934030582 375277455768223746 184864079155369098 170508666547804162) (.w4 74803918702580062 375004381477537918 119989362833434942 117448958160086446))) (.seq (.seq (.w4 324727169264190246 286339385913707846 28369201753293246 375000576228796678) (.w4 339392114979318078 93664116498409103 7114534002436382 38359506202853378)) (.seq (.w4 287465307303642734 118715127642393438 67345665176839142 143766992940901534) (.seq (.w4 375287626194554922 373031312267350930 181485765249012770 57352637540534062) (.w4 376695164368921086 114781779179153090 347281089138855122 234964829637222363))))))) (.seq (.seq (.seq (.seq (.seq (.w4 374723628064647646 176277906917363470 29347355092389142 373035070311179914) (.w4 57916369202260434 260860557774097142 369517612592336198 139271180208871959)) (.seq (.w4 233697161579794334 56226363944015766 45395010766310766 116319553453097390) (.w4 347137980814525678 176277352988744950 171493859031059738 119981945249796446))) (.seq (.seq (.w4 57352470203803054 369517612592341502 376692642891769486 115764016741254411) (.w4 370924931612741146 137715787862838046 156435248424752018 57353857316361254)) (.seq (.w4 67493983324152318 5701038657044682 118720843934269446 209034494203734334) (.w4 251008963477700694 29343781370528282 15841740177343566 324761527688562014)))) (.seq (.seq (.seq (.w4 181345873874978058 242988812151493386 375004381477537554 347281089138862342) (.w4 45434520113840674 296047463607770421 83950262066286490 67354285054037594)) (.seq (.w4 155026954208086062 29350026237117754 38211587556181162 267338820176117970) (.w4 347554777298698258 359232531398205594 347278507825497354 216246752359289746))) (.seq (.seq (.w4 171353095584164202 69178014032663306 339392114953628114 57352470203796670) (.w4 60035815569433086 23861160361568574 114634921454803826 633325248776530)) (.seq (.w4 44966987066967818 27518609481205806 347832958059875654 324752091560870766) (.seq (.w4 273949143889029546 117454408618804702 118014016999724170 181345783863646210) (.w4 181485765250061038 375004381477537554 339392114953627910 371478432424987838)))))) (.seq (.seq (.seq (.seq (.w4 294117662093935434 119703919074155837 181485765259236242 375004381477538702) (.w4 347946518373935422 73680522727850890 19216575108950442 373028314380045558)) (.seq (.w4 306176156214953746 349110616648001954 270712082979038638 120693891772260518) (.w4 17668779619493518 375702833408579174 137859609108613458 56657218175307550))) (.seq (.seq (.w4 118013767891619130 171353095772903426 119981945174299402 242986797773039022) (.w4 270717902606239506 118721982389357926 287174851464077258 267332231373591586)) (.seq (.w4 375286844517056962 376694485442437286 375006314328428894 104364073148066110) (.w4 373030092460199758 375004381477538758 137334961920485694 140248439869348493)))) (.seq (.seq (.seq (.w4 104359409913369790 150810597705718358 100427581916648338 115478612057459654) (.w4 212173805650370 137290384279674850 286334043166287514 242986956832057010)) (.seq (.w4 338553371993507602 347270656881273258 375006374457971038 236767106625513734) (.w4 242284337731832726 232854467416362118 73681982959721034 347696154751871414))) (.seq (.seq (.w4 324893559259596398 348540012717089806 375286844509986786 120683300629192206) (.w4 184019645697435278 373030350201623678 63689251986805794 375004381477538758)) (.seq (.w4 339399948992981310 196684293067155087 57642453382667586 267622532642704710) (.seq (.w4 193591710342514714 181485765261857898 306176156214953746 360221726787970478) (.w4 376695331846819458 335522110 0 0))))))))
def a5 : List (Nat × Nat) := [(2411,16107536429),(1923,9298226460823327817773),(975,584378729280993448589286285342),(1682,149916210557188877875683529),(2467,94568537268269),(2559,344399654715082378202127845132605134848045)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 369511655470868477 118855915586692802 8095938295833146 358396752532148254) (.w4 130679201417071862 118014021302424466 101969848819460458 371488044739397214)) (.seq (.w4 347280110155540742 324727564401181478 286339385913707846 28369596890284478) (.w4 375000576228796678 339392114979318078 90567157262755839 349673025370393190))) (.seq (.seq (.w4 89723372270065110 102818126243498682 247068897856260958 20065157648950246) (.w4 145597319124028662 176279350238713378 184864311090680730 156434921828723050)) (.seq (.w4 104077707023160358 375004381477538758 349110835689498942 198057219186953554) (.w4 193586350214026102 129693128231552706 119144886344034450 118013995532620938)))) (.seq (.seq (.seq (.w4 57353857345455890 636907249672702 353529528255742 44824905121072374) (.w4 103797924501069230 293793057038077662 143763930787025246 119989302387216090)) (.seq (.w4 347281248332228014 57916635754075026 260860557774097142 369517612592336198) (.w4 17808577268188135 130113511126926858 212448936024674006 35118073017207934))) (.seq (.seq (.w4 133913199815885990 38071176681950086 133774983749633046 116319544863297190) (.w4 44685511937426242 267338820176126110 118013995524885830 171493833261258754)) (.seq (.w4 109145158646436190 371488044739397214 114781779179153670 347280745619456546) (.seq (.w4 31746531049318866 373035989486603998 129655574360566178 203587727047600582) (.w4 83953989996578386 38072885992690874 119702536208846542 15552018648210398)))))) (.seq (.seq (.seq (.seq (.w4 361909039992462 117587067105116174 38774357133299418 287466673251092078) (.w4 118715196061450690 36812764143100814 176284697267733026 373028314387387290)) (.seq (.w4 181485765250061346 306176156217838534 376695164365646242 130650567931798958) (.w4 369511655369940586 375000576228796778 347280406533974334 338829941236934654))) (.seq (.seq (.w4 145741784658546218 115758811181681798 145176627151182422 130680842099035382) (.w4 181210900178211730 63689251986805510 375004381477538758 339399107179391294)) (.seq (.w4 29633318236923534 199400829708610002 129700963311757657 358395523970043614) (.w4 373028314380043850 117876990252354110 348544466710374030 71432022330602)))) (.seq (.seq (.seq (.w4 57916214668762138 286334043166411510 181485765276008994 376694880579430718) (.w4 149509537421011362 83957090972800666 193591078995035842 286756165145923406)) (.seq (.w4 185003515245305906 171500013543691154 339397796923639570 15139916731197070) (.w4 71570547129778178 118721986451670638 156435802146021322 360218505882047526))) (.seq (.seq (.w4 290036055914129874 133360137114685245 365011526050189502 324895504841771510) (.w4 116320017420067726 19219637524307914 29633318236919330 176284302332333414)) (.seq (.w4 181351637728170906 92258962122937098 375004381477538758 376687484962285886) (.seq (.w4 115762396422710702 145604204160421918 156441102281936294 306176156211156006) (.w4 376695164365646242 347307752556013250 293793129858016269 347270338794430410))))))) (.seq (.seq (.seq (.seq (.seq (.w4 181485765434475302 119990204648860066 190492619997423022 118721011509952886) (.w4 145593552437715982 373030092446836846 101969848819455010 371488044739397214)) (.seq (.w4 119989362840119558 364204033409230254 286334068744201229 156441102461904522) (.w4 119990045738341414 364158837705876910 112243843299387858 54258074937003502))) (.seq (.seq (.w4 355569656466018 117728388949018174 377109937642996878 328414096864517366) (.w4 109147533705676970 329828661559494238 156441214045064646 373036049801221158)) (.seq (.w4 78085398265924158 111256577597181429 173751439624837890 17242028331961674) (.w4 38635178595647498 15841739964613710 118715127392306526 78048848231211918)))) (.seq (.seq (.seq (.w4 329820359187303858 176282163218681330 181351637728170906 69178014032663306) (.w4 375004381477538846 92263781274691902 29354879873387730 190455784237764650)) (.seq (.w4 124064698353650906 181485765437756306 375004381477538642 92263781274691902) (.w4 354168580304832683 115756972997414482 125190546720888474 184864328263472266))) (.seq (.seq (.w4 66785476730628458 349108683620157566 15140775496059454 75513820834365442) (.w4 118721986451801718 369517612592340214 149113578850521231 117729497026071162)) (.seq (.w4 329820359453772262 57353638514460842 116330187901837822 119984247328940190) (.seq (.w4 89731644324390318 84938087195937414 118721986451932798 371488044565601526) (.w4 203862999201196294 198933988472195026 155868424202554722 280849275328073306)))))) (.seq (.seq (.seq (.seq (.w4 115756972898452430 333906878879046922 67353872559578022 155026954187771998) (.w4 252836665292956790 40885926163057398 324892627167937646 118715621218517006)) (.seq (.w4 260865900452447482 184582595535904174 373031312212956266 156434951884182246) (.w4 57353638270800934 369517612592341502 115477924862692690 29354879567865486))) (.seq (.seq (.w4 145596520233511378 150809700039828599 136210088510821266 243264836778661033) (.w4 109004425582677478 100144788556684002 69183859501765522 306176156217838542)) (.seq (.w4 117586757891459646 89721624210640938 18939059966510702 493107576507722) (.w4 324755377452549198 320248638209855262 184160391709135906 371488044623270238)))) (.seq (.seq (.seq (.w4 349104951590987886 339392114972626202 347315534805410934 347274483712593737) (.w4 328420702289993882 176560558927448602 369509877178504298 156434951893494122)) (.seq (.w4 376695224498459686 364203792916883138 176277456096267905 181485765437761798) (.w4 349110835691334050 119566406042880574 15700968336198958 181485765434475302))) (.seq (.seq (.w4 339392114974468514 279540703106236962 126595434853631954 12740700592084702) (.w4 348678894903561434 98737413659895058 131945477812850318 29485399419462674)) (.seq (.w4 260867528477052206 181485765437756306 57353638270797614 369517612592341502) (.seq (.w4 19213482827648338 364162239022967250 18930229591704359 121667573718261894) (.w4 287466673251091534 48343810736327982 130675344227372358 807))))))))
def a6 : List (Nat × Nat) := [(655,11543912493),(2587,94568537096237),(928,94568469348397),(201,2274949625854694316803874806581979553584226309)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 369511655462601509 375000576228796778 364196251193387326 356844027302580269) (.w4 369375869743337502 176277455837930898 181485765437754650 375004381477538642)) (.seq (.w4 339399107179391294 376695000838507070 123366723024227155 94089936946531430) (.w4 122091826387297430 277189993181679094 373030345899574858 92263781255679254))) (.seq (.seq (.w4 120690756670662322 71431770541290 293930727912184858 184160391709135906) (.w4 324895504841771510 101964896843140398 29636578033996126 369517719968098414)) (.seq (.w4 235252571078436547 128988779426948366 115756972994667634 338413931629061270) (.w4 125196374825043834 373030096791474366 306176156209711022 348539914018563502)))) (.seq (.seq (.seq (.w4 116323217315274254 181349223799792526 58200571564069642 57915660532648698) (.w4 99010607695989494 19219405382034450 371482139019905874 375006533541888842)) (.seq (.w4 327958135696337158 147573571049557126 176420057487320034 106338556435436674) (.w4 253116374976505522 118721986451932798 320252757030543306 181340840282620354))) (.seq (.seq (.w4 270714178980614922 181485765185314410 376695000838507878 306176156214961582) (.w4 99055284212672930 359658231376322013 64395116970575706 99012394407500726)) (.seq (.w4 292247212223567906 261564154730843966 2895446084885030 236795439217313658) (.seq (.w4 22731842736165054 494348596479086 44685520591847434 320256193086423202) (.w4 211232966516142 73918549396782 348545128290393614 19219027550085282)))))) (.seq (.seq (.seq (.seq (.w4 176279350007106386 114354846604792730 181345783863646210 156434951884182246) (.w4 57353762824852518 369517612592341502 29628924319180206 121635487439464558)) (.seq (.w4 118013763766263494 181485765437761798 19213482857540002 358434694043864706) (.w4 176277773923847653 181485765437761798 92264919442860450 125724700015135570))) (.seq (.seq (.w4 358395240504041742 348544651296318350 130675344456097954 364161934081461074) (.w4 106057193271790142 306179179826582282 176285148274299942 371487877122036634)) (.seq (.w4 82412585517951338 273526532120581618 211887317486865082 40885440905939818) (.w4 41448897616610526 492591946736614 38633611043475414 287464281006474318)))) (.seq (.seq (.seq (.w4 118715127460074358 306608066816184266 69177704759234514 67063296579144914) (.w4 122664242477074438 57352470109036530 156439938313953790 183877860356723750)) (.seq (.w4 369511655470868898 310123497467716107 104920989498411106 309982751521965686) (.w4 40321309741622794 44966995587171470 119558873871228150 334889189420897174))) (.seq (.seq (.w4 66785476730622726 183877860295902814 134899719760447194 369511655470868898) (.w4 127304327676332199 232146660995048834 141370813495449562 277473452353456114)) (.seq (.w4 52707604848510574 320251777652819270 56508479013987302 176560563054645194) (.seq (.w4 181345783626142834 37228589755077386 72270746908952282 287741538358071034) (.w4 306176156175503278 181485765402234822 375000649229740350 120693672865507690))))))) (.seq (.seq (.seq (.seq (.seq (.w4 12884911810126346 7107417365745186 70375318425550 38352140280466570) (.w4 77906972608635338 244673822203907374 119984513604067946 171353426306735822)) (.seq (.w4 37228301990040330 72270746908952282 287741538358071034 306176156175503278) (.w4 181485765402234822 375000649229740350 120693672865507690 358251628742550026))) (.seq (.seq (.w4 118715200662079094 56508479013987302 277468281525309386 92959157677924874) (.w4 37236587045390042 184018576292253086 142080114623845270 63689251986810158)) (.seq (.w4 183877860295902814 375006421665655102 141625880136061842 213298102653362994) (.w4 315185168071861570 49752143100710650 73542465174045206 242985105666284030)))) (.seq (.seq (.seq (.w4 122652731839676418 44685524836224302 184022424557919466 181485765250061346) (.w4 371485944268654354 141797368257645778 48072072280343582 374999369465270218)) (.seq (.w4 369511655470863466 233984018046945835 119562228102268798 176420057455594026) (.w4 57352637652734874 371482212020855294 176278053087416254 91596304707299590))) (.seq (.seq (.w4 116745863664181733 353888157804734954 142078843234356354 96058874308535598) (.w4 141943100761115590 373029040411317354 116612285703203234 342066787343769586)) (.seq (.w4 142647063032833170 312234134583312398 181345869658529222 60027332712402130) (.seq (.w4 73542482450651622 134896975177911542 334889189345532666 171356673265698134) (.w4 138561595791840010 57352470195013962 371482212020855294 369511655472697278)))))) (.seq (.seq (.seq (.seq (.w4 71877601241450 268176699504133498 134900445266773150 57352470203800046) (.w4 37088655707152894 91559956182140486 141942538199434582 176285088147122594)) (.seq (.w4 285208262227634438 142081093844404778 171493858842191150 374999369366311262) (.w4 369511655470863466 233521472771533118 306176156175501654 141804356255420354))) (.seq (.seq (.w4 369511655472703850 306458209925040682 138559942165993290 291266537937374454) (.w4 287740588932931222 184864079163494334 181485765402234822 57352860889188202)) (.seq (.w4 183884972608791038 369517612407269738 211546780246003 142075849598369794) (.w4 141939295512372526 176285088147122594 336679698171898118 38350984904245666)))) (.seq (.seq (.seq (.w4 187817801282822034 202873529947327814 37085597473508898 82546069599094358) (.w4 63406578694163702 374580240574653582 184019911865992902 184160391713723518)) (.seq (.w4 170372949661128706 57352470146519390 371482212020855294 373036156957695986) (.w4 285743718206739346 156434913089626594 371482212020851750 375005257729769846))) (.seq (.seq (.w4 21227452970379626 120549439400513465 56225586606712762 80011708167820354) (.w4 102394006891859894 104647447536799022 187824046195805518 20765937318039394)) (.seq (.w4 176560563054644470 171353426306733170 106051235981759242 141241406415898206) (.seq (.w4 183877860045422966 21185332373819334 375003819132259742 312413423931691922) (.w4 268290152171905521 268352573906812942 0 0))))))))
def a7 : List (Nat × Nat) := [(2664,1409069),(2044,11544010816),(2661,94568537268270),(150,94565583822865),(2219,1139505274261217326),(2168,497695420074063859714254577676),(1906,58987027854343972175887764883014950944)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 142082653034978549 156434947598394670 183884972608787494 371487877114702186) (.w4 182467113889471947 237216694040203222 187820094757735726 299001112850402630)) (.seq (.w4 20768312341368786 21185332346162422 374576568333960226 176560563054645166) (.w4 181209736264488050 104080911144784614 141943100761115590 176285088147122594))) (.seq (.seq (.w4 374616791034571070 44967158847445949 186135788743367966 48062456030109058) (.w4 181344593863443486 3029414539760390 242987390382834562 156441149620555166)) (.seq (.w4 306176156175504422 287749131679895490 373036157138046918 300801482704491410) (.w4 212451495879839086 3029092368848710 134898151762625410 374581284310031098)))) (.seq (.seq (.seq (.w4 63689251986808818 141945093857674846 375005257729774698 337007192467646826) (.w4 340655101318962699 287465401710084558 270573553295232302 176420057545772366)) (.seq (.w4 181203006089925530 106050931052975138 12034019477359826 337003331253503134) (.w4 277186226565223290 181485765402234822 138565448339883794 57359307914281514))) (.seq (.seq (.w4 183884972608791038 369517612407269738 111679540313820406 312227348557276426) (.w4 106049346248318198 242987390410359126 193586646586828138 306176156175502582)) (.seq (.w4 156441149620555166 371482212020851750 142075089480386122 176285088325117230) (.w4 334569924258769158 320254071115029078 116742341576427082 184160391713723502))))) (.seq (.seq (.seq (.seq (.w4 106048873763771426 242987390410359682 287749226256076190 57352470146519390) (.w4 183877860356727294 373036157138046918 19537611152626578 268320374847770577)) (.seq (.w4 119564500199081314 342770476097152014 12034324731068970 242987390374445954) (.w4 374576383896259998 334889189418541042 181485765259236382 141943100761114386))) (.seq (.seq (.w4 176285088147122594 141625880136067390 57924027128944818 324898421162577310) (.w4 260865105952444154 156439938313948486 306176156175504422 130404619698638786)) (.seq (.w4 369511655470866418 26533360162679202 141519002978025894 127308326379918834) (.w4 73820929476723114 186273210738347226 185002931196462790 156434921861223550)))) (.seq (.seq (.seq (.w4 57353788591772710 142219559294149118 57916699907132662 102811683809200990) (.w4 22025891535070182 70585676136462 187817801282815042 176560794983011222)) (.seq (.w4 183884972608792894 15035003482745194 369511655341625273 234304178027309374) (.w4 276906765810476765 141518693865295830 61716225532828354 21044371454496610))) (.seq (.seq (.w4 14992285925441890 492591950923298 38635178661840710 287458087434781774) (.w4 118715196112176454 345727372079866766 184160391713723502 181209736264488962)) (.seq (.w4 171493858842186786 57352860988543326 371482212020855294 141797329785654906) (.seq (.w4 369511655472697290 234788453604862314 182469776722042274 119557946137711834) (.w4 269441940825513390 134902811905163618 102813083950589414 176560563054644470))))))) (.seq (.seq (.seq (.seq (.seq (.w4 170225481936606322 63689251986805482 130404619812537950 142216363839004658) (.w4 334889189482237890 369511655470868898 122653101490473835 156434913381781446)) (.seq (.w4 371482212020851750 176285088243846778 341471816525621510 171351493535531934) (.w4 156440011328525066 130403502968214566 494103817691122 55240711908295758))) (.seq (.seq (.w4 371485373020569610 373030324609814466 108971570202088338 117591740049859746) (.w4 7818367531027762 89720159782109470 102395295303140426 187824046111395118)) (.seq (.w4 176420057455863394 334889189482501018 181485765249012454 306176156217838478) (.w4 130404619698638786 369511655470866418 115760701216336290 114778223007959346)))) (.seq (.seq (.seq (.w4 142216363802696506 334889189482894474 141943100761114386 287741774575637610) (.w4 375006421665648558 142323923990811538 357829378485459426 7811925096469710)) (.seq (.w4 115758837008240162 185002931196466350 106892066037109886 287741774514816606) (.w4 254956180162675866 181485765250061062 55239771438519326 371485373020569610))) (.seq (.seq (.w4 373030324609814466 242814154283619218 228350919296354726 127307737819192074) (.w4 116330338191476374 92959179128245478 134900381009248866 377528692839481450)) (.seq (.w4 222861556045513762 22026827830984866 70375424065666 38352140468551694) (.seq (.w4 90003936710034510 119706006393128614 194995447391521466 239048355903644110) (.w4 176420057520344194 184864328270812058 334889189512383666 171353087004447774)))))) (.seq (.seq (.seq (.seq (.w4 96058874308530954 287741774329218746 190211068538850642 57353762894711658) (.w4 371482212020855294 375006314323578798 371902555166452074 142082666015297274)) (.seq (.w4 306176156175508782 130404619698638786 369511655470866418 241580126428834210) (.w4 21326048303063346 43841413661794862 492591960228466 118720843934532682))) (.seq (.seq (.w4 370776561691727066 211743900112848430 82970554166609050 184018593299893586) (.w4 142080114623845270 171353426306737454 106051235981759242 183877860295902814)) (.seq (.w4 141238850746657086 369511655470868898 173882466124598123 243546999090779834) (.w4 134907506257759778 307724805490810954 116742384705146722 63689243357678874)))) (.seq (.seq (.seq (.w4 122657031386498654 47500433518428762 36943820479725670 10354468466917390) (.w4 171356166327828738 287457498934609118 267334507880582446 57077274243564798)) (.seq (.w4 184160387386901534 181485765254780014 12607341945229250 130403502968212330) (.w4 369511655470866418 6829651928918434 358253034079718598 41448489818983030))) (.seq (.seq (.w4 134907506253300750 63688912740093106 122654583255139934 102529036367364698) (.w4 323347504139012082 493708645171302 9077883992219038 43844956997877782)) (.seq (.w4 118720843934400522 184160387365803226 181485765254780014 50173552447263566) (.seq (.w4 634691188622662 102809119696297450 142216363974921850 374999369509179334) (.w4 369511655470863466 333487753337743678 141513917781053282 72454074))))))))
def a8 : List (Nat × Nat) := [(2044,1409181),(730,11543248942),(148,131952938459182),(337,131952938434590),(552,35273006027322607403021827771244605551329559041320321313034603709900239836832603739283778961508900869)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 47506103103457441 81557376659030610 271132538731298838 323348002396643306) (.w4 44973785931257050 122652740485841314 57070183271701994 176560563054645194)) (.seq (.w4 181485765249930354 141241406301999042 334889189406736742 176285088243846778) (.w4 142462170403252486 106049346280432930 183877860295902814 102809119774681406))) (.seq (.seq (.w4 287741774541557702 375006314323585386 93813009150214746 142080106001665786) (.w4 141661063211722030 373035989486610850 93382912276474303 290834992628176298)) (.seq (.w4 336437314699733438 351845919825886 38633610970727998 119841164910464982) (.w4 246929655183379758 83111411944330094 176420057437374150 170225593667359642)))) (.seq (.seq (.seq (.w4 104077316280488286 141943100761115590 117871956843238506 334889189406736742) (.w4 176285088243846778 21184653806348550 234549231466614099 306176156214955334)) (.seq (.w4 305192806193631150 371482139019907814 141937418500639934 142077631980049514) (.w4 373033494067881262 234585653000737682 71566823323014609 80011708167816866))) (.seq (.seq (.w4 323351919374568286 138565448450249946 134900445283288794 37236587203990622) (.w4 12596651712122046 184018576120024342 114354829417845654 156434913381781446)) (.seq (.w4 104077638290445350 141943100761115590 287741774575637610 375006314323585386) (.w4 56513216320669759 142364402771365230 171351493582068438 40463279919664094))))) (.seq (.seq (.seq (.seq (.w4 15130652240846070 116749904922476546 134902811868860258 306176156175506874) (.w4 156431984158903710 334889189656957990 183877860278734458 373035989486610850)) (.seq (.w4 12321962804549011 276628993146428146 7394647472802382 635176338784426) (.w4 267754443948625658 66785468243975414 57352470194752478 74247436915122686))) (.seq (.seq (.w4 334889189480010078 183877860278734458 369511655470868898 32731886956423486) (.w4 360648255801593782 11329743747878434 66785171801836826 275638114293057118)) (.seq (.w4 142080033000720446 58203732617012526 49892833639992162 40885578285645838) (.w4 287457498934609442 267756720345648430 184019886153600970 374999369543259034)))) (.seq (.seq (.seq (.w4 369511655470863466 346718259520511671 360644162697763158 181345783641875830) (.w4 234120370419208966 181485765347052958 287741774541557702 48071196028110610)) (.seq (.w4 89723277764397118 10072598200125038 38632451342401786 119562228102275050) (.w4 184160387386908090 141945093736961134 373029040322974826 102573721239759266))) (.seq (.seq (.w4 219905918613393365 142504109467834418 102537677712852126 43840975362137782) (.w4 353237484241206 38774357093974030 118715196284143214 267756720345654246)) (.seq (.w4 176560563054645194 171493858793559154 122657048499263974 181485765159493274) (.seq (.w4 287741774541557702 141943100761114386 176285088147122594 141625270252546310) (.w4 10913840695417582 105623495968889778 287458087380781558 323351919422016350))))))) (.seq (.seq (.seq (.seq (.seq (.w4 3027125273826522 193588532066723186 234124983132694858 176420057455204838) (.w4 104077316282979226 116610352857156550 156431984158903710 334889189656957990)) (.seq (.w4 183877860278734458 369511655470868898 142638413281267647 156434951884180762) (.w4 50174312679674918 353091449718314 187817801282815050 634691188624710))) (.seq (.seq (.w4 141793403970723306 142216363974921850 184160387566342086 141945093736961134) (.w4 176285088147122594 243547603395258630 84374338432863778 99577122573984626)) (.seq (.w4 118854056698520738 9077883719853398 99853258731225302 60871031776411670) (.w4 134905655311795822 323353332466256734 188380776900400346 45811583864478654)))) (.seq (.seq (.seq (.w4 142496726304883966 344456469499420138 184018606142194718 184160391713723518) (.w4 181345783626142854 84514805389792006 122656279767221854 181485765159493274)) (.seq (.w4 117873258004556094 334889189443043686 176285088243846778 261106823729326342) (.w4 120971535655699334 329821630422257622 362995700143942 118716420214033678))) (.seq (.seq (.w4 334470791026115830 156433367130643702 109145158570939430 183877860295902814) (.w4 141793403986716990 287741774541557702 375006314323585386 344177755343523094)) (.seq (.w4 56232166521768274 181203869439165594 306176156214954894 12604417015483634) (.seq (.w4 130403502968213438 320249630183596018 181485765250061346 102388290255915070) (.w4 287457507524813798 176422600118701358 371481988721742962 373030324609814466)))))) (.seq (.seq (.seq (.seq (.w4 9608571255985042 181203006145374542 156434947588297446 142078821685990438) (.w4 10071511599490350 118720843934400522 184160387503428826 141945093736961134)) (.seq (.w4 176285088147122594 239615844425115910 72554403761034906 175294466712996178) (.w4 101406589593389838 185003545225922438 57352470146258046 74247436915122686))) (.seq (.seq (.w4 102388290250542358 38773193088771046 38491709512941770 287038456253850786) (.w4 118720843934138370 184160387503428826 141793404082001006 287741774541557702)) (.seq (.w4 141939295512367846 176277305841095786 117914215029745926 141374395739210389) (.w4 216817446050669934 220045135452507370 141656600847260794 290834112057509022)))) (.seq (.seq (.seq (.w4 106055767136344626 287034281468170194 10907462459655578 211125573452314) (.w4 89720163859234818 38633610967974994 48352099774694478 323354152805010270)) (.seq (.w4 141793404166542554 287741774298811634 170227191382479626 181205050491867486) (.w4 375005257729642438 184158605188999530 184019649930531946 116471549468545938))) (.seq (.seq (.w4 129559327333453039 289011529856257662 69315637683096934 227503913064401958) (.w4 178671848711851198 118291604920273598 343158561611131142 144893885101574290)) (.seq (.w4 221882194993195270 55670582308184758 77196975636288726 79448191322622242) (.seq (.w4 57774506424862642 258325405833824958 170933567315183134 176277305654447430) (.w4 187712179523490550 118294255078280829 57915591803605750 11337730033258))))))))
def a9 : List (Nat × Nat) := [(2625,172),(827,45),(1252,4315538600721270897806424180026557238763307036),(838,526798979442358790777348154286963324993566),(1333,2372493184093441259682085926148707951628945568991069585436),(2639,89730739503227044987992904268886949916)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 369508021634541885 229057608966908223 61575161635738838 57915965550831934) (.w4 276449340258715242 151796382784886070 118295071116566562 170795415739083115)) (.seq (.w4 178671848653784938 118291604920273598 373000003209332882 238349409934580410) (.w4 253400315568393446 61575857425156242 57774506424865526 114773202072176742))) (.seq (.seq (.w4 367433952153244634 327286014977581157 91413381835984238 196965287003625446) (.w4 370217039212253158 144611890440375846 40743569462339786 21604714194867414)) (.seq (.w4 258464399793782790 170930904672967854 109428609350177534 227504187942176366) (.w4 323916595953077466 58055990007637814 178671848711852974 349523298288077502)))) (.seq (.seq (.seq (.w4 132756364647927074 170788556369109694 13440835230083334 297872219101528262) (.w4 237917980664071726 297907304797115126 297881780011732577 77196975636292286)) (.seq (.w4 118010263131982114 170791859328198974 81559326618617462 114774954418177646) (.w4 178671848829685062 349523298288077502 176320165148560674 53138836477380125))) (.seq (.seq (.w4 360500332841609382 240742359704342686 136449519827888250 349947310610649306) (.w4 77202245526817014 226659604142295330 57774506424865526 58337473552648042)) (.seq (.w4 183743569379660762 57211539305731030 235772946243849506 343050035476373918) (.seq (.w4 196965286871770034 369509829928751126 120404385380083227 261709041423552498) (.w4 170930105609684534 118296776229065470 120686792269826738 369511487754405174)))))) (.seq (.seq (.seq (.seq (.w4 101552068748681503 56513783236201378 343192048332644638 127440344979675582) (.w4 80858100264800254 226663452499312990 57916815869285110 85922519478240874)) (.seq (.w4 227503930244794734 323910978191035610 58055990007637814 177123538889282678) (.w4 57353479461213286 369509885922444890 61579542554514647 336162827626031154))) (.seq (.seq (.w4 183738518494445890 170791859330425270 81559146230123810 57353479348618862) (.w4 369509808613033562 117587810100614359 187111729910185986 60451392009739594)) (.seq (.w4 312652975724241862 151649275948245014 118295071116566562 57774506413459666) (.w4 114773167711390398 369516942574160162 228632109964168430 214561990227110150)))) (.seq (.seq (.seq (.w4 255235318544926078 37515373406262006 21604714367191291 80861738020438018) (.w4 178530883463087414 92960201487752014 37516464468723414 132789868390581814)) (.seq (.w4 289436903548723226 79449922255657258 57915660550997938 57211539305727594) (.w4 116470938511281342 363183011462228230 170789570073530030 57774506415562786))) (.seq (.seq (.w4 331657814095800014 363180186257919586 79455144935886114 96758786382301106) (.w4 369516942281475678 151655538014595155 363183347340878874 349530385089767742)) (.seq (.w4 24565325317318739 183316847112814754 262977439659786246 258472139234681238) (.seq (.w4 171630786576587950 32307051314348034 49895964509412574 1759323851654394) (.w4 101260638210299818 61573796012692386 152218595334366234 151649275952173054))))))) (.seq (.seq (.seq (.seq (.seq (.w4 289431865494672130 118295071116565098 98869848707631090 114782088359118454) (.w4 1450357950982226 54536509031252738 183310593775043478 266770376774849618)) (.seq (.w4 318850815095021234 154604058846105882 71568352324819298 58197968703260270) (.w4 262969240710481522 258332891910447138 212787735106306 369511496368856242))) (.seq (.seq (.w4 291820167938212611 128565300120200322 27103264758763806 2181532052559290) (.w4 79600776578430 171214943748037810 237925556824249082 58337473641257258)) (.seq (.w4 227503921654598394 118291604920273598 176842282844753086 70866773660342234) (.w4 92963091907806934 349523315468470258 38640185635867454 344604353986494474)))) (.seq (.seq (.seq (.w4 318841924521100610 170932656925905178 57774506450819690 170791859201976014) (.w4 369509829923900706 353022925775719 47368681321862870 170792202920592426)) (.seq (.w4 27130705127474310 148689158624979017 128570870661711350 362189521888028774) (.w4 58481638565550698 58055990007629434 57211539305732418 176842282844753186))) (.seq (.seq (.w4 178535234270596454 92963667420579806 349523315468470258 327673654024275670) (.w4 281551622599542298 52707334050481646 52295077410571070 173468684758746414)) (.seq (.w4 214837938656712130 171071633420258110 57774506415561322 226658968496187086) (.seq (.w4 196014016065245942 258332892090668749 116326863647212842 44826412910189790) (.w4 91409052377088626 263961300648525838 137152833523090998 322227776228757294)))))) (.seq (.seq (.seq (.seq (.w4 171071633493140506 118295071116566562 255511459510422718 136556530236591342) (.w4 289431856928073634 144860041943393998 143632539224312358 294919833025847698)) (.seq (.w4 195981365748240126 289431856983509318 57774506421716978 116471548388910798) (.w4 144054940724927583 289431856886779686 196022803511969390 327713999766488565))) (.seq (.seq (.w4 252137487610742234 244962190668664586 238490061440222790 351496058353025854) (.w4 324615189570457370 105204358788483314 184446402068947410 170930891660530806)) (.seq (.w4 81560314676581118 102669760893226062 98869865888024678 40754169484215926) (.seq (.w4 369509116875574634 3458962776424547 3493919657628406 252136757573919489) (.w4 46937676823076682 304912190324411574 37516374173751666 144612178194800830))))) (.seq (.seq (.seq (.w4 255514890928848994 71567952955383842 40754169483953774 118295071116568658) (.w4 356984806643312902 118721071834534102 289437727977315422 349525162409531690)) (.seq (.w4 327672163738520794 53415453895886362 281550639051119630 40604197871623166) (.w4 315042712513483974 289013973907612350 170930307576172206 170791859433575166))) (.seq (.seq (.w4 69315165151628578 57353479348618862 371479111029163610 289043171139331790) (.w4 53696928822666337 173460563069443086 130963927472348994 40604197866245390)) (.seq (.w4 289293185332356554 105203731716712198 61576716436179542 318283454347027482) (.seq (.w4 362051048115602474 289011529894792890 79455144936149754 110833261077924530) (.w4 57353479348618862 58478735052179034 289041392770811514 0))))))))
def a10 : List (Nat × Nat) := [(2639,958226043117985066163043155996),(2650,500937851964761128221001061095148510871558),(2116,11602063187184792387012262568278488690339724099600),(1333,4868360197146506188528461472448545),(1252,84411048901786107139347615631163326492),(574,316946806196435618462614372429),(2580,326709956219855739085680075175438846246940),(192,154908396409920968846460763537629345376169603671236624),(1392,42373888944725497996761308534399156254),(1815,2676407961353058214589891655511097636737499160),(24,4868273524720767663064310144573470),(2053,68512149798121497591719285395554085527775548630345370957536987280616485817320671872778264)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 187676973601588849 371479110933089494 170791859167232322 289050893471911202) (.w4 325178594888847033 3448414478732590 170791859433575638 57915591803604258)) (.seq (.w4 57211539305727594 355403071226062542 128152201303623474 280421801395293098) (.w4 124204868729504110 57915965550825254 58337473552647786 183742057606352090))) (.seq (.seq (.w4 57211539305731030 355478987760281294 370077749272055605 37788078161594914) (.w4 228772960084889186 81562586516621598 353182490165708694 96762475876393398)) (.seq (.w4 118300525567215198 49474452225204630 116463920426450946 179798486393530630) (.w4 327291469538854858 127442217701673866 280422230925191446 130535173650186606)))) (.seq (.seq (.seq (.w4 299704894657334690 170791859385608054 57916467993709606 353186454474393194) (.w4 96762475876393398 118300525567215198 49474452225204630 369509924489330690)) (.seq (.w4 333066560141959495 124626754677842626 49478373397430610 226665514160029698) (.w4 115767250833707766 303646755497645270 213579844112261447 280422230952451842))) (.seq (.seq (.w4 228775425314193774 81560314566084894 65233588990707606 353184259691841126) (.w4 57353479461213286 184299351246833242 24382876502139318 56793776359145474)) (.seq (.w4 256217015095333978 22448392057326038 319408087086339378 321520962080673638) (.seq (.w4 231868523266379750 143626496066135806 239465229738123042 135041367557473330) (.w4 170936526550667278 170791859433575166 57774506413460146 84937696362169998)))))) (.seq (.seq (.seq (.seq (.w4 115763527041222270 323916595953079510 58055990007637814 96762475876389806) (.w4 118300525567215198 299746942540518178 318286387747299073 115616209724706174)) (.seq (.w4 178677019858641222 68331660675586346 57353479348618862 187676973657949786) (.w4 65796779717730631 92121600397479054 57916953298799390 57353479506691690))) (.seq (.seq (.w4 184299351246833242 146685656553428090 53413465302836218 152068095309710806) (.w4 282108297605744462 213149088769576210 179233102186612706 360502699289676606)) (.seq (.w4 322218872636772582 132227266391385114 289431272771358154 71570224982596202) (.w4 96763966112728686 115760194145551966 102677144192619734 213052039603488382)))) (.seq (.seq (.seq (.w4 52565454098204141 117587410662661450 362193636647965586 214846807780299730) (.w4 304632815681998538 82130445632341730 79448092494992118 57915660505648166)) (.seq (.w4 57353479506691690 184299351246833242 118717468354221178 178571965090302782) (.w4 143201977148184169 45107161936108526 83254133673633538 325459859496045814))) (.seq (.seq (.w4 120545350405394394 326168357107339290 363461541124057158 144899399935789854) (.w4 99856587389739042 106751148055529646 58337473563265126 57211539305732418)) (.seq (.w4 184442102859507406 179234657069239598 170788925786366918 302201229490465030) (.seq (.w4 138707556096350354 79449874871552194 57774506421717682 57211539286853262) (.w4 58479559894829158 179234657091913338 369509829876720582 262863889376909459))))))) (.seq (.seq (.seq (.seq (.seq (.w4 202173819438305125 266207804905031030 80860441140989978 87047375689549382) (.w4 130534413524078118 101261767646711202 289436568657661230 118295071116565098)) (.seq (.w4 57774506415557298 299706208899376846 351177875673782182 57774506610067394) (.w4 351256253167371870 351924051873044457 353749846999115518 92959896464594738))) (.seq (.seq (.w4 351636662674458910 213008845178998794 118295071116566562 81559489863026898) (.w4 59041139503073266 57211539305727850 98869840117435074 115767250777605750)) (.seq (.w4 135712624997504214 117727894793554354 212786719592230 170933563260739686) (.w4 79733956129559294 57916416488580902 57352860874507882 79774248038499930)))) (.seq (.seq (.seq (.w4 137012121874276461 49474473497269838 282113838063623858 96336518109797574) (.w4 136455661565576814 37511756904080566 289431856872755966 40610889665776043)) (.seq (.w4 101126334404300142 87050322080114558 114492379895637174 126884778176620578) (.w4 304629916516815846 322218872664033566 135041784082670618 136730638405537378))) (.seq (.seq (.w4 289431865494673318 71567952892860714 96763966112728686 115760194145551966) (.w4 102677144192619734 369516942282524286 181770168359423214 317576609982130454)) (.seq (.w4 40604197788910998 202178230443904406 355722688496078254 179239428776856150) (.seq (.w4 304630109734114274 325183800257612062 315042012588614338 124204542292200818) (.w4 11611167175413202 289435791133966674 96337235447322922 227503913064400818)))))) (.seq (.seq (.seq (.seq (.w4 349523298288077502 299746942436183330 331651703338634721 323629636398288174) (.w4 82127306208387986 122797180350829690 195840018355916234 299704005484937538)) (.seq (.w4 226666557704312022 81559799121122038 102669760893224638 369516942282524286) (.w4 56509690254628055 118014759976240438 288303255642514102 118296776074659510))) (.seq (.seq (.w4 57774506413459666 349523298288077502 136449627352273110 369511487753883310) (.w4 119001682414767342 292107097497605910 2051987339283002 258323662305428862)) (.seq (.w4 97464050182593622 170789570000258670 183736439657537570 57211539305731030) (.seq (.w4 312694791300261582 366134337655211225 149678010532037778 331369227660763142) (.w4 57774506450815882 289431856886782274 183738196593151302 57211539305731030))))) (.seq (.seq (.seq (.w4 369507502000252622 90713005818290503 46944785125805326 370043918953416262) (.w4 114497783226637554 152068288840931078 183742332355158342 171212607156587434)) (.seq (.w4 57774506413460770 349523298288077502 289431272687731754 70976421005823434) (.w4 71575782675253070 57633992252655214 101266247456851554 92121600445843318))) (.seq (.seq (.w4 298015884745091334 32302816272519286 289434528544661278 170791859305382954) (.w4 80011668663012642 49332743942383410 119847065971140146 120547098591827734)) (.seq (.w4 210476605465104614 100137534292959238 109425821846939674 76492626750672038) (.seq (.w4 57211539305732418 124204868864905430 57774506440198870 151786526021592782) (.w4 336435498 0 0 0))))))))
def a11 : List (Nat × Nat) := [(2525,2620609818625277877422894521931999390485168156),(24,319898659520515154597338245462894712176668),(1268,12053469915404287728512948465257864162844177030818681149702172),(1572,175118498573111034461364047658858651923636285157548078),(1867,314474553079795642287967019056),(2495,289954475987410195829053915539893558263836),(2513,38690312250160290512609342),(1333,72542928496046318373158945),(2048,39880896830881010259394233830117457948),(2129,2821364166273624015581605732401910848109936672),(2299,33234594585255587743805175952138936384),(2221,175866878755275426647149301547474275861645537690779680),(467,104502245715178349023913700745347745082785343833225678407998881820),(2566,29842976410229270916866812481275053489713571752698714972620595697113877557193732635492380)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 118715681506797593 369509829929276386 53411485435471899 369509958720883218) (.w4 146719546772199263 149684208077051542 199924107265380582 65233588990707698)) (.seq (.w4 62000487933740646 210476596832439102 43559444539282995 263822362623938782) (.w4 184303001785273490 37515373388174458 226659449463442790 113263705838128418))) (.seq (.seq (.w4 94229987059898233 339954858536012718 257766810990874170 40604197814733050) (.w4 101266092848909670 327013478015634734 62003661951935158 136449030216418346)) (.seq (.w4 237925556806160602 97464187621153066 99292061172697826 58479684239952862) (.w4 57353479506691706 187677050967361114 232575681097146371 79451524229572926)))) (.seq (.seq (.seq (.w4 57774506424862642 369508021634534078 39059899361044799 257627009778918990) (.w4 342918149741281282 114493638554619698 211039293446885178 331373526850541542)) (.seq (.w4 57640834240810806 227505489337452130 177123753683782982 57353479461213286) (.w4 228775425291388506 349523315468470542 369507420395872694 345159946509524527))) (.seq (.seq (.w4 117455245102777474 74945394825827698 23436895778571098 303783498604937814) (.w4 80997922827863554 93104739983097870 312652516076625290 40604197814733050)) (.seq (.w4 91271240011418982 136733107929809962 82127305996569514 170791859385606178) (.seq (.w4 57774506440198414 58337473561299338 57211539305732418 371480249263394082) (.w4 369516942496702902 39058541290949870 138698102701364850 43559934176465686)))))) (.seq (.seq (.seq (.seq (.w4 183034693827363414 257628525861863430 144759766349588646 112383310528187746) (.w4 103941745669252182 109426337370935318 119563439226291822 183738196547020598)) (.seq (.w4 57211539305731030 144608914004059854 345064413596816118 264103129173797141) (.w4 114494330112509238 130535165370374806 271838871962979746 119565762920917310))) (.seq (.seq (.w4 226664985797923798 57915591839781622 57211539305727594 369515074092213966) (.w4 363175311467126319 79451524229568978 96758786382301106 288311411500451422)) (.seq (.w4 280254608268533294 363458057768608950 289431865494674094 37513062729320370) (.w4 57774506415564722 118295071116568270 283800643753509735 262827283260965002)))) (.seq (.seq (.seq (.w4 46937676871179802 221310634729079938 118718593370492322 226662941536888754) (.w4 57915660559258358 271840186422724202 288302950446606418 24840906835863814)) (.seq (.w4 50744220689825814 148549610833380246 87893222329749586 280279350287472242) (.w4 339538023400286454 369509855691214114 370074519420307887 46944012130132374))) (.seq (.seq (.w4 153767085687112834 88880304621947310 95923411006983350 82123161561798450) (.w4 124486988133371914 171209939937863602 118295071116566562 81559489863026898)) (.seq (.w4 96758786382300906 187684107326391902 116471355030315010 50322105989441798) (.seq (.w4 56510158246583454 130967071302419766 361487019920789190 118722308688775186) (.w4 62000312070247330 325183800249092690 195840198663541882 289437556290817722))))))) (.seq (.seq (.seq (.seq (.seq (.w4 79451524330494570 57916858811614910 65235087972828778 96763966112466534) (.w4 187677050695124574 102676293789097986 363183755306534526 74953472849062150)) (.seq (.w4 32299895801581294 120552918370164510 288451126845968186 57916815888556142) (.w4 227504484296099434 349523298288077502 118296497104162602 91273473268581418))) (.seq (.seq (.w4 369509898646522142 276484089496512559 40604197814738258 361487733133610806) (.w4 118717536940533054 322221264952304082 129552979087139866 357547761854650406)) (.seq (.w4 288309040929777746 118295071116566562 102669760893224946 187684107327440510) (.w4 92121487858837766 177121782008582370 178669890212928958 315044477815300130)))) (.seq (.seq (.seq (.w4 369511487911301350 46942375791468079 227648597715387522 369511487696340662) (.w4 100137534289516871 114496764302174470 214560724417586494 152068095309716926)) (.seq (.w4 281967560113465426 353042276747510674 307163131030474618 257767657148065354) (.w4 322222102561231846 152215889690174490 37516254006813514 151789416447156986))) (.seq (.seq (.w4 226666557755953366 57916815869285110 102670332124923498 96763966113252990) (.w4 118300525567215198 227689348491973846 163612830071460397 162767928399041086)) (.seq (.w4 162205008509866582 161642075735790186 161079142961713790 160516214482604682) (.seq (.w4 159953290298462878 159812565826736822 168960399440548542 158968157968601514) (.w4 158686691619312162 158405220836639478 167978290522689954 41306643964302042)))))) (.seq (.seq (.seq (.seq (.w4 43143751952965354 157838422781661582 157555620519673898 313636698994579870) (.w4 350230043712755074 344886589302177806 268602635522740594 230462423930578854)) (.seq (.w4 172197554875470482 279304221064103222 250732011144417914 317858596119718058) (.w4 37516254006813446 156579288554742522 226664985797923838 68330539689120334))) (.seq (.seq (.w4 57493022843013858 119565294706037974 184300961691543350 183738196429316534) (.w4 57353479525438422 69315637634205274 91278927803516526 274759794613754182)) (.seq (.w4 114493638331803894 214279395442495662 109432230105127390 353184255518120258) (.w4 178671848711856566 307166485415399438 96764580392799702 118296806125536862)))) (.seq (.seq (.seq (.w4 57774506413459666 171215952983828174 206110705948797190 501813261959226) (.w4 269311709035435058 37656110894490442 274828684630762010 189505727538865881)) (.seq (.w4 154182615126706430 274793637590009410 77205771763123330 196402968328079646) (.w4 170791859394646606 69316152994106658 96758786382301454 58478735009842782))) (.seq (.seq (.w4 288306472560297594 303644779867871558 46940012467169542 315044933119449566) (.w4 177127395610798130 289432097375065190 109427007275342122 57353479348618862)) (.seq (.w4 115621574348310106 303687592147361794 352620218837571349 178253402960105358) (.seq (.w4 288451127002600386 109428609298533150 227504484296100562 57211539305732990) (.w4 57915591803604258 82123110067144298 294359970 0))))))))
def a12 : List (Nat × Nat) := [(1495,4237413845519660810667490860900170047032983616),(2639,526796154264942945652701070503405808762908),(2221,37220980344881464676617052745529663520),(2048,594271670239611440112918052892),(1931,5665004549996300668211077916583994219515084831),(2580,153542988070080359041818781),(1617,594271672232134526798852898844),(1952,1962639820653900473543421509812050950197862417),(2157,594282250628204059983484403740),(2245,33821820319631184881355188510149549777870278451848361303166651821370215889704882004000780)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 316072491019084565 79868569848846101 302519502893154538 223423973346318050) (.w4 316029842029355546 114498221032276022 118717536940526826 325183800475723070)) (.seq (.w4 97465927082906370 102677977182963342 96764580293576318 79449922149877342) (.w4 349523315468470194 317865171901680162 369508781825270522 179236751931051246))) (.seq (.seq (.w4 304207485140014050 335876873018346070 96343643673798410 78181575406323982) (.w4 58337473577814830 37509519314196802 96764580460825314 69315637577320030)) (.seq (.w4 117456100637607534 118295071116567382 363458984330766598 62280747655827482) (.w4 227648615023186678 62320321501405622 335454179442108553 174306942036937910)))) (.seq (.seq (.seq (.w4 253962367743886710 28780818751489434 277043375803270362 311108084478443526) (.w4 36245416011309790 214554316079178578 46944849641414078 313072443481851010)) (.seq (.w4 170935293926777686 170791859433575166 57774506413459666 57211539305732418) (.w4 288306472344954574 369513222871523766 281967818005841643 150240762996916226))) (.seq (.seq (.w4 82129621022610630 325183800207680026 62281018080169998 170930904665885218) (.w4 118295071116566562 57774506413459666 349523298288077502 227651685762929878)) (.seq (.w4 62322799514427830 223421860290568021 187111669843558410 53415423890627630) (.seq (.w4 494189970785286 291545904322648018 324615077820958006 93101059129285790) (.w4 82124389937909038 184301369858794438 362056803113313110 62280391022415486)))))) (.seq (.seq (.seq (.seq (.w4 288304273423540662 170791859433575162 57916858818956578 58337473577813610) (.w4 349523324058667770 288347205813081302 238347382823526173 116178798804927702)) (.seq (.w4 253402493116818962 114773932386362626 57774506424867434 349523332648863846) (.w4 37512169469842646 119560106488959194 151646535733807250 116465483691008034))) (.seq (.seq (.w4 116748624119179526 289437685277199630 369509885840262186 356702263238502443) (.w4 124206810257494246 79449922307693162 151787655443056318 149677490826315490)) (.seq (.w4 170789570255068918 57915561772392482 369517054222861930 227650234292013127) (.w4 331370984099744034 349523315468470542 353185359418430678 289431272757069538)))) (.seq (.seq (.seq (.w4 74566961051930622 149682292655328713 56513577199672474 136447269287298358) (.w4 57774506424867434 37515339061995214 119560106488959194 170789570080607146)) (.seq (.w4 275882937151594530 288445071166866582 267901284586426594 315463146727870694) (.w4 265088673897980610 119567274918611014 100701012476895266 96763966112728686))) (.seq (.seq (.w4 187684107326391902 151786526068509906 74559294535309610 55099540612391013) (.w4 211349162229802 258331547865383002 240173778930697514 289431865494936798)) (.seq (.w4 774736941613110 494103816904218 226658869764234654 22345630472016630) (.seq (.w4 39062240302927737 203017737661784982 195980236149295118 152218479348884546) (.w4 82267111544521338 110833261087362238 58479684198139502 58055990007629434))))))) (.seq (.seq (.seq (.seq (.seq (.w4 184300373392041678 179234656931091578 101265018828432326 118296776285163302) (.w4 74530423716648150 369515108436218070 117589734370484507 302523668913526070)) (.seq (.w4 360921359997538462 49900538625856958 266767932800303398 237921940461919770) (.w4 57774506405464274 40747027074328270 151786525934166018 118721904865515818))) (.seq (.seq (.w4 289431272699405338 298198830048546598 105204148126420029 298156060940895798) (.w4 57916858855135530 144049451779425898 74530423733160766 298196386212155606)) (.seq (.w4 43144013812932845 80864203579528918 152068288592157490 40749230439342362) (.w4 226662357153423362 74530423716646178 298196386212155606 252694360063934885)))) (.seq (.seq (.seq (.w4 282964031242967838 49052609178567894 265079061625117302 255229902844402730) (.w4 318281354095563522 44825562218037654 40751699824412042 271130794948493466)) (.seq (.w4 116461416382014202 185143479591403675 114497534052340934 32159613556035702) (.w4 240176158345071890 61572816555025102 63967613073426722 59042758744803598))) (.seq (.seq (.w4 118721904808625758 68337763774439174 115626513288988270 101124281380310226) (.w4 494103808901746 187678657253023186 226658869873542278 313075187953765666)) (.seq (.w4 74530423747453210 369515108436218070 117591880866434286 2332693712669942) (.seq (.w4 170788552154879422 57774506405464274 315042012399740622 235074378403095382) (.w4 5423034057164250 257768297089408774 118721170609349462 37508815134729158)))))) (.seq (.seq (.seq (.seq (.w4 226666557737734362 288306472344949494 71698294278215 137152833807516282) (.w4 81564635357185750 187684107326916206 226658869674450946 114775070438658806)) (.seq (.w4 43566697903139078 61442378375692290 298156490236961070 226658869779827902) (.w4 74524183103742430 365428537261102198 57916549775822034 170792203086923370))) (.seq (.seq (.w4 116471050143075618 256643362647288070 214276388810723354 343056726936723034) (.w4 119567274675087506 109425821926891554 57774506442688190 57211539305732418)) (.seq (.w4 37515338994750678 91418308187461930 118295483291733350 298198830061266638) (.seq (.w4 245977035569830733 245942946367344409 71570224828850642 184305050611422422) (.w4 179098940205372538 57774506450822086 57211539305732418 298162292712875726))))) (.seq (.seq (.seq (.w4 114773696024087910 229200226689198342 71570225010511614 179235636321781934) (.w4 57922575646528482 288304269242074730 369509885666331174 344037022140173550)) (.seq (.w4 82122865181790234 256640786669440246 266767924251657610 298162292902792494) (.w4 170929362627142110 57774506405464274 74529298432206542 118295071116559402))) (.seq (.seq (.w4 298198830061261942 44691804037390165 244956066177426102 118293361618388278) (.w4 170792203030958846 116463920223683718 2330142427094143 170788552241778486)) (.seq (.w4 261287747008307234 228772534815490114 170788552278221102 57774506424868898) (.seq (.w4 331652608496216326 137012538449265274 325177589703706222 256644106530000062) (.w4 278372634 0 0 0))))))))
def a13 : List (Nat × Nat) := [(2048,72542928496046318373158940),(158,1471301988853172852543741423038942404851431547478036684816),(38,153825244086824919656228115581296724647952),(529,72542928739274234228375598),(1747,1025080548854740106025565896849),(2118,344405636362817278185395798936468064682014),(1823,2372491687515764632840487799449619831021775200688042917917),(2123,717038899814625410096876279399845175130108510212839672017036113248295391695454237)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 187682239240669253 118295071116568270 296605572320962822 80864203312797398) (.w4 237920334028413746 27128295527224054 114772248813309973 298160201256471854)) (.seq (.w4 349527279937849414 298894850973702442 27132362848538077 117586457143611573) (.w4 118292365359781062 57774506422899446 369516109112092366 261288379508527126))) (.seq (.seq (.w4 298862032994762818 774071227975050 325177589902417310 170930904712944766) (.w4 349523315468469950 288301988396471510 170791859198953542 91417912095378722)) (.seq (.w4 72701750250809606 325887633863152546 304628185576180550 154323374335400294) (.w4 55950983621709846 298156060657780302 170791859385603194 71567501816301174)))) (.seq (.seq (.seq (.w4 99292061172698190 58337473577815006 227503904474203966 349523298288077502) (.w4 298198829958892834 182050635005240209 4018240535858350 4293573619816162)) (.seq (.w4 114633121897447430 150105041816069986 261282696993776022 195840014250606658) (.w4 136588238894729810 298160012109621002 96625118515368706 60730715232863874))) (.seq (.seq (.w4 57915862379202454 57211539286853226 349523332648864614 288301988396471510) (.w4 170791859198953542 352169480543210786 114773301023935718 105068835188184162)) (.seq (.w4 79449960950859922 57774506405464334 349523332648863846 369509829838836858) (.seq (.w4 205270946116705231 28640244507018538 114495549899345086 250452284362657070) (.w4 91418308163471646 57774506405465446 318280104208312014 44825996015772354)))))) (.seq (.seq (.seq (.seq (.w4 315049064628946314 40752601941873402 170791859198959618 116465900340317474) (.w4 9788416458205446 117586173883263034 124912864181425890 77201403851246778)) (.seq (.w4 116745399595372842 271983315884383026 119565281960338182 57359359264099618) (.w4 57774506424862298 313080256022521550 494103816905546 40748719410060754))) (.seq (.seq (.w4 202003181763494954 9504270873854606 139967020699419398 114494368777053502) (.w4 32159613672296582 174308694512569618 313500084906167630 114773970821907754)) (.seq (.w4 318278068395642066 49892545596555706 322219723232706574 774917336538270) (.w4 317865541083012634 170934477917461454 226666824177878058 369512003125973750)))) (.seq (.seq (.seq (.w4 174171207330794734 2330258352442846 117597228916216606 223852203042874686) (.w4 179237057905628606 325183800283173858 60730650967614282 349523315468470446)) (.seq (.w4 318281414135188690 268597511604994674 298158096578847482 226658869873542278) (.w4 369509829872521974 209352479575677903 369509116882919430 119846039654274879))) (.seq (.seq (.w4 46943427951928146 365431277421537082 351643315879616526 22026939726761994) (.w4 313078739900891150 298155897689809750 237925556824114218 110833845223623718)) (.seq (.w4 58479559644087918 57493022872503930 57211539305732418 40747027074328270) (.seq (.w4 118295071116566530 183559827454625862 221742399173106510 109425821817702950) (.w4 325176473025054398 81564356271346658 369516942281999982 191334219850752283))))))) (.seq (.seq (.seq (.seq (.seq (.w4 331655688929874206 53975010842975054 253821239217684766 150238160287242710) (.w4 115484208227230162 57211539305732418 187677050852934790 325177589809094658)) (.seq (.w4 57915965519108454 144610043795801706 289431856835793158 247496104469309702) (.w4 124624194844566086 38632451300334686 171215746883066926 226658968564077306))) (.seq (.seq (.w4 154038072513465646 96763966166475034 304630878475978334 57915965519108454) (.w4 153337103808661098 96902173880950818 255555371186328310 153906564674692973)) (.seq (.w4 120965569953468702 176845753150151774 92959003296343066 226664985765812582) (.w4 57916858811615502 102671259875346026 57633992253179518 57353479506691682)))) (.seq (.seq (.seq (.w4 115478719441077850 184440891637964802 289431856835793158 118436941249227014) (.w4 191758420820827726 196406065035942874 118295311534991158 184304573760869110)) (.seq (.w4 41731454991011030 9789889632381190 275361951905811650 361625214730044206) (.w4 335451426439761078 118299782784688594 153334737063716558 41731171680326390))) (.seq (.seq (.w4 61578253203384582 361631515650362550 256644119470219282 226664985750866470) (.w4 109425886203809058 57916450817771198 57211539305727594 288304269091350222)) (.seq (.w4 184442102884010054 289431856835793158 236195794364073698 226102864757329170) (.seq (.w4 170789621597411602 265050776228012066 9359109809047002 270287525355258142) (.w4 29211621132540974 304629916489941214 115480325543502874 154046013747954822)))))) (.seq (.seq (.seq (.seq (.w4 124597159441142518 119563396478731990 57774506424869330 288301988463716046) (.w4 289431324279773482 61997137940384030 96902972770160922 62845633574840582)) (.seq (.w4 88458951229514890 228912611069859466 226097234216166426 97463199709333206) (.w4 76492588059135054 58478735052180446 57353479506691706 184440088735188570))) (.seq (.seq (.w4 144610979859859742 369515108436218118 1625308258666199 238066693725159426) (.w4 307159639455369730 61576454628901934 56370069366311510 154046477574276654)) (.seq (.w4 82122216496106314 115477383470977038 57493022957051906 226664985797928654) (.seq (.w4 369509829872521974 97041464195585239 59464593254847770 92114732956059230) (.w4 184299351044458162 289431856886781050 309104530660984974 81285415078659858))))) (.seq (.seq (.seq (.w4 341932217633581318 148271589226781774 171071633612937914 171211928609821742) (.w4 144053102445662422 43847692749705974 39759704112825890 261421256862663762)) (.seq (.w4 152181561129897286 103372061315374778 57635912144456434 43848878126342814) (.w4 261002239894290442 97182407831002374 289431272851574086 321798618729225762))) (.seq (.seq (.w4 170789338094831278 349953936640157958 185286562093930402 12324479582015034) (.w4 63827953642048730 57634486190278638 60167627843118298 282223000370222202)) (.seq (.w4 46515185193911754 299850214993108014 308008561105116238 60167786968589510) (.seq (.w4 237921944756620478 156435269721459890 151650272292442882 321799877297250338) (.w4 288329510 0 0 0))))))))
def a14 : List (Nat × Nat) := [(1823,77380587440192651195924557),(1487,694260444273199662476989266901838660640943),(2118,5132053807032482188762884657610890),(1333,8855337951177529098286),(2286,5131944863774483187445374931959836),(2215,8742302900071421324396225748910220),(2130,175118498573109671171312636308656522148351402972528669),(2199,12706080052542778636637558235602824719334646839462445158072350)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 116465483845144573 12463240540825862 103945889281838370 360500783958526894) (.w4 261282937728601454 151649039728976826 171211928709960438 73541996227045638)) (.seq (.w4 178669413643259490 82122676108987682 368841327036796094 299287995044013129) (.w4 326024050580852322 81420247186346742 77056281297094246 331272139824760494))) (.seq (.seq (.w4 331227901558328929 369509065417238770 78892603033954547 57352942513358926) (.w4 92957504309104138 115763243639704958 77056564614860066 353186179832154398)) (.seq (.w4 369509829860199306 96619285881464007 82123161610426746 110552626990262534) (.w4 82123165793197850 215225805519915946 118996894507273582 82131111479413434)))) (.seq (.seq (.seq (.w4 273209998614662058 109709057670710418 353181911681770 313920373034517622) (.w4 97189073575419130 170790394691528502 171211928609824802 77057385047327786)) (.seq (.w4 331272139996468342 216390071032162013 52181359484405566 25826521244704625) (.w4 198377905947610818 257484490029731438 126460718615305354 115758789751148234))) (.seq (.seq (.w4 119843647231821258 92963216430278478 37511765620101882 368808212566580770) (.w4 57634937167480926 82127585406035842 187682887587533946 369509885755988266)) (.seq (.w4 39063765055482099 112383018485220074 324192908474524282 118293546431489586) (.seq (.w4 369509065293107958 105208034175978734 298543407943584342 126878855232030262) (.w4 115758819766510478 318709072650246302 57915892467436574 318569280253658718)))))) (.seq (.seq (.seq (.seq (.w4 368806541808705850 331236538722748682 156435269773759230 77062057804108546) (.w4 226663452623440158 184442102859502326 87331379593062662 341924659463130482)) (.seq (.w4 12316237718038058 125048889851972826 345589451904322606 170787779287914874) (.w4 181908750808847098 82122676202701866 171211928683742342 261000878444841674))) (.seq (.seq (.w4 322364622385783514 353186351397540822 44684163341681886 261421256862663786) (.w4 352171615141956934 57361622622865670 115756960055627286 60166983779162058)) (.seq (.w4 43850961312223034 177119492838850570 105070372923317498 170790394691528502) (.seq (.w4 77057385047327786 261284775857948958 98351596584374622 254806895805932077) (.w4 38632442701221302 352503018624518 344041404065189270 156435265416398122))))) (.seq (.seq (.seq (.w4 77062057753907970 226661541126804694 116471548160840438 276760290219165207) (.w4 54825229859226878 72835466354433162 119843647182408922 92963216430278478)) (.seq (.w4 261284771463103530 96196373405307230 355856498171383446 82127585406028522) (.w4 309560388567110778 187677050800904490 58768648518871302 326020331071018134))) (.seq (.seq (.w4 82122676057735518 352242025473971322 21604623993346729 281272866287197434) (.w4 221595326611004494 114354429980645538 261287430145512494 257062247483511134)) (.seq (.w4 226664985690571818 369509829872521974 276760290219169955 294817831877149950) (.seq (.w4 641064712216249 240168534636430410 119846967186890582 55953900016310434) (.w4 131380036867657530 57633949319366922 331233652542613378 181769727012312186))))))) (.seq (.seq (.seq (.seq (.seq (.w4 91410143455023454 187682887578885666 116463881693108522 109293523062466822) (.w4 60308219288426574 92959617243880994 60176513311680774 355999525044817362)) (.seq (.w4 237925556973408042 91410143455023454 170791859338814046 220580938248293666) (.w4 77625751006153502 59468231169476246 318701801223161622 114352711912334526))) (.seq (.seq (.w4 61859754858449446 369508322296137394 118300637443033835 100144697212643590) (.w4 91418724845684318 201854335376885426 26111174540854810 95072591066891522)) (.seq (.w4 324193161903934586 100419528789531562 57352293921261486 171217129945637770) (.w4 339812871271289594 118298885003219870 144472660436520574 83250457161179170)))) (.seq (.seq (.seq (.w4 369509829874881270 47363407060437647 118720036685940010 171071633571121806) (.w4 181908750818154498 61855270900404574 52146802202578338 184438318968283350)) (.seq (.w4 130536225977736958 116323144315244554 369511487898716310 118300951058745999) (.w4 289431053761452650 59296759955525246 57352341432896198 369508116176904410))) (.seq (.seq (.w4 257067521773051079 259170986175431022 138707886662288950 295761423172831550) (.w4 67064413350338302 237920707703015430 37511765620102162 184439268181088554)) (.seq (.w4 289431856880092894 143176303200376022 301118291077962174 120542915312559658) (.seq (.w4 203721897543535982 39764299926935526 109565472604096034 635133383609006) (.w4 57352285348102154 176982796864783614 79167257488069550 322367195222713050)))))) (.seq (.seq (.seq (.seq (.w4 353183692799415474 118295311534983326 120687621238101042 170789351074761254) (.w4 39937816750399522 261420634141951217 50736648704039466 208784066257421694)) (.seq (.w4 322085058707136314 117738116787930962 70863492413989458 156435243950876462) (.w4 184442102784267010 60174109006694110 55947272710195526 71048523843047450))) (.seq (.seq (.w4 202035740516618213 340796298470041794 112387498143449098 177264267711677762) (.w4 324198577736060126 225252761907964050 100419528789534134 57352293957569214)) (.seq (.w4 67775076004469698 143630387265999750 185285329701766710 107037502120335302) (.seq (.w4 71427211046357974 57633949309929326 72832868163594114 261282894546667846) (.w4 61865217992754310 144471152989508730 170935126473254086 114356470200472318))))) (.seq (.seq (.seq (.w4 187678214747395118 170791859198956290 309598566554733858 190075008295569049) (.w4 118293507627885550 60308365524406486 369511487742871410 117735492833550555)) (.seq (.w4 116747863959900918 281266033069329626 59748864332993694 57633768927070474) (.w4 2754184585614938 291678446764363054 52707827969498118 254387487845062494))) (.seq (.seq (.w4 117588969776554990 132224917137333446 156435265363710714 184299905007031042) (.w4 271421079034729594 40607161361304866 170789582883980598 149648165844756742)) (.seq (.w4 97182442136871266 289431272740162886 82262898094834998 144049460292947402) (.seq (.w4 294742284577215222 308008638535894338 267475387013341514 152075139064996058) (.w4 295940381600583462 0 0 0))))))))
def a15 : List (Nat × Nat) := [(1856,4169401052155357569031),(1630,12053494435334311818587265026253683157619354056962757494439982),(933,129968934380401465635225739),(389,2636167723785843030089966904869357921820208332782518517776),(2502,1449270754178304400178488780027201255889104627504343638263197413384208),(1576,2636071941352591250271047056392218561546533611230567055389),(2094,37221203453863589386472277982163763229),(2529,4178681518341684813202151114514571),(698,42041034330625909816935910093993631772),(1983,581894387754712079108290994253),(370,2821362809962912169077232278423625622443212939),(1841,318538693350496128486371059181464593719324),(2199,626470202806785875426645753886),(2102,12656010367213358183821862397616691876670709000158882069594142)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 237925556775100633 295947030110737142 240179632849624021 171071633440573462) (.w4 226658951244357666 91729212231193334 365287615026891421 276342123680042334)) (.seq (.w4 229476106252784886 133068727664183854 13722573019092250 96055154761991558) (.w4 57632012219518122 44966853832672862 353470751212635382 105067516770065658))) (.seq (.seq (.w4 170929328511191754 171211928661988094 82122676202701866 187682887777978962) (.w4 369509885755988266 185424125733013151 72841780207879782 184438984674838190)) (.seq (.w4 351495735425476870 6968981921925786 96197545877638362 188800665696274698) (.w4 276339396321676638 41165726081950634 44685524905428086 237921940545936634)))) (.seq (.seq (.seq (.w4 118298141966145834 184298247289505934 369509962992915578 91270307991683271) (.w4 91736934543990306 366835851897022337 114495287843300098 77058999847949358)) (.seq (.w4 175053527616394362 349947310361745741 118293718318127010 351538338052641526) (.w4 115203012464682717 220896655908739926 57352942514015118 67770776746788826))) (.seq (.seq (.w4 81427832032135426 66922855479052418 175017196503893822 184442102825814158) (.w4 91694182491687506 118298142110716662 76320245034723590 76633840971491066)) (.seq (.w4 119417517780567698 298725448736378478 114498513278805554 115764643916618890) (.seq (.w4 170925892445606766 171211928661988094 184438984674837546 40611048538574206) (.w4 59605124613604662 118295586512642266 7012966770610934 229474959503729249)))))) (.seq (.seq (.seq (.seq (.w4 271415456875875990 133182300849637518 133076746368123078 237918543286962734) (.w4 226667172052403242 118295586554319606 231871924953843359 150522671680658510)) (.seq (.w4 325602237472906810 95637709779307038 120411321659100314 170929367157121210) (.w4 181908750871106302 92959617331564894 97184447863260294 322364618164346106))) (.seq (.seq (.w4 353186351397540822 44684163331064598 261421256862663786 147115797528120646) (.w4 243409413967649210 60174791879366914 46940670504413398 325603831017966922)) (.seq (.w4 271413391171588862 171211928683742342 79168447278946602 57353994753084074) (.w4 103655997328531226 105071321957600266 81699888026028318 21884986575755622)))) (.seq (.seq (.seq (.w4 44684163305773846 77057264646823174 21923418240914646 179513915830380253) (.w4 110271182994347810 154603942885526342 120965595723662902 110973504647266926)) (.seq (.w4 81701060539254390 105067516855781646 184298247186488866 261288594187815506) (.w4 171212882068833950 369509885755988266 67626122285455719 118715604153738154))) (.seq (.seq (.w4 37514505954728946 184298092606070306 124906245388440698 170790167092600066) (.w4 50040982943148294 366833936395339146 35546019126249738 38640186764365102)) (.seq (.w4 282257655043787994 56513873394074946 309696655025833270 59610300138333234) (.seq (.w4 237921944756619858 37511765620102190 295903075452263970 170791859338814046) (.w4 116465900340317474 57359074619009286 115760726965029450 120832675061242102))))))) (.seq (.seq (.seq (.seq (.seq (.w4 91270767470906658 79173995353319686 205274176023889502 224832323326773846) (.w4 55241003975121970 74502700467590 44404290363129866 261427849881257206)) (.seq (.w4 171071633445030826 46937191499505698 184305321053455942 82129457999974170) (.w4 271416199866812558 116471548209728802 220754264717040931 326864566978153358))) (.seq (.seq (.w4 60308799325281570 118298141966143074 116471548127152270 115760048152419619) (.w4 312651261802384734 250725585816722782 92396912294698778 251710361702301706)) (.seq (.w4 353183933464255738 37515373406260550 137009669386995998 295902388430118146) (.w4 187678214799565406 118295071116563202 282498793105198318 352199750261476686)))) (.seq (.seq (.seq (.w4 63826750999957142 60168744767129190 137015953123776550 156436979120932510) (.w4 82122676202705666 226663452623446234 59648787237376758 356041937688536965)) (.seq (.w4 261282946086283489 59606494915792570 171211928661991458 187682887777977386) (.w4 369509885755988266 97604950943893151 145030641073718594 191614092786341654))) (.seq (.seq (.w4 332636676627046078 71427245401377718 220607771839505630 171071633537573730) (.w4 156435269721463402 56507533981192962 184438319158595606 72277219579466638)) (.seq (.w4 144471152875472754 59606309985656866 170791859452322010 369509829937138978) (.seq (.w4 41173702022696747 171071633576762718 46937097134739806 262803314099684934) (.w4 368241083759526898 156434938998889542 56507533981192962 97605105532709091)))))) (.seq (.seq (.seq (.seq (.w4 58203075456992634 93249518985225142 368244064588598086 83530239926407014) (.w4 116324909404458230 279161834267939742 60308799113856882 295901714097442430)) (.seq (.w4 135039507886838902 40608492998955018 59606748039939382 118295071116567134) (.w4 185291611974248710 143624670684587798 119558865122827250 144468919541370146))) (.seq (.seq (.w4 144890968734900258 261282894558463662 170789063299764574 21751270566766854) (.w4 252279822743568390 181908424259214322 56507533984072746 118295071116565762)) (.seq (.w4 110558961897409774 299564127062402526 170789350960729378 33117637391360034) (.seq (.w4 8098502311871106 174444960813227054 33567529726443522 218281062236778) (.w4 252279822748553242 117446325472658754 83529922312347970 136593706169992878))))) (.seq (.seq (.seq (.w4 144890483403589190 309561135861796606 226662945688192042 181908750759695094) (.w4 116465496616538462 279155605538580742 153337103606810630 124596893078590198)) (.seq (.w4 4438919746356910 44685902752319690 353186720898031386 153338718536535366) (.w4 144610275470286882 59641065120142070 79167790091541397 257905138988944714))) (.seq (.seq (.w4 70375426434286 309700108067082526 37647658241824086 91410817909067222) (.w4 180784564593955578 171211928609821742 77062057988526342 295901812746684702)) (.seq (.w4 309556737894453038 118295071116563670 325562815274487022 27233393369876014) (.seq (.w4 198658410249655854 66780786496177086 114068625566926610 115334382541147146) (.w4 44687101187786334 300730004701783850 0 0))))))))
def a16 : List (Nat × Nat) := [(2316,579418507417954455520164298891),(651,38884117840636734618861427020182675484),(2200,23295358739312487607306802766786304274066066505774),(2529,510092958781943939776191373451),(2199,72542928383456327688896542),(2102,4868273539229242926837720307834908),(423,76473413428542936852054046),(2136,426081097843186525703719371526170298855749587672039361374103078213926416373650472982624241106582878197399333641502405086896485472760547298639882)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 261008901626996541 353183692885531910 60167499221110086 59607027409292758) (.w4 77056281074540762 151789794397462050 226666557884797190 187676930492928758)) (.seq (.w4 109116186045910254 322365434369477702 178677019784317934 369509958783012130) (.w4 80714871660515119 265223428310112022 187254761159860970 197809028907738030))) (.seq (.seq (.w4 79166948267329134 175994288678577086 136734379450371278 171211928599595578) (.w4 271421959396723926 184442102821096738 116471548106836910 11892328766281207)) (.seq (.w4 261429512022721782 156435269821731582 313080157165654786 246227109132602606) (.w4 104077011362322270 367537701039179978 156435265535943754 271421959655199490)))) (.seq (.seq (.seq (.w4 60314846501734542 46939562497606786 369509924410691810 124201196719483087) (.w4 37511752698235170 132194028874834682 118296776229066230 152216426397766870)) (.seq (.w4 197851171327644406 331931829503461641 124204482157938350 11337341687503814) (.w4 271421959521243486 105206901172014370 170789570238025958 105247733547868194))) (.seq (.seq (.w4 152078072518745045 207802112167843318 187677050800904490 218217540001309278) (.w4 105070162353786074 118295311534984074 171211928609821430 91411504871973570)) (.seq (.w4 148938654427326726 95209892402894342 344884806816432726 289148702738555614) (.seq (.w4 69175428613475334 115336121960302794 299286178474304446 81420646489589426) (.w4 184439685014160998 156434934703789174 315042012399866626 271421959471178434)))))) (.seq (.seq (.seq (.seq (.w4 120684902449876258 105099273858910758 355017205741324565 367680486483798278) (.w4 367720705459686690 369794431577033389 369834211547482398 57354183745149081)) (.seq (.w4 73263369892077762 38913917678332174 314060960393790530 114771784925256834) (.w4 111536300245723346 105070785120242262 216250411769729786 171211928609821742))) (.seq (.seq (.w4 318287444234800342 118298141966145834 105106995942459534 176842282932182569) (.w4 57634082594825434 221592272855436470 49476556630201178 117726911176836098)) (.seq (.w4 250169125557699882 40743848867078134 170928469286653138 37510069121782110) (.w4 309561818815472378 118298141966145834 207801407844845710 133035318243174662)))) (.seq (.seq (.seq (.w4 115760237085661242 178669890335611862 156435269711236386 218252214496596738) (.w4 104082109524284985 299288244102564042 118298141863250466 116471548127152270)) (.seq (.w4 117593874838362243 57642131493293238 46939961951979786 220750811500971138) (.w4 171211928609690746 271421800741405738 207801407767910458 226663452623440014))) (.seq (.seq (.w4 218259936613831414 240170274189156585 73536001284318050 114356946788220934) (.w4 171211928609821742 82122676243334186 309555634265983574 46939562497606786)) (.seq (.w4 187675281213165838 170791601589520930 369509829955887138 79308909819891155) (.seq (.w4 81512316343922 38359420356857734 253827913868182102 124482671667521098) (.w4 46937792993494490 153619016633222274 289431861243749706 171211928609691650))))))) (.seq (.seq (.seq (.seq (.seq (.w4 318287444234800342 118295071116567134 207801407844845710 218252214496594858) (.w4 153616727500727513 35965603093482678 119843290813765786 21604306167732906)) (.seq (.w4 46517332641651870 250169125738843462 40743848867078134 207801407767910458) (.w4 289431861293287566 37511765649199454 226667172073251578 116471548160840438))) (.seq (.seq (.w4 105098917159802643 138697776430256101 127441315451051934 73262888855217738) (.w4 180787029952367834 318287444234800342 96056739649098874 118291970155679138)) (.seq (.w4 57353479428966602 289431053708240754 369511487911301146 11895880762562719) (.w4 96764120792111262 355293539625928622 171211928550575018 289431053880067114)))) (.seq (.seq (.seq (.w4 91270101883490330 369511487753883262 142781805013014687 186971503818646602) (.w4 61152682869990242 144891084765466018 57634937151096466 289431053758441346)) (.seq (.w4 369511487753882146 73255054661027599 50462101363301570 138696796962359746) (.w4 38359420220149722 257347991754572374 11901902306745390 355856498185144078))) (.seq (.seq (.w4 156435265416532730 145039596069393154 289431053758440130 40607161411111458) (.w4 46943603899829574 170791708975113046 11902841716189446 170788504872357282)) (.seq (.w4 340800244474161414 95633157085924902 314198193041909846 144052080059026530) (.seq (.w4 144858487271395354 119843286491666970 21604533800999594 32158518476738534) (.w4 122797107208064274 287886166986662622 221733156307410178 207803310474727038)))))) (.seq (.seq (.seq (.seq (.w4 37516155227415234 170791859433575162 171212882068835618 264209164265792094) (.w4 131381978133897950 115336121982198626 331937275772733030 184441703463064314)) (.seq (.w4 299287990786001442 271414086763219086 132789430452818182 296437920485806838) (.w4 318703845683824222 41309985453972758 196407130357825774 318563890062363974))) (.seq (.seq (.w4 132787660741747002 153338718536536830 118298141883572258 369511487754406030) (.w4 59322618776424127 317999874964395166 264237454117118422 154186854490247342)) (.seq (.w4 331931125150977686 271556632472389294 77057827186745334 184301369632431650) (.seq (.w4 318282509423808526 187676930528453214 226666557755691778 187719901640725238) (.w4 238204338952537265 128286887230383090 212165455318950198 100141154962967574))))) (.seq (.seq (.seq (.w4 153055190505556986 328555461171030294 176421702577755730 316448244760511702) (.w4 37515695423162134 132507955365615914 316598212258766882 57916815859847938)) (.seq (.w4 58055990007629418 258464403846538958 119561712898608430 42478813707182506) (.w4 315470117488760953 307159931262144762 363176883403427158 171210326643382118))) (.seq (.seq (.w4 316448244762743542 153202370470413354 369511887321244354 40604197837380331) (.w4 42441967249199358 302516998672813094 316590743250734382 171217821417939998)) (.seq (.w4 132507955365615914 128248332441428002 189928773367962538 139683724591302578) (.seq (.w4 324902565806023162 170788590936984878 316448244718310298 156435235248609282) (.w4 132507156458443522 330146239917400098 242456150450966401 0))))))))
def a17 : List (Nat × Nat) := [(971,5172640918530811529665814065143885),(1781,2819534742001368961100908620791839),(2522,631420452028423702319002411150),(2627,42374274320413906762073422676733558848),(746,631425893264536635223988854861),(1333,1080973866899603502),(301,4868276014807089948104724637548572),(2345,2821370977736517544256954996347242509853261852),(1722,2623786531003132394139785777830693889063354936188404596753)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 71993343700442897 64676227010071770 57915226731382706 323347435460954966) (.w4 176417253016937486 37516197880725622 156433328386021674 124343411427185410)) (.seq (.w4 57633949288700330 289430688820437326 72025964095411306 225253882832033345) (.w4 149963479796090790 190071460717205374 57915901031810722 118721986665843446))) (.seq (.seq (.w4 237920334096047354 70495740826358 77058999847953186 63831505568728754) (.w4 132514372167075430 183882361279022210 200907026475886854 291682926656037498)) (.seq (.w4 211603390078983874 79448135567217610 320251777652819566 56511584402875366) (.w4 71991896108500278 184160391708742394 53692891599414062 226658869899755522)))) (.seq (.seq (.seq (.w4 60308365365023478 171211928609820342 63825746117070286 183882361415861862) (.w4 74065301304977670 100142074075612970 291645230904707642 146861538483832282)) (.seq (.w4 57915901031817850 323348642314259294 314340828835947206 315041230949262922) (.w4 124343768119845686 156436772862494386 289431869753853110 74381710534711914))) (.seq (.seq (.w4 226658869884421734 116471548160840438 369509138582636611 231022294405515883) (.w4 82262988522982618 184582861828327118 299983715294316310 302940306420206894)) (.seq (.w4 302515298136428798 49470371834958594 226667386819903490 144336222284352802) (.seq (.w4 187679052366160686 81983848705403142 28646699827009718 12462820682960142) (.w4 93806112333565118 4161426184544674 40747026908643478 57211539287516190)))))) (.seq (.seq (.seq (.seq (.w4 370073896504075982 74384987705245758 71878460116998 118296776302338850) (.w4 303224530305880822 273349258634269910 5421981855583422 315041213765721818)) (.seq (.w4 153055190476858166 302516981420992790 57213437663055150 349530806140478246) (.w4 316448244760515330 118295071116559402 183877933094472914 370115686613852194))) (.seq (.seq (.w4 156436773034069453 171211559142500630 118295071116566562 299983715277935722) (.w4 95881819848905942 108863284136053118 192039358843920878 107878967860728938)) (.seq (.w4 82123114110067742 57774506422897546 369515529255855822 186274407807814894) (.w4 185008261153492586 57633949420426366 57352882370847054 103937425057187418)))) (.seq (.seq (.seq (.w4 372297136106316202 115763853593086546 299983715308081910 68998425542330654) (.w4 21044367246297094 85499894874051894 108864138974660994 100141154747621870)) (.seq (.w4 103937927316318486 237925556777323046 316448244760515690 299983715308078870) (.w4 118295071116559402 119566158189758750 69315637806434450 349523315468471334))) (.seq (.seq (.w4 80829797722426606 74416186109658694 108019378910209281 120833014633139110) (.w4 72272391884183502 138277367681982834 237925557009583850 96196558100698006)) (.seq (.w4 299983715324464202 58620112466938142 349523324058667770 119566424285317186) (.seq (.w4 118295071116566954 248061111818758406 57633949420426578 225787997684179278) (.w4 273393912204166894 96196558100696354 57211539494995558 77197018649922086))))))) (.seq (.seq (.seq (.seq (.seq (.w4 349523315468470482 116471548333067146 222723365433284959 323775918768980306) (.w4 114496919887481630 91414687467768826 4157367550808834 325317210741473282)) (.seq (.w4 109425821987702930 115626513288988270 225785089991314670 134338702375196914) (.w4 370072754237544798 325318353018619970 62141212753207722 299983715294316310))) (.seq (.seq (.w4 118295071116559402 86353131821312262 189091619671185022 61723415331538950) (.w4 77056281159472238 107314758482372870 324761669485529846 134723596872788230)) (.seq (.w4 279862614054994518 223289012602603554 57352951078389550 323347504180168302) (.w4 67486681778687302 189084545864895790 183878912547292850 65241483086725238)))) (.seq (.seq (.seq (.w4 96196557999638510 231166549597030686 77062929651009302 223318764077386278) (.w4 134193961834848113 241021364919144094 200481194381088962 92967915166964338)) (.seq (.w4 223283987496503002 4157376042442786 75374582248308938 37509476332669058) (.w4 82123934534408490 63831505612378462 62137952882853478 7153704145457158))) (.seq (.seq (.w4 61719494051437225 126174888533362246 49469886605631522 37509025579991042) (.w4 82123934534408490 57633949464465414 369509829937144142 120967223663040715)) (.seq (.w4 200067533141907042 369508781847815290 66365459174823523 68754143727919494) (.seq (.w4 170788474951637046 176420057495445538 65237463168521114 299983715294316398) (.w4 60308799118313758 241023043119458566 21044478734961238 179372027187110582)))))) (.seq (.seq (.seq (.seq (.w4 74804378168660974 57352951078389550 119559509369095790 324902050625692798) (.w4 4157139758162958 106610986333569026 37515695423163466 77058999847946526)) (.seq (.w4 56507340728896034 369511887321239386 246222638145834222 102388290231536530) (.w4 118720036555924454 91270101779686574 118295071116565098 96196557995971482))) (.seq (.seq (.w4 82129479231802530 62135818212673678 369509829937139718 120548236641739951) (.w4 50315277782025010 222158100568805010 46937676907484874 134335816164639874)) (.seq (.w4 289426862006275690 53692861783676010 81418975917965314 226658869884421734) (.seq (.w4 181905709922849526 187677845268664670 224370959124206338 224452386078002274) (.w4 305897236664624713 301960822088341738 213437388417730594 69315186622138566))))) (.seq (.seq (.seq (.w4 102106815234246866 261001321030814558 86346071973759774 176560563152815794) (.w4 82121469153711210 299983715277937066 91418553134942350 300511958723406086)) (.seq (.w4 371617701013687394 289429434452217222 118295071116565098 62142655669146730) (.w4 115625001460369174 174310707684288774 40604197795601366 289431869817949698))) (.seq (.seq (.w4 36099825042920554 187683097955861886 118295071116559402 2501644797152434) (.w4 131241807486722145 114496056594729506 57915901064321878 314340829117483870)) (.seq (.w4 2463269179040518 7116922164152354 156436772862497842 226666557755950822) (.seq (.w4 183878916682879734 63834108203171958 82126052073604710 62174339910537222) (.w4 279581439532803825 372367572270522758 0 0))))))))
def a18 : List (Nat × Nat) := [(458,4639115828676434488752170973038108924888317984),(666,16308061292274042396831),(1025,8855301908636614787118),(528,4612194983465907339341),(2300,691495811287073858613027899976355861340176),(1343,335272682126937267734850426602978630982791513101418526),(613,76472601776371072450773132),(1586,41875550078850754488797347334779551760),(1432,3138886140375377895674279605667330209281128013542189432862),(1594,135409100775832880384696384),(441,72542006046252642211315740),(2645,6800119337912757421676005373222997019909508109340364896443911495554874768986137149464)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 289430177424812373 183878916737012846 115478044868020030 184582900436895534) (.w4 185008583219545878 88881975349913943 91415181381274886 26816759151438086)) (.seq (.w4 92395825532050298 70667415653650 289434670056678178 171216816394928190) (.w4 118719959135356446 303222567395468318 349916606756098814 22309368079915878))) (.seq (.seq (.w4 268886996837926638 238342482306338046 270855126917783790 184160615052151034) (.w4 50455899276518190 96196557999637954 186269358000375874 299983715277935742)) (.seq (.w4 3310833704440970 316597812825101394 119564384065487854 38773193075921662) (.w4 78894724779547694 82126013321907082 60730651016759442 91412522761258606)))) (.seq (.seq (.seq (.w4 144336960912950878 226659621262263338 71698146726646 325318327297450786) (.w4 372359764245681366 138138069202442473 186277428389676598 186409975342368962)) (.seq (.w4 170791859433572902 176560812163665186 57634937151100010 115479513760997710) (.w4 187682694300763878 57774506405464274 349523298288076878 140924773969628398))) (.seq (.seq (.w4 79028611781953610 9644106424195094 126171400987803914 325038913886953962) (.w4 289431861387267930 4157367453160586 316448244723548310 37515695423162134)) (.seq (.w4 40747027033950494 325318327207528594 170791859446418758 316598212089548066) (.seq (.w4 79448208564098262 369516942281999982 114779764000787694 80853852525890890) (.w4 317161544303585338 302516981420992854 57213437663055150 349530806140478246)))))) (.seq (.seq (.seq (.seq (.w4 82126051965473538 62136844609458182 369509885755988266 294781560752875863) (.w4 171073746500920206 49469886598814314 181904348602761218 121386459702431054)) (.seq (.w4 82122676007413582 92959595786864734 184161817612979602 299983715277937066) (.w4 156437692088521834 226666557755959638 369508172015145718 87479027705023726))) (.seq (.seq (.w4 231310486807710162 91411475065146734 122237322659695186 75370545150238754) (.w4 144328800511396106 299983715277937066 156437691985499350 226659621383776598)) (.seq (.w4 122276969555497718 246229403771017449 311947067545684046 241014716240958314) (.w4 102389638888889378 32168384000232894 369936122557695274 317161544303583222)))) (.seq (.seq (.seq (.w4 77061748595166422 62146963590551978 176564011901454622 71878445306986) (.w4 81418975682700066 187682595498298030 118295071116559402 62182062026067974)) (.seq (.w4 352906521393962393 324473971215240750 328553872145850790 130821356002415798) (.w4 176560563054646006 57634181238163222 109425512762515790 91419665291871854))) (.seq (.seq (.w4 74384223019797386 289432256288853294 186594001926693290 85508424500842029) (.w4 241860696031824258 211179751916770226 238345205142719722 191056378156616626)) (.seq (.w4 251992940359390290 214136553203244446 123080905796552726 184160391721720426) (.seq (.w4 49470556469400706 96196115842531330 37515695423163318 109428622318838166) (.w4 74803738198870910 3317997580912222 171071633574395910 146159173846239782))))))) (.seq (.seq (.seq (.seq (.seq (.w4 303222567346833474 115485028556547102 183877658321028230 187677845268668450) (.w4 116463881693108522 83253028667238662 216951204341288814 12462820682957614)) (.seq (.w4 115476352590610526 135329014414644406 4157367550808826 316448244723548310) (.w4 37515695423162498 144329904387463466 187683102532503270 3981528443065090))) (.seq (.seq (.w4 370632371111666202 11337079431438186 232994904255037502 315050421974408074) (.w4 109427857693549366 118721303513860162 325324365916081478 289431869955973546)) (.seq (.w4 9781416505840746 187683097955861718 118295071116559402 186594001681584134) (.w4 240312386055374769 127691421343228902 189927356028754858 98736687596373614)))) (.seq (.seq (.seq (.w4 261001295262452118 170792275887196318 316448244718310298 171211928608774146) (.w4 57633949478882730 328553507044008270 183882361258313734 96618404533610758)) (.seq (.w4 324902522856740934 83253028756498694 259031713406979950 143905690566598754) (.w4 69319868232177646 119566364140570222 56509127489690874 306038128790013238))) (.seq (.seq (.w4 130817336125753350 118297386007467350 183882361295803130 50455899260265262) (.w4 63834108203173366 37515695423162498 246688909310890334 213431766286148197)) (.seq (.w4 369509061067089058 146157490393880499 143061424356792242 219482172734638942) (.seq (.w4 119003104983589862 314340742936595782 344886842630673654 192038143368954194) (.w4 63834108203173078 105485683203835998 37515695423163466 317157154982138930)))))) (.seq (.seq (.seq (.seq (.w4 135328649344656122 226662129658960738 289431856967126306 369508172079764586) (.w4 127729671081731659 193588794020666098 250164641530448198 130816738829868290)) (.seq (.w4 315050421974410826 156437245363168054 37510945193530550 226664985908024066) (.w4 43563864130917110 107032807956611074 369512003295184486 324472892992163847))) (.seq (.seq (.w4 103937927307135170 69315637636434718 116462034752048166 86490510651664646) (.w4 104929884400198914 120966798325913550 91278288080144390 82125712656109282)) (.seq (.w4 96625539334874142 152773380761126530 155975159713567850 12464590147098570) (.w4 2043530514596998 325038913886817786 118295071116565098 70667416310922)))) (.seq (.seq (.seq (.w4 96196557988897570 299983715324464202 289431049433976882 316598212369912938) (.w4 57915901126710486 325079690490873450 307159630623611501 307198306952479790)) (.seq (.w4 197955856570062453 15138112757764854 225818064442983406 274092144855026874) (.w4 30054250680751610 81417562691406730 57774506422896786 258464403817047758))) (.seq (.seq (.w4 119561712898608430 370632834881102250 313359471876440214 9362631433982718) (.w4 2181729607680218 125895543941562690 302525150575272474 145876912953172774)) (.seq (.w4 170791859458736130 289431049433976098 299983715277935722 30367667542234326) (.seq (.w4 369511887259373473 81138660467316931 223002096120436218 151372516808530790) (.w4 244250836751418174 313352303783645286 10584386 0))))))))
def a19 : List (Nat × Nat) := [(1707,76473192072181430015467660),(704,343041848662258382703259097971400123703388),(1516,944964777961366917170599484709302108765323302072883239929179545244767589241454632),(1025,1080926038143795246),(490,35352892217112140803813703520016840625168837722140),(2309,8855153303592806907950),(2182,85738775709545204588427849457469628427),(1584,8600335943922808936381451134943272),(80,3247011800606501788931460210634199181338286807346541555064705454175653143121713725283617236220846296634625676066361453901916599631650722681735700484)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 40743569458004289 125890334200237794 10776337214677530 118721303700635654) (.w4 325324365973620882 171071633493139882 184158613592021290 14144416084861742)) (.seq (.w4 63834108203172454 57634486191458398 152774995419799886 187679052366155782) (.w4 201573624668694790 152774995471832318 85364134067672170 79033087076016514))) (.seq (.seq (.w4 79448427517641890 8797860454670534 354968404689206 253823708859540454) (.w4 118714130957802746 77059163070204310 115617687162393646 11898435966930150)) (.seq (.w4 113792124237975378 71426575371143854 156429845230061374 170791859199087362) (.w4 57633949464467530 21605560362279246 145876913088430082 183882361270898934)))) (.seq (.seq (.seq (.w4 115654585485563094 55666296188637525 183882361387296938 311917678230577966) (.w4 57915226754456406 119566364140571478 116182325098257894 137993470443848290)) (.seq (.w4 37653143037740722 156436772862498890 145879068943779986 81419572729679878) (.w4 63826441753004126 72127537152614 176560790811255118 237925556824380630))) (.seq (.seq (.w4 369509885755988266 207386530110213358 57915591960757942 369509087058527850) (.w4 179794282608755303 211044421838251866 178669413471557278 109425151744087146)) (.seq (.w4 96758786382301906 120693062869255774 211082324617660986 47922105016985677) (.seq (.w4 179097256607027430 322222102487704346 12881390948787226 303509024630574298) (.w4 21606994862080566 171209965912395118 187676999323816698 98027000187651114)))))) (.seq (.seq (.seq (.seq (.w4 96763966112728686 118300525567215198 369511887210745518 183742667518288667) (.w4 69316823101410630 57353479348618862 182898056830879322 49337086182235278)) (.seq (.w4 47643232780488570 352902814804022082 67211455805589470 325183800283171646) (.w4 61433758422734598 37512268094185506 57915660513645686 57493022843012714))) (.seq (.seq (.w4 56507534069409486 183877692801487074 369509885755988266 330671213880444599) (.w4 207378959088423714 171071633493134662 349527163740168226 118295071116559490)) (.seq (.w4 207417600821101878 47647660907627897 325177589744207938 60450541575804678) (.w4 152068095309710918 187682273445225242 136448605091595306 360473541926917226)))) (.seq (.seq (.seq (.w4 60487547108140122 148271421512425725 117306683048660166 177260659910182754) (.w4 148235271939100830 117727886391314226 64850409273888550 220328049174318969)) (.seq (.w4 251990715580879958 289431865494938006 40744647662439666 170789509927082282) (.w4 103234227004281943 185427290998245342 213997177229350034 18089021527099014))) (.seq (.seq (.w4 63968746855137838 57915660545493638 57211539277809258 103938283852203730) (.w4 369511887171031982 151926889847360135 91835736003383370 101550900660347994)) (.seq (.w4 18791347703845094 44544924745793542 327714983313999094 180782829437129778) (.seq (.w4 12318440859178070 289431865494670554 71571929908450518 119560660385859434) (.w4 149684203899524198 60448836763852534 115478182573582482 227505321981322010))))))) (.seq (.seq (.seq (.seq (.seq (.w4 183875274493856446 58055990007631138 109425177514675046 170795608724276846) (.w4 120547874756077830 32448643606973710 2185114256220398 53129658314170235)) (.seq (.w4 275216794004459750 117588974090522698 289431857014187098 327472227505345642) (.w4 275251987888281013 128143697263531093 283516759322338394 257620215269233746))) (.seq (.seq (.w4 187682273481531798 226658968451482666 183736439749674706 331370984332006358) (.w4 100708451478996662 103941896087080146 57211539305732418 58197968759624810)) (.seq (.w4 58337473577813618 349523315468471334 183779251944887030 207096053801881717) (.w4 128145960718501682 288451474735172146 27799285506052326 43558263559233210)))) (.seq (.seq (.seq (.w4 253679569721165046 181768017696728162 278873177952818278 103944747991240862) (.w4 171071633445037878 109424541979843178 57916549573969814 58337473577813610)) (.seq (.w4 227503921654598394 349523298288077502 226667373678234834 183877692564245794) (.w4 349629999525073654 116742345868510854 57211539286854898 183769755738376294))) (.seq (.seq (.w4 253680175358084345 7952160043893514 288027162060982066 49469796587481378) (.w4 302515233367457854 258331449040117138 116606229794329346 61435596639505618)) (.seq (.w4 292104245634469670 128147090547608942 327013387688149342 349523332648864614) (.seq (.w4 118715681506793770 187683089454146586 36075366619747434 7958971923236378) (.w4 281686768272212986 173460374024032374 373027485503261970 214839364505112650)))))) (.seq (.seq (.seq (.seq (.w4 120965716201903034 12318440969938478 187678661414030554 71568352376849450) (.w4 58197968703260270 57353479506691698 61441562421298778 58337473577821262)) (.seq (.w4 325177057184523982 179093666046218022 369509168637481958 352904696115663803) (.w4 352342149753800438 296613493165854058 270852859033490534 37512268094187054))) (.seq (.seq (.w4 184442102859503914 78181858863024338 76492588059134906 65234134450898526) (.w4 61441562364675686 58337473577821262 325177057184523982 179234403534573350)) (.seq (.w4 149642269090325446 292109446841572218 236653219960793094 70435325281494) (.seq (.w4 171215038234435990 115485775918072874 170791859458475142 94796622039813410) (.w4 148240675232748474 16258429064643470 151926696492082406 360500809441943546))))) (.seq (.seq (.seq (.w4 253823193463590254 313498272365614126 118717494095971658 237921940390749210) (.w4 116604619181463850 57356155230688470 369515924646463066 288026526405790343)) (.seq (.w4 303786513866231150 12463821428564686 124201441494113538 187682273481525894) (.w4 118295071116559402 369515924646466666 53552184170154631 170933451389214046))) (.seq (.seq (.w4 108163212152902398 152210692562815906 74387444284202054 171212607156593626) (.w4 46937196029088510 37513801480477490 226663336512652870 128112753147712246)) (.seq (.w4 119418892059612262 118722566480401382 49475534513316890 205697840062727670) (.seq (.w4 344600956635126378 46937097013238578 136455661565576814 183876421338334790) (.w4 102706792206375210 0 0 0))))))))
def a20 : List (Nat × Nat) := [(1333,131946563239982),(153,9334984833841610498186),(1499,2821364167603156363883591452889246269796745240),(2246,4868290870086196200996786153963548),(429,46408052099177387258632414895164723826352714219584),(1389,1557178614757406918570394935522726342843478948802422333466),(1955,1557178614757406918570394935522726342843478948802220908570),(673,5132043903511724936130846565859358),(1809,19084547217886298398898996078066531633581892652292810534920199),(1502,410096997984916225571077144389983233561457953130151965),(729,326705469913073547847674578497498949861405)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 102708909561815833 343895185993436617 206679455141006638 327707243828938230) (.w4 56513577286178518 40746395680965942 349523315468477210 187680701523366650)) (.seq (.w4 136448605091595306 352873717555729514 63265755353391698 183879152904634926) (.w4 117732807161384126 354942557292510 261421347098005734 149677211844680762))) (.seq (.seq (.w4 71432184630937750 57640520608581438 171070027324131330 180779191602187506) (.w4 156435269721461786 136447041568576258 183878740602194490 115764595668265222)) (.seq (.w4 180782915278544638 70833901106434398 101547997052603666 321941649637443182) (.w4 118713533971890186 261005663186126070 77339817867287814 19922113702071530)))) (.seq (.seq (.seq (.w4 118292670326967754 184442102857929470 181767991854696158 67066638174721074) (.w4 170790553621040814 201299893753679086 172755277940195402 118297837107479798)) (.seq (.w4 171211928609688754 5284284024065262 51581460177682434 170935362847704470) (.w4 211327591847938 114352819378002982 171211928609817730 69178807388966126))) (.seq (.seq (.w4 326872950734005118 118293374400138542 183882047666325170 118721753655519494) (.w4 309131201333757366 139410238353506682 49334754073840886 364023820792956234)) (.seq (.w4 39478199113418114 72135700165886338 37513801448099006 181766630239308978) (.seq (.w4 60311238733665330 56507533984075438 187683089674080482 118295071116563562) (.w4 68858018766458094 57360956897305582 318569280263098526 254251960120446254)))))) (.seq (.seq (.seq (.seq (.w4 72131753109300038 330948844623431238 237920759242622834 226658869779827954) (.w4 183877692564639010 181767991854699254 171216803373978674 237499078346778886)) (.seq (.w4 88183201360187466 300968877746227642 139409916166342422 289430254831469102) (.w4 171211928609031902 219071359944366 170788852930381042 237468513432966250))) (.seq (.seq (.w4 111116771946070734 109144110738514166 146720581863803686 91841908072976542) (.w4 103937841443572246 289432097336003274 181060666579032682 44543421666365790)) (.seq (.w4 261001295252233478 136448093889565814 327612965114811498 237495243915074773) (.w4 149678796399116926 296888504172482678 109144106550763526 179090204185266982)))) (.seq (.seq (.seq (.w4 327576277649531838 119839433912683334 12318441079119122 237925556824247514) (.w4 61859754861595890 181767991854829350 124202076974158898 171211928563555586)) (.seq (.w4 44543421665974570 183881493663654618 51018093405738102 316174745533743118) (.w4 128115484745214214 327566794193961102 105063732769917490 294783008180998966))) (.seq (.seq (.w4 183879256096710690 115480334168953906 118295071116559494 352150851886330) (.w4 327612965199217910 350513125041048605 120974872897719278 369509447622661226)) (.seq (.w4 91838282952117231 72553381559602446 273251830320010038 178676079189762234) (.seq (.w4 184296885831671842 124202077036023590 171211928563555586 170790553604135210) (.w4 10064068542795054 316174745533612042 148235040235659626 39196969183943262))))))) (.seq (.seq (.seq (.seq (.seq (.w4 172192469666565690 9359333025321034 288445070914030130 152211212277060406) (.w4 170934675456466518 61855270915743778 40749049997758246 313916327133911338)) (.seq (.w4 10064248729179242 634532067475466 179097638963184894 156435269711504270) (.w4 57915660550738690 365430517240898494 107463047474252582 115484758082653486))) (.seq (.seq (.w4 118295071127047854 22448360652384518 146722080891274126 259735602543011046) (.w4 55952169105297630 237920415924815438 187677050800904490 146692665940053022)) (.seq (.w4 128145071678233018 152212874386153478 295487352865490162 57353591065618578) (.w4 320258129978659810 24700986412305390 502161174626590 44685520610459658)))) (.seq (.seq (.seq (.w4 289431865578953978 184442102784268906 181767991854829350 124202076974158898) (.w4 316171541569543426 183877138667344642 349628663790244598 355857082281560242)) (.seq (.w4 119417517713073370 58763645966550818 496835420824146 317441546204676654) (.w4 60166420989285114 171211928683744714 119561708410837290 369507695338390858))) (.seq (.seq (.w4 118712318644622567 148267942813408911 149676382809819782 171071633475444366) (.w4 124202669610042410 47644864781688066 35539748463645910 71574987943642898)) (.seq (.w4 57633992498677358 128147227776852906 132226480440934750 170789106384439006) (.seq (.w4 184440127236019306 309134146520197382 296156294949831214 149676382669703794) (.w4 89728547922978966 321938754865923858 187679185351156810 136446882770392182)))))) (.seq (.seq (.seq (.seq (.w4 156437692029404846 51020988397982466 118296776018955834 369511887210745518) (.w4 116321598133279051 281686639280852242 63686451810347158 326872641496352366)) (.seq (.w4 183879152904508150 181064295712232570 18930646141568686 170933425617174542) (.w4 369511500650320942 117728685311820707 16264613817550622 180780862331889138))) (.seq (.seq (.w4 156435269721461786 47643288439034626 90855348471048454 32726862728728734) (.w4 253821243512783386 183878744933076258 171211928609687262 296147859869470022)) (.seq (.w4 149676382669703794 63686451810347158 326872641496352366 227794626492304686) (.seq (.w4 187676973343903290 136446882770392182 132230844032288430 118296776166936926) (.w4 119566145160942698 340767596502779306 49891450554877150 493760297108754))))) (.seq (.seq (.seq (.w4 170933820954449126 181908750684461674 226658968548741470 187674894678430454) (.w4 17388799117198634 43559758032084846 171071633591442570 35537635340780586)) (.seq (.w4 43709390604508859 259591703873388546 37511757071057358 46515193859212422) (.w4 94092048837084146 46137988308076694 341787104644763193 276764915900813470))) (.seq (.seq (.w4 57352293943151094 188240013784589246 184301468448791146 181064295712232570) (.w4 124202669741511726 226662949969665282 119561708471913762 107603783954835718)) (.seq (.w4 332358594633603310 32022303448041918 19633431658695954 237920334303003086) (.seq (.w4 47643288554769650 183878740620547286 248756884448252127 120685168766420254) (.w4 118572653652715782 352421434822878 110460942 0))))))))
def a21 : List (Nat × Nat) := [(2246,594273787852318872191990497310),(673,20792250019693498537221340925154285738807497486839367634133039),(1806,4766878812095000952976834350678033),(18,2819564454073469075740243553124368),(51,188581485477874584333598673139162559695675468995043344),(2271,849330478666316531009136994023249096171271342814118141031401442713616),(939,594273787852206262409224241180),(362,5132043903511724823537007590899742),(1955,345766765830481221975752752901414763896862),(2196,36539771269155705322670954424710530750439146004527),(1618,5132043903511724823521063799627806),(1337,179610332511593865450462427682101081159917983475695645),(1966,2676394338094660016232658328219670168155193373),(1423,20462450324150757156486422125570152787961803153433),(327,16308070318164994678923),(910,23112671011504430576555949433475416254963440156701),(1079,8338172410129971730195781341298096625909835373244709029363500507623374862),(645,633902378470086478942969258123),(842,4414349677686312327751384022838782798700828927014404150500968633834437228028632663987775194005518)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 296605440082773065 37513801448102958 181908750818153490 56788820103860574) (.w4 149677417895888438 128145175007660566 316170802759539018 183878740589219622)) (.seq (.w4 309140267807444267 213049797706258 35546191113029214 341781486650068270) (.w4 56790675454890142 227787535583488006 51020988147893546 187676999323816698))) (.seq (.seq (.w4 181064295781697246 124202669741511726 171211928563555586 170790553604135210) (.w4 350050876255314714 33286578572561666 266489533107345718 65234005785776358)) (.seq (.w4 49751730831955698 365849164761728222 44687775497125898 171074395240733682) (.w4 184296885784877674 60166519792010974 156433753672060362 56507534240715522)))) (.seq (.seq (.seq (.w4 226663336418545890 369509829872521974 275215029730449739 57634181240392922) (.w4 59749023246788766 188240013779994222 184442102806939206 261282937496342310)) (.seq (.w4 149676679109874014 289433596318654334 118296776130630870 183878740526567650) (.w4 366946216740856602 252277791180129498 231446388116490354 40753168982548342))) (.seq (.seq (.w4 170789582941526314 369509829859281098 33426169481961819 116743252022853634) (.w4 350094876886507866 94089940961265462 185148565003112678 107032683289711770)) (.seq (.w4 63826441753004810 57633751734617746 326872641505921174 339814288578259102) (.seq (.w4 119557950379597694 152068288592157002 261282937496339882 316171541504003758) (.w4 184301352547847974 237925556824249090 170791859198956758 128251201652460834)))))) (.seq (.seq (.seq (.seq (.w4 308857680588642930 92122588291468654 328554722665895782 37512268145036982) (.w4 176560562993436970 109425512626720982 107878456711513710 100181184043094270)) (.seq (.w4 280983269543582153 258609711155577058 103234162604188246 78463548781958066) (.w4 207668835051307798 139692778364403722 497818957843918 116742354345853486))) (.seq (.seq (.w4 343900193982061614 116608269903795926 184160649282393302 316448244755010694) (.w4 105485086202201878 316598212366894694 57916635654722306 153055310775649898)) (.seq (.w4 118714341411193990 289431272912397342 118295071116568270 297312519612639494) (.w4 148417540698219374 314902262711781850 128284250216144634 115756964288335310)))) (.seq (.seq (.seq (.w4 185005155892140330 63834121260176514 57635379572967278 316598212369916238) (.w4 57774506405466882 101403140678420846 115483645579830302 289431856886780822)) (.seq (.w4 349523298288076590 149965176484431663 189651103798201614 64676098163016910) (.w4 152915956394037326 266349388452267574 100138247023427646 109428068070001658))) (.seq (.seq (.w4 118721303513860162 303228846773306986 237921940461921998 302941053815948330) (.w4 71698073190678 170789106231223074 251824480274554914 219622953104641294)) (.seq (.w4 328695936708183622 124351645013709054 132506185986022138 70495620504170) (.seq (.w4 299983715277939490 226658951377786882 156435269850434850 184160224210129666) (.w4 324895504841770930 170789570189528366 340770671699370018 202735717225139566))))))) (.seq (.seq (.seq (.seq (.seq (.w4 158967840032884666 175997089092276650 329963617832861926 103514791402736522) (.w4 118721986451670638 258995323312214274 172903625913860942 46937677045504602)) (.seq (.w4 159671548980957438 160375249492185534 161501187922661846 162627122190291446) (.w4 163753056457921046 164738248957170234 166286399969890898 167130605857870462))) (.seq (.seq (.w4 119839433920028390 351355054689161882 157982952671219586 116744291466676238) (.w4 194712250169234090 168394240972362422 115483083019718094 100702824888607866)) (.seq (.w4 157560782965904066 324897296088107766 157279247963464590 181768017566696566) (.w4 156998189609194522 325321303696284922 171212650140733798 163894532637268586)))) (.seq (.seq (.seq (.w4 184019912041239150 184582295071954034 166847902576346154 176560339704157078) (.w4 50455899296961278 63834108203173366 299983715321579614 289431856872624342)) (.seq (.w4 153020213623983342 115766271695324742 242987068455060022 226658869779826354) (.w4 316448244718308642 151653798479333142 67768723717559030 171211928608774146))) (.seq (.seq (.w4 296186714173319430 149959386691080450 281686639371028038 194713878135253142) (.w4 132512319009130158 38773193091914490 181764233826338738 156432843064022042)) (.seq (.w4 303228786459477894 119557950247609358 57633511221955658 316457397584855042) (.seq (.w4 171211318696288674 187676999371789050 118295071116559402 195423504249891078) (.w4 312797891910239570 289431856855715006 57774506413459666 55100472648731326)))))) (.seq (.seq (.seq (.seq (.w4 211039794939661550 118290466712529186 311420410140103414 118298683244875201) (.w4 57915591803605750 57211539305727594 311391387942358254 97612694687523250)) (.seq (.w4 331376404391335346 170790167275834250 57774506440197162 349525235436691934) (.w4 120969495586213154 369507785529171070 361352729399825843 57774506421720170))) (.seq (.seq (.w4 179098377539233486 361382240153969606 154467083769025929 83257531041517454) (.w4 360789779439226102 322223945271945450 302516741082784794 258472280777097222)) (.seq (.w4 170930891709815894 37510099296654078 57774506421718054 57211539305732418) (.w4 349525235436691934 120969495586213154 369511887290698874 55100385804258542)))) (.seq (.seq (.seq (.w4 41176888731566086 114780967587874130 69315637683096866 57353479348618862) (.w4 312827806437803610 151645251723403105 171071629198173146 322962804035624994)) (.seq (.w4 289110104657821805 114490064955974298 43569499028006194 70379485462910) (.w4 181910945683014902 170935534578242578 69315637558973182 172334800448719550))) (.seq (.seq (.w4 203721193325134966 57916816098134922 118722184228570730 184445788070284654) (.w4 349527176675265894 170791859338810474 180683027221253410 317715273148206641)) (.seq (.w4 131804439630782898 120551204432057358 322510067163535006 171213118256915482) (.seq (.w4 226658869779831402 57916468004852470 120688025103435370 184298530692736718) (.w4 195453351163268462 0 0 0))))))))
def a22 : List (Nat × Nat) := [(969,8855301908636614787102),(1077,4315539961850596587369749902860781566870814726),(2222,2372493180896250303743548276565361519194883929064142659612),(2294,19435464164093470721278009477496802919865081841253018463600646),(27,5517171973079674639676420286152712),(1388,23112671011505760088554989424357665741254512853020)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 195460463561348529 179099519930410921 343339026664852782 302515293500411054) (.w4 282819973744496150 19923616995148142 137156239441857930 256638501722328674)) (.seq (.w4 171210837603852766 187676999261557498 136450207114396714 69315637695812726) (.w4 227503913064401958 349523298288077502 369509829872522346 200911451342280115))) (.seq (.seq (.w4 114208504172710490 128704551406342442 12877542648523042 124905128935891782) (.w4 1337132881479038 220338349742974 258472280900960258 118295083859647574)) (.seq (.w4 289431865494672118 69316152994104362 57353479348618862 113469642206545498) (.w4 92541644040767966 96343634838364858 226663452336393382 72834199393868394)))) (.seq (.seq (.seq (.w4 118292283702316742 96758786382301106 369511487673009758 86211428198747374) (.w4 344740061960542346 104790285237034742 72841195883268698 184442102806551422)) (.seq (.w4 89722264187635922 57774506415556502 325175712802605758 349527515893796142) (.w4 226663452462224490 369511487841307938 32449081655337659 237920535963574298))) (.seq (.seq (.w4 187677050800904490 57774506413459666 116462017571654334 47931339078672659) (.w4 170795033388715190 183877087075963642 349523315468470194 200800765940531766)) (.seq (.w4 2045287092395741 19920481654875098 289431861199970578 325175193218647082) (.seq (.w4 195414043494130638 187677604863878862 170792202871576874 41173701039334074) (.w4 121530886425089314 170934770128850630 57915591764546302 1340629244642922)))))) (.seq (.seq (.seq (.seq (.w4 136450606660785586 237920334195791062 50146821889921782 253680433209344018) (.w4 364022785950024702 493004300420322 335027023508086154 118293567783241734)) (.seq (.w4 289431865494672118 369507502050575402 130958919636262283 207098802586854322) (.w4 133075805835435006 330666223007114546 170930891813624826 68330166137459454))) (.seq (.seq (.w4 85921999778940914 227503930244794734 349523298288077502 322505364187714666) (.w4 115756977180314438 171216416716170054 179939262337493254 231873698830427030)) (.seq (.w4 131804559907563262 184300953054284170 97463650762953834 66781701362617422) (.seq (.w4 58479684197615198 58197968951117434 322505364403062386 104781905590947178) (.w4 317718412584756250 369511500787287082 326729155293252571 12881012894538390))))) (.seq (.seq (.seq (.w4 104787179998880582 97610538585230150 322509839598559930 1340628981720090) (.w4 37512268207166210 136448605039565098 69318841740891254 66781701362617058)) (.seq (.w4 58197968702735966 98064808899184242 343339266989293677 325182597689576982) (.w4 19923616995148142 247629880764992814 171210146149633846 170791859198956758))) (.seq (.seq (.w4 183879152922987810 57774506413459666 349523298288077502 207203760093730226) (.w4 12877508357332262 19923616819121414 124913207575908234 247629816313747182)) (.seq (.w4 133072004815587874 56507834646073142 171213118237642094 118295071116566562) (.seq (.w4 79451923678434518 57774506413460146 349523298288077502 118995708028758278) (.w4 120552454430985490 289431857050361590 57774506415556502 35403361846240974))))))) (.seq (.seq (.seq (.seq (.seq (.w4 170933567315183134 302382921564001022 57211539380315958 349523315468470446) (.w4 316283100109154566 35400192178464214 66785150496351182 40747026952816222)) (.seq (.w4 349525235436691934 120969495586213154 61437525280885882 255227437320439830) (.w4 229201111246416134 349523315468470258 19633958993373446 80864181924201834))) (.seq (.seq (.w4 120965114669370610 35439091738025086 366130235961443869 226380494861992858) (.w4 206401927277383218 39337457333773866 47922371316350978 40744647646974710)) (.seq (.w4 26256235919281454 140105043978158827 170789656115355710 26537397136624878) (.w4 210157065479062614 128852246829933490 116188007303676658 315890006347678510)))) (.seq (.seq (.seq (.w4 186409210762436150 177265083868188002 323918481498770314 35399101429130190) (.w4 237919273195609770 109425821740242134 66781701362617134 58337473561299022)) (.seq (.w4 227503921654598394 115476855153167038 170791859346015366 349525235436691934) (.w4 120969495586213154 136450606574275706 123891118357286126 335451619645530218))) (.seq (.seq (.w4 119700796540127422 118297742450435630 57915901138506486 305471962193790570) (.w4 305509457276898514 171216416692839237 343473711482897450 19634209043195350)) (.seq (.w4 118297648206118914 77512415139664630 203721665592502437 325183809071156106) (.seq (.w4 47923479275046034 237923667007049522 57356254002747690 57774506450814554) (.w4 120688025103439282 184298530692736718 183881360513764718 366100335816806182)))))) (.seq (.seq (.seq (.seq (.w4 103940852230983010 47931038607287498 305474534664242322 256638501852748098) (.w4 226661408015851998 136450722409550582 109429025922159734 195424669186459246)) (.seq (.w4 115200541811910918 184305583178589998 57774506415556502 65233571810314090) (.w4 61442580271924838 191336542421616662 353191479587833478 284504464433816810))) (.seq (.seq (.w4 118294452460388578 57352860928122914 58337473552647770 302517780390422222) (.w4 70667403861166 258464403858332758 154604402462626554 258510858344534774)) (.seq (.w4 221034811877166233 187680701604760134 57774506455009970 170791859201976014) (.seq (.w4 369508498400283938 12325012218617011 258468084870225426 48766139032211338) (.w4 137015635164336926 74387646083573294 37512268255138558 57211539386863398))))) (.seq (.seq (.seq (.w4 226663688596301518 258365787173098230 272117555134009525 46943632891286262) (.w4 118291480456794298 88879186763289334 53131226000988150 170791859385600022)) (.seq (.w4 369508824914791714 264517675075536359 260576784738229518 345160152666151930) (.w4 137150115001992658 171071633383165750 37512268207169570 170791859201969958))) (.seq (.seq (.w4 86211427956264226 344740061960542346 93249811191897846 184297615822359366) (.w4 89723088903410794 57774506415556502 369516199296444110 226243194206857431)) (.seq (.w4 367821607226901814 118721995250009554 118295071116565678 89723088902885158) (.seq (.w4 57774506412543142 349523298288076650 369513218673544402 88596918567864215) (.w4 9078764145306 0 0 0))))))))
def a23 : List (Nat × Nat) := [(1388,4868290853764775267470409426255900),(2509,39216668218592571288247205456356917325),(1962,76472195911969354145734794),(2601,2832491387707568297984112968707610528723722287),(1933,11264506108427834751392508939911336982177621219338462453883552296700600349),(186,337581378087915260395374887037065354223628),(188,337597328965900976197143095974897385709593),(2383,38689795628720290156224529),(1616,5132043903509732575177046959325214),(2507,36890498960890525335126897268100309130),(377,1725620903698078190297768233201814814282806158326570537084916020543517),(2613,347124239921179052561796029796312806850590),(485,39881038691379756139304401223522189342),(2113,184316900015873389977780509359087793530264520983514720020187316254)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 72834495844393221 137012654489536210 120965595723662902 170791859241813910) (.w4 183879152922987810 65233588990708402 115485775800370790 68374511617119666)) (.seq (.w4 104780075949434437 125053391018858782 53692380644711494 73192685503870) (.w4 344599522259567862 118719813340963938 74387238220796706 335451615391974710))) (.seq (.seq (.w4 237925556824249082 184299905007031510 57916214671643754 40747027225052778) (.w4 118295071116563890 116471548114311490 346003271915838259 30472417314406666)) (.seq (.w4 150529281735983386 48624804374451290 4151887153666662 302523604502650714) (.w4 303508367256649794 244955323028144694 115476352800458646 116609841862088114)))) (.seq (.seq (.seq (.w4 170791859198956758 116465883115883810 41169779638774022 118292081699793002) (.w4 40186164459410166 41176823415016638 227506103571515434 40186164459410166)) (.seq (.w4 57915900105428158 184305514499217406 148942043392185466 128854802269410654) (.w4 72839954687010262 237923666986868450 226658951244354774 352262521033462))) (.seq (.seq (.w4 44965646893909238 261421239682269614 68051976706263978 79307333539661590) (.w4 79166587454424726 196965080685153458 313920373193116794 58198295256698210)) (.seq (.w4 60167645119973590 118295311723859302 216105585374598250 118716235483646278) (.seq (.w4 171211928609823994 116471548209993138 58198295267183982 322364905927018710) (.w4 216107865902877578 181908424288045382 118721651511726430 184301352558075130)))))) (.seq (.seq (.seq (.seq (.w4 369510439732841762 172198447091649774 140107801229336238 96762926953472026) (.w4 176135945310242734 57917039211121898 216110322643043934 279154567246324670)) (.seq (.w4 61856172751397990 171071633492741410 183879152830844146 171211928609821818) (.w4 641283751873838 4434749171631358 116468249557401610 19922344406395142))) (.seq (.seq (.w4 97887108799333714 116606229794196770 116465496587441258 207943270654315231) (.w4 176138324760008270 261846201086708438 79167820145301722 179232754173416722)) (.seq (.w4 217511538506011618 355301773302765566 97886327010568422 170788552382416562) (.w4 37510099186422522 156435269723952234 260998898478682882 49752040057274370)))) (.seq (.seq (.seq (.w4 39759704112824446 91416976630415378 331763429494951150 121108377626544710) (.w4 115756960321572290 294775925958322606 171071633492739410 181064300120835114)) (.seq (.w4 261001295129285678 44684163341681886 22730476612027498 261421252567564990) (.w4 61859351105576194 109153074370741499 326868282104548134 44828706217468814))) (.seq (.seq (.w4 327147815945964938 181908832413225718 118721651511726430 118295483393580282) (.w4 95746661523065382 88597184546934034 259172016902573290 72276459140883558)) (.seq (.w4 19922366921377650 116604825324687162 156435243950740598 18796419822850818) (.seq (.w4 120966660864278538 237926707768264270 183884775018273066 261421239682273062) (.w4 187678652761445810 48916818144504070 228917515721838354 178951279196703710))))))) (.seq (.seq (.seq (.seq (.seq (.w4 320254749802301022 18791661231613810 37510099186428138 181908729376085114) (.w4 44402679883043166 261001295252233478 120966660994307178 195417174719399502)) (.seq (.w4 226664985813258022 369509829872521974 109153074370746371 326868282104548134) (.w4 261282963307963278 327145999132855506 237921944682564490 136450722458442026))) (.seq (.seq (.w4 171211928609821818 195421967708791514 369509885768569962 2604899956460427) (.w4 327187441105834742 170936788648271445 273282230178357282 327148473175707333)) (.seq (.w4 37513801543385162 156435269723426598 260998898478682882 43843337701759274) (.w4 39759704112824710 195421980525002770 254670911778294666 254700895799149878)))) (.seq (.seq (.seq (.w4 254668413265186697 294785159829329642 37511752699675986 53980791960572254) (.w4 44684163336570078 261421256862663786 343797776194406062 96197545821414345)) (.seq (.w4 216104172325111662 251713595769956510 72842140825486646 170791859385602814) (.w4 183879152970698018 118717296401126450 61152987809520890 47928885774756102))) (.seq (.seq (.w4 237927214649904954 187677050800904490 171211928611655462 49752040066194682) (.w4 195421980524740618 343790002480286602 26143365023341045 107178914161038657)) (.seq (.w4 58196718905789298 96197017580668518 188522575166114458 363599572529251046) (.seq (.w4 150518990972456522 117588952596156502 226658951319983318 83529535547577078) (.w4 147187504971057174 110410962816142397 96055094645033166 120825683014126254)))))) (.seq (.seq (.seq (.seq (.w4 212630437077912154 45107161961798149 128715529279308334 104785547804222934) (.w4 171070907685472414 181904348482837098 226658951368872286 261001295252230902)) (.seq (.w4 43843337714340970 14145481232154910 261421239682269614 72833516464965294) (.w4 14190578496899910 146442633047908013 91130274869216746 37511757043535118))) (.seq (.seq (.w4 91173984562513014 194010530014236529 67627775646311894 97182433639339930) (.w4 251711779116091550 101544943277376822 187680701523363862 181906693531436074)) (.seq (.w4 40184175889813854 118295071116565754 43841374784520210 261421248272467334) (.seq (.w4 136447544079616906 114779760614770378 259002654821393962 172903625913860942) (.w4 171071633492744594 14180734360814634 134485767314024541 14154518023704086))))) (.seq (.seq (.seq (.w4 273252324227089718 183874673319811690 170791859407094902 49752040066190626) (.w4 634532067475466 44402679770580222 60168778914536710 195415868871739718)) (.seq (.w4 104785546875087110 133071785829533854 137012663030065382 343755006884906550) (.w4 171068253272213194 170791859198958186 171211928609820454 183881493663654618))) (.seq (.seq (.w4 352150921221238 44402679737681142 369509447692262662 133078537460810159) (.w4 10103526323326242 170789007390739165 91095327905617002 289431856855063550)) (.seq (.w4 57634627933866527 186973719771940938 130964137883932238 252132823175595506) (.seq (.w4 350934336788303522 178668610232067018 171071633492744190 181906693395128354) (.w4 313916194149175646 9581169937710 0 0))))))))
def a24 : List (Nat × Nat) := [(1388,594273785859957918392383963166),(1535,4746623651680467238542244991254628),(318,167635610111877917611938812302478769159926033815035933),(738,626470203065040308402370641950),(1941,39881038649282238205409988521905848336),(185,732911283270108787337750511657),(1510,348491517697202015370010375083395667599500),(100,34714812304390605543226118913214339959614022983709),(2583,33899370852334139229040326663094763544),(107,594273786118212335424317685790),(71,23021327182314771059467703493184478963139779076124),(695,12756542089660576677275847960036989621802982191512782253572124),(647,396627797780166577807913611001557531860576241965555789),(2230,64315210347627125938049414265366478916497088688334093878023086082673520311332177365750666358614804285421306395010868277445623825)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 50455907956499161 101543985527848962 353490925718106 261421256862663926) (.w4 313961428756536570 249740307343416513 129972447247668018 368384235090544958)) (.seq (.w4 118717682961678622 43841374985716854 50455761818027114 115759756046958594) (.w4 114495463958446446 4439022806963954 44684163336569898 261843559612620038))) (.seq (.seq (.w4 116606229889614390 195414464449810782 118296776182271782 116471548209732202) (.w4 322369922613946599 216108119400057266 183879152955231522 118717296401126450)) (.seq (.w4 178704361510083834 249740307343416513 134476046875038514 313775989243709758) (.w4 129553039299906082 47927422035634406 261845629707686686 273242441675642130)))) (.seq (.seq (.seq (.w4 116608269903926010 184299905007031510 171211928608773226 226665690050530606) (.w4 43841374852813558 44684163294365062 50455761818027114 195421980524478466)) (.seq (.w4 116471548064762762 296326082615738495 77338348737857854 125048954337036162) (.w4 340801748780263318 251711778972435706 124908242548228498 237921944601566466))) (.seq (.seq (.w4 183877692541965526 118717296401126450 170791859407094902 49752040066190626) (.w4 634532067475466 44402679770580222 15132452013546758 261279453391595782)) (.seq (.w4 56507808951766494 118715243275164934 171213118292040954 170791859198958186) (.seq (.w4 195454798455311650 252555052963011589 91413059616179674 229201907185028366) (.w4 232578004674481334 170788552146094406 325179260563431458 79449961051395042)))))) (.seq (.seq (.seq (.seq (.w4 57774506415556530 349523298288077502 116751677693470982 125055414110069138) (.w4 170930891663550486 339811810351321854 325179578329928826 99856587625272290)) (.seq (.w4 96758786382301358 369516942281475678 26957853026389230 172052079879462694) (.w4 182753979020286542 274509817678599246 633368097793122 49329999396274178))) (.seq (.seq (.w4 170930904453816754 47644933390406398 119566419990349098 303503441031111091) (.w4 120685186130060838 184446848859837174 179098377625341218 57916815906644934)) (.seq (.w4 46515855498348138 109469858113586218 124908581869527473 119566420051038966) (.w4 217793061001923943 325459176577378078 183877087025365550 57915862402278342)))) (.seq (.seq (.seq (.w4 57352860874507882 58337473552647770 58374427724949198 39758767979964521) (.w4 70388376732902 58337194355393938 170929388396808198 173462603143910142)) (.seq (.w4 109427080168539466 37510704660809650 237922451585567986 369509885755988266) (.w4 262835383480125051 120683635417088566 118713525543701310 46515855284184090))) (.seq (.seq (.w4 195417342027039786 118296776182271782 266172866313788010 303508414535635910) (.w4 137014582823682614 289428760176036670 226658869713640042 183877692617200374)) (.seq (.w4 118713491089196362 69354361060533274 53413804898324361 170788552148716070) (.seq (.w4 343473711220238598 53420655264730862 340796925651653474 304914174572172734) (.w4 205688945227924874 344595755379130926 115476352837035566 116608269903792050))))))) (.seq (.seq (.seq (.seq (.seq (.w4 118295071116559402 47644933526720294 325177589693224150 195417651456185314) (.w4 71566866160354910 369516942281999982 204994835700418239 184298526354900854)) (.seq (.w4 350051370176547418 72834564425058774 369511900014380754 261279527528203987) (.w4 67206211638463966 137014930772789850 55950983637831978 60731917802341966))) (.seq (.seq (.w4 96336994869643070 178949483876255334 322220242726880866 170791859489547290) (.w4 195417651472568102 339851461490971770 362469953200790729 214699060738065306)) (.seq (.w4 63268035981020874 57633949315697326 170928469280368514 118295071116566562) (.w4 184442090039217394 181767991854697798 114773309551350110 369508498400282286)))) (.seq (.seq (.seq (.w4 118723133259944987 71293513053706022 259169835113842838 133070080588718946) (.w4 183882361295539490 369508163474493790 120266388001820359 175855557081372974)) (.seq (.w4 39054874484737170 185425607643962062 63268598649136130 71568317909239614) (.w4 79166780736998078 321235067424147046 170788552343626686 61859754858058870))) (.seq (.seq (.w4 72834199343008958 369509829874486582 51439957908163935 120404544388399310) (.w4 364023778033342286 43700379602453958 253538591727223906 72837175823238274)) (.seq (.w4 170929182209411398 170791859198958186 173462603099737378 195415422242850122) (.seq (.w4 339815439659371698 181105239686320898 318703824208078997 121528661655626590) (.w4 61859737665998114 369509924556047966 214704678812427103 321377686092588338)))))) (.seq (.seq (.seq (.seq (.w4 116324866533302282 492845527408754 49470749829431298 49334281539748850) (.w4 317724567524288662 69174659814195766 321938754865924298 226658869874598986)) (.seq (.w4 183879152906081014 47644933466821754 114355172894119126 171211928609690642) (.w4 91414524478686942 315924031415193382 19918063373845961 332494384561851638))) (.seq (.seq (.w4 37512268279778606 136448605039565098 195415422179415146 318533761816667578) (.w4 183878740592232994 214699059945908486 288592027541251378 292244944523040902)) (.seq (.w4 70383784629550 35537725537193142 365567131565755610 19924050786590566) (.seq (.w4 79166948242957150 326872641496352366 37515373405998370 119562125083743350) (.w4 114350628819768130 171211928609690642 114387948090361566 51449308024472769))))) (.seq (.seq (.seq (.w4 256073197957617834 72574247707450 121530632978759690 19915537901749314) (.w4 114352832389258286 171071633502315282 170791859198958186 173464565899791650)) (.seq (.w4 195415422242850122 171217524928484398 16266240688229614 363599545682599970) (.w4 340805459531730482 351845909207210 253820659432752194 37513801448104766))) (.seq (.seq (.w4 46519467284697922 40748727852274734 60168886350977322 276313937119742278) (.w4 170930891825153258 32449514356966442 364304857818366875 12323534660242994)) (.seq (.w4 170793388210718178 40744922409931586 19642510195131378 226664985978934846) (.seq (.w4 173464681847001846 60170501245309998 192322375894018310 214137743057037374) (.w4 63826630754633478 237919513977357926 1815 0))))))))
def a25 : List (Nat × Nat) := [(1388,72543186637889303413784606),(379,49329917673763659303654793148466035460030110957592),(477,4995930499533974074893243857814074000948830238),(436,335271220446678890701065047555545133176801566239752222),(2414,72543186750483142388744222),(945,23021260256935820050651233752659697110065887961116),(2263,2431063012510499117481962671162593538056880144),(1286,4868290860112189254294621271605276),(115,38387342781362551761788935),(2575,164563212274192304581162708474969977922277142654683623927537205277),(2096,21270082101518790490403271480024203341),(230,2596462902913614777758025775538223),(1366,6283790331626979459712831881599525499700231323000423092360312904256705196690986213383),(2242,164563212274192301566358391702085208062442210847048643199231287325),(453,141680261275841923805439618058119187571025774206439053896297247928113485071390802501295045665502359846919)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 119562125083739925 61859351105574322 226663452503778622 339812501842629366) (.w4 369510439715539270 246229734535366423 176698332608531342 118299834322323038)) (.seq (.w4 119562107904267002 60170501245309998 139093322605201734 289710479983061086) (.seq (.w4 311243917187417990 61859737619464654 19635102348936878 77148667454270) (.w4 187674894729806914 40750763556013354 43843337701759274 170933425617043466)))) (.seq (.seq (.w4 369511500650320942 290412715656389263 128673967932641578 307303894479865322) (.w4 246222398557456574 79166875258783730 320109167517307806 170788552343626686)) (.seq (.w4 61859754858058870 53975049507636910 170933425617043466 369511500650320942) (.seq (.w4 120550670989626606 100567795464734190 71285296694496018 176838722403108846) (.w4 154603229864076170 311250007181821366 43846507421050326 351845914838526))))) (.seq (.seq (.seq (.w4 19634058629808142 170935367142677918 184442089899367018 187674894729809222) (.w4 156435265439204650 115485479451693826 170791859332646022 136447217683860770)) (.seq (.w4 192290735993849622 315608414504717674 200343741641626358 119565329117159294) (.seq (.w4 254530818400424770 128709026687553602 246225941968391438 320536370956929438) (.w4 109992950769324934 315606663241733862 185428193182815578 110834025576469650)))) (.seq (.seq (.w4 63686889675754502 57915235321055914 326872641742112350 72833598240001326) (.seq (.w4 237921940358498630 184442090036072230 156435265439206726 40753873135014658) (.w4 226663452503778622 116471548160840438 125045754587809815 57634937291085870))) (.seq (.w4 119561708385806210 57353456831408390 283660189816526894 72693607912639966) (.seq (.w4 43846507545955698 38354700051218434 253823622942491722 237925556824122174) (.w4 119562125083739178 181763885741970242 40745390676447582 170791859338814782)))))) (.seq (.seq (.seq (.seq (.w4 123465697551650082 123930476082698782 12323534660242802 120831579844576738) (.w4 46515193909416694 335449047047410014 365569406867047410 170791476954860790)) (.seq (.w4 283660188624595206 101548632841063902 237925556884016610 187683677833991274) (.seq (.w4 96056945881585962 71567751174751838 122374869229700718 136455365327652886) (.w4 184442442163098742 173038075560370211 252279715334127622 249601695869763726)))) (.seq (.seq (.w4 46093681478805214 123921422312605846 121108424994786118 115758802589130426) (.w4 89722332878151714 321946807929603686 335450026254470446 61859651715138694)) (.seq (.w4 37512268207166202 136448605039565098 119562125083743350 156435265439208258) (.seq (.w4 61900587100349882 118863917864132845 13441630621863706 118714131148380286) (.w4 332643029087748098 73545063672515414 171071633440573766 184442205938719018))))) (.seq (.seq (.seq (.w4 156435265418759494 129550698509570818 60352474728043626 136032607333065149) (.w4 317444561270803758 60309735367975750 226658869779828322 184299905082266358)) (.seq (.w4 46517388647928938 339815439658456498 369509829819962114 340806924218569747) (.seq (.w4 351845909207210 19634058629811950 170930891845999662 171211928609686570) (.w4 217512337372284038 37553001565594942 364301739733225233 295057134445072154)))) (.seq (.seq (.w4 276761527178035550 47644933514530154 217512337354196266 369507360266331454) (.seq (.w4 126884382852416499 170796098483323438 171211928609690434 181801260815423526) (.w4 77341956546569001 137154229479213570 156433367040721906 217512337372287746))) (.seq (.w4 66782869649958206 76537285819959422 77344915779035309 137154796414896642) (.seq (.w4 115758837140360726 57353479396460670 61151583409742922 335454441422915910) (.w4 226664985696080914 183877692617200374 47644933466821754 1420603757782)))))))
def a26 : List (Nat × Nat) := [(1098,4237487356480348736466981091465326847645253661),(1366,767061082834525417981618438828777072801074101903368155423152922496906842268213255),(330,326705469527692907075507001962714911735838)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 46 then (if page < 23 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f849f013df27bc4f7485090581b9a37306b28d641a262c885908a7d14ee29ac5348a2f13da20983eb87d60e48199032f05f80b06159429e053a0a700e241c301f903da078c00c8014 else 0x287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb) else (if page < 3 then 0x28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b else (if page < 4 then 0x297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b else 0x29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd))) else (if page < 8 then (if page < 6 then 0x2a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a145424a8415072a0c5414a8215032a045404a8014ff else (if page < 7 then 0x2b025600abf957e2afa55f0abd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa09540 else 0x2b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac19582)) else (if page < 9 then 0x2c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c3 else (if page < 10 then 0x2c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b029604 else 0x2d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb231645)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x2d8e5b18b6296c42d865b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a20b439686 else (if page < 13 then 0x2e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c8 else 0x2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb851709)) else (if page < 15 then 0x2f185e2cbc517892f105e1cbc317842f065e08bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b else (if page < 16 then 0x2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d else 0x301e6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf417e72fcc5f94bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce))) else (if page < 20 then (if page < 18 then 0x30a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6058c0a981430266048c089810 else (if page < 19 then 0x31246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185e30ba6170c2d985930b0615cc2b185530a8614cc291851 else 0x31a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b4316662c8c5898b0315e62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a1893)) else (if page < 21 then 0x3230645cc8b19153228644cc8919113220643cc87190d32166428c849907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31ba6370c6d98da31b26360c6b18d5 else (if page < 22 then 0x32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d1919 else 0x33366668ccc9998332e6658cca999333246644cc8198f331c6634cc6198b33146624cc41987330c6614cc2198333046604cc0197f32fc65f4cbe197b32f465e4cbc197632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a))))) else (if page < 34 then (if page < 28 then (if page < 25 then (if page < 24 then 0x33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd299a433466688cd099a0333e6678cce999c else 0x343c6874d0e1a1b34346864d0c1a17342c6854d0a1a1334246844d079a0e341a6830d059a0a34126820d039a06340a6810d019a02340267fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd) else (if page < 26 then 0x34c46984d301a5f34bc6974d2e1a5a34b26960d2b9a5634a8694cd291a5134a0693cd271a4c34966928d249a48348e6918d229a4434866908d209a40347e68f8d1e9a3c347668e8d1c9a38346e68d8d1a9a34346668c8d189a30345e68b8d169a2c345668a8d149a28344e6898d129a2434466888d109a20 else (if page < 27 then 0x35466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98352e6a58d4a9a9435266a48d489a90351e6a38d469a8c35166a28d441a87350c6a14d421a8335046a04d401a7f34fc69f4d3e1a7b34f469e4d3c1a7734ec69d4d3a1a7334e469c4d381a6f34dc69b4d361a6b34d469a4d341a6734cc6994d321a63 else 0x35ce6b98d729ae435c66b88d709ae035be6b78d6e1adb35b46b64d6c1ad735ac6b54d6a1ad335a46b44d681acf359c6b34d661acb35946b24d641ac7358c6b14d621ac335846b04d601abf357c6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35506a9cd531aa5))) else (if page < 31 then (if page < 29 then 0x36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c36366c68d8c9b18362e6c58d8a9b1336246c44d881b0f361c6c34d861b0b36146c24d841b07360c6c14d821b0336046c04d801afe35fa6becd7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb8d769aec35d66ba8d749ae8 else (if page < 30 then 0x36e46dc4db81b6f36dc6db4db61b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda69b4a36926d20da39b4536886d0cda11b4136806cf8d9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c else 0x376c6ed4dda1bb337646ec4dd81baf375c6eb4dd61bab37546ea4dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b9637286e4cdc91b9137206e3cdc71b8d37186e28dc49b88370e6e18dc29b8437066e08dc09b8036fe6df8dbe9b7c36f66de8dbc9b7736ec6dd4dba1b73)) else (if page < 32 then 0x37f46fe4dfc1bf737ec6fd4dfa1bf337e46fc4df81bef37dc6fb4df61beb37d06f9cdf29be437c66f88df09be037be6f78dee9bdc37b66f68dec9bd837ae6f58dea9bd437a66f48de89bd0379e6f38de69bcc37966f28de49bc8378e6f18de29bc437866f08de09bc0377e6ef8dde9bbc37766ee8ddc1bb7 else (if page < 33 then 0x387870ece1d1c39387070dce1b1c35386870cce191c31386070bce171c2d385870ace151c293850709ce129c2438467084e101c1f383c7074e0e1c1b38347064e0c1c17382c7054e0a1c1338247044e081c0f381c7034e061c0b38147024e041c07380c7014e021c0338047004e001bff37fc6ff4dfe1bfb else 0x38f871ece3d1c7938f071dce3b1c7538e871cce391c7138e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce311c6138c0717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c5538a8714ce291c5138a0713ce271c4d3898712ce251c493890711ce231c453888710ce211c41388070fce1f1c3d)))) else (if page < 40 then (if page < 37 then (if page < 35 then 0x397a72f0e5d9cba397272e0e5b9cb6396a72d0e599cb2396272c0e579cae395a72b0e559caa395272a0e539ca6394a7290e519ca239427280e4f9c9e393a7270e4d9c9a39327260e4b9c96392a7250e499c9239227240e479c8e391a7230e459c8a3910721ce431c853908720ce411c81390071fce3f1c7d else (if page < 36 then 0x3a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c47384e701cdf39bc7370e6d9cda39b0735ce6b1cd539a8734ce691cd139a0733ce671ccd3998732ce651cc9398a7310e619cc239827300e5f9cbe else 0x3a8c7514ea19d423a827500e9f9d3e3a7a74f0e9d9d3a3a7274e0e9b9d363a6a74d0e991d313a6074bce971d2d3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d04)) else (if page < 38 then 0x3b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d503a9e7538ea69d4c3a967528ea41d47 else (if page < 39 then 0x3b98772cee51dc93b90771cee31dc53b88770cee11dc13b8076fcedf1dbd3b7876ecedd1db93b7076dceda9db43b6676c8ed89db03b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3e7678ece9d9c3b367668ecc9d983b2c7654eca1d933b247644ec81d8f3b1c762cec49d88 else 0x3c18782cf051e093c10781cf031e053c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df53be877ccef91df13be077bcef71ded3bd877acef51de93bd0779cef31de53bc8778cef11de13bc0777ceef1ddd3bb8776ceed1dd93bb0775ceeb1dd53ba8774cee91dd13ba0773cee71dcd))) else (if page < 43 then (if page < 41 then 0x3c98792cf251e493c90791cf231e453c88790cf211e413c8078fcf1f1e3d3c7878ecf1d1e393c7078dcf1b1e353c6878ccf191e313c6078bcf171e2d3c5878acf151e293c50789cf131e253c48788cf111e213c40787cf0f1e1d3c38786cf0d1e193c30785cf0b1e153c28784cf091e113c20783cf071e0d else (if page < 42 then 0x3d187a2cf451e893d107a1cf431e853d087a0cf411e813d0079fcf3f1e7d3cf879ecf3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e653cc8798cf311e613cc0797cf2f1e5d3cb8796cf2d1e593cb0795cf2b1e553ca8794cf291e513ca0793cf271e4d else 0x3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad0f599eb23d627ac0f579eae3d5a7ab0f559eaa3d527aa0f539ea63d4a7a90f519ea23d427a80f4f9e9e3d3a7a70f4d9e9a3d327a60f4b9e963d2a7a50f491e913d207a3cf471e8d)) else (if page < 44 then 0x3e1e7c38f869f0c3e167c28f849f083e0e7c18f829f043e067c08f809f003dfe7bf8f7e9efc3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f701edf3dbc7b74f6e1edb3db47b64f6c1ed73dac7b54f6a1ed33da47b44f681ecf else (if page < 45 then 0x3eb07d50fa99f523ea27d3cfa71f4d3e967d28fa49f483e8e7d18fa21f433e847d04fa01f3f3e7a7cf0f9d9f3a3e727ce0f9b9f363e6a7cd0f999f323e627cc0f979f2e3e5a7cb0f959f2a3e527ca0f939f263e4a7c90f919f223e427c80f8f9f1e3e3a7c70f8d9f1a3e307c5cf8b1f153e287c4cf889f10 else 0x3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f893f107e1cfc31f853f087e0cfc11f813efe7df8fbe9f7c3ef67de8fbc1f773eec7dd4fba1f733ee47dc4fb81f6f3edc7db4fb61f6b3ed47da4fb41f673ecc7d94fb21f633ec47d84fb01f5f3ebc7d70fad9f59)))))) else (if page < 69 then (if page < 57 then (if page < 51 then (if page < 48 then (if page < 47 then 0x3fc27f80fef9fde3fba7f70fed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd3f987f28fe49fc83f8e7f18fe29fc43f867f08fe09fc03f7e7ef8fde9fbc3f767ee8fdc9fb83f6e7ed8fda9fb33f647ec4fd81faf3f5c7eb4fd61fab3f547ea4fd41fa73f4c7e94fd21fa33f427e80fcf9f9e else 0x40448085010201f403c807500e201b4034806500c2017402c805500a201340248045008200f401c8035006200b401480250042007400c80150022003400480050001fff3ffc7ff4ffe1ffb3ff47fe4ffc1ff73fec7fd4ffa1ff33fe47fc4ff81fee3fda7fb0ff59fea3fd27fa0ff39fe63fca7f90ff19fe2) else (if page < 49 then 0x40ca8191031a06240c2818102fa05e40ba817102da05940b0815d02b205540a8814d029205140a0813d027204d4098812d02520494090811d02320454088810d0212041408080fd01f203d407880ed01d2039406e80d901aa033406480c5018202f405c80b5016202b405480a50142027404c80950122023 else (if page < 50 then 0x416282c1057a0ae415a82b1055a0aa415282a1053a0a6414a828d05120a14140827d04f209d4138826d04d20994130825d04b209541268249048a090411e8239046a08b41128221043a086410a8211041a0824102820103fa07940ee81d903aa07340e481c1037a06e40da81b1035a06a40d281a1033a066 else 0x41ea83d1079a0f241e283c1077a0ee41da83b107520e941d0839d07320e541c8838d07120e141c0837906ea0dc41b6836906ca0d841ae835906aa0d441a4834506820cf419c833506620cb4194832506420c7418c831506220c34184830506020bf417c82f505e20ba417282e105ba0b6416a82d1059a0b2))) else (if page < 54 then (if page < 52 then 0x426c84d509a2133426484c5098212f425a84b1095a12a425284a1093a126424a8491091a1224242848108fa11e423a847108da11a4232846108ba116422a8451089a11242228441087a10e421a8431085a10a42128421083a106420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f6 else (if page < 53 then 0x42f085dd0bb217542e885cd0b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0af215d42b685690aca15842ae85590aaa15442a685490a8a150429e85390a6a14c429685290a4a148428e85190a2a144428485050a0213f427c84f509e213b427484e509c2137 else 0x437e86f90dea1bc437686e50dc21b6436a86d10d9a1b2436286c10d7a1ad435886ad0d521a94350869d0d321a5434886890d0a1a0433e86790cea19c433686690cca198432e86590caa194432686490c8a190431e86310c5a18a431286210c3a186430a86110c12181430085fd0bf217d42f885ed0bd2179)) else (if page < 55 then 0x440288010ffa1fe43fa87f10fda1fa43f287e10fba1f643ea87d10f9a1f243e287c10f7a1ee43da87b10f5a1ea43d287a10f3a1e643ca87910f1a1e243c287810efa1de43ba87710eda1da43b287610eba1d643aa87510e921d143a0873d0e721cd4398872d0e521c94390871d0e321c5438687090e0a1c0 else (if page < 56 then 0x44868909120a240447e88f911ea23c447688e911ca238446e88d911aa234446688c9118a230445e88b9116a22c445688a9114a228444c8895112222344448885110221f443c887510e221b4432886110ba216442a8851109a21244228841107a20e441a8831105a20a44128821103a206440a8811101a202 else 0x45068a09140a28044fe89f913ea27c44f689e913ca27844ee89d913aa27444e689c9138a27044de89b9136a26c44d689a9134a26844ce8999132a26444c68989130a26044be897912ea25c44b6896912ca25844ae895912aa25444a68949128a250449e8939126a24c44968929124a248448e8919122a244)))) else (if page < 63 then (if page < 60 then (if page < 58 then 0x45928b21163a2c6458a8b1116122c145808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b145608abd15722ad45588aad15522a945508a9d15322a545488a8d15122a145408a7d14f229d45388a6d14d229945308a5d14b229445248a45148228f451c8a35146228b45148a19142a284 else (if page < 59 then 0x461a8c31185a30a46128c21183230546088c0d181230146008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ec45d68ba9174a2e845ce8b99172a2e445c68b89170a2e045bc8b7116da2da45b28b6116ba2d645aa8b51169a2d245a28b41167a2ce459a8b31165a2ca else 0x469c8d351a6234b46948d251a42347468c8d151a2234346848d051a0233f467c8cf519e233b46748ce519c2337466c8cd519a233346648cc5198232f465c8cb5196232b46548ca5193a326464a8c91191a32246428c8118fa31e463a8c7118da31a46328c6118ba316462a8c51189a31246228c41187a30e)) else (if page < 61 then 0x47208e3d1c7238d47188e2d1c5238947108e1d1c3238447068e091c0a38046fe8df91bea37c46f68de91bca37846ee8dd91baa37446e68dc91b8a37046de8db91b6a36c46d68da91b4a36846ce8d991b2a36446c68d891b0a36046be8d791aea35c46b68d691aca35846ae8d591aaa35446a68d491a8a350 else (if page < 62 then 0x47a28f411e7a3ce479a8f311e5a3ca47928f211e3a3c6478a8f111e1a3c247828f011dfa3be477a8ef11dd23b947708edd1db23b547688ecd1d923b147608ebd1d723ad47588ead1d523a947508e9d1d323a547488e8d1d123a147408e7d1cf239d47388e6d1cd239947308e5d1cb239547288e4d1c92391 else 0x48269049208a410481e9039206a40c48169029204a408480e9019202a40448069009200a40047fe8ff91fe23fb47f48fe51fc23f747ec8fd51fa23f347e48fc51f823ef47dc8fb51f623eb47d48fa51f423e747cc8f951f223e347c48f811efa3de47ba8f711eda3da47b28f611eba3d647aa8f511e9a3d2))) else (if page < 66 then (if page < 64 then 0x48a69149228a450489e9139226a44c48969129224a448488e9119222a44448869109220a440487e90f921ea43c487690e921ca438486e90d921aa434486690c9218a430485e90b9216a42c485690a9214a428484e9099212a42448469089210a420483e907920ea41c4836906920ca418482e905920aa414 else (if page < 65 then 0x49269249248a490491e9239246a48c49169229244a488490e9219242a48449069209240a48048fe91f923ea47c48f691e923ca47848ee91d923aa47448e691c9238a47048de91b9236a46c48d691a9234a46848ce9199232a46448c69189230a46048be917922ea45c48b6916922ca45848ae915922aa454 else 0x49a8934d26924d149a0933d26724cd4998932d26524c94990931d26324c54988930d26124c1498092fd25f24bd497892ed25d24b9497092dd25b24b5496892cd25924b1496092bd25724ad495892ad25524a94950929d25324a54948928d25124a14940927d24f249d4936926924ca498492e925924aa494)) else (if page < 67 then 0x4a28944d28925114a20943d287250d4a18942d28525094a10941d28325054a08940d28125014a0093fd27f24fd49f893ed27d24f949f093dd27b24f549e893cd27924f149e093bd27724ed49d893ad27524e949d0939d27324e549c8938d27124e149c0937d26f24dd49b8936d26d24d949b0935d26b24d5 else (if page < 68 then 0x4aa8954d2a925514aa0953d2a7254d4a98952d2a525494a90951d2a325454a88950d2a125414a8094fd29f253d4a7894ed29d25394a7094dd29b25354a6894cd29925314a6094bd297252d4a5894ad29525294a50949d29325254a48948d29125214a40947d28f251d4a38946d28d25194a30945d28b2515 else 0x4b2a96512c9a5924b2296412c7a58e4b1a96312c5a58a4b1296212c3a5864b0a96112c1a5824b0296012bfa57e4afa95f12bda57a4af295e12bba5764aea95d12b9a5724ae295c12b7a56e4ada95b12b5a56a4ad295a12b3a5664aca95912b1a5624ac295812afa55e4aba95712ada55a4ab295612aba555))))) else (if page < 80 then (if page < 74 then (if page < 71 then (if page < 70 then 0x4bb0975d2eb25d54ba8974d2e925d14ba0973d2e725cd4b98972d2e525c94b90971d2e325c54b88970d2e125c14b8096fd2dea5bb4b7496e12dba5b64b6a96d12d9a5b24b6296c12d7a5ae4b5a96b12d5a5aa4b5296a12d3a5a64b4a96912d1a5a24b4296812cfa59e4b3a96712cda59a4b3296612cba596 else 0x4c32986130ba6164c2a9851309a6124c229841307a60e4c1a9831305a60a4c129821303a6064c0a9811301a6024c0298012ffa5fe4bfa97f12fda5fa4bf297e12fba5f64bea97d12f9a5f24be297c12f7a5ee4bd897ad2f525e94bd0979d2f325e54bc8978d2f125e14bc0977d2ef25dd4bb8976d2ed25d9) else (if page < 72 then 0x4cb8996d32ca6584cae995932aa6544ca69941327a64e4c9a9931325a64a4c929921323a6464c8a9911321a6424c82990131fa63e4c7a98f131da63a4c7298e131ba6364c6a98d1319a6324c6298c1317a62e4c5a98b1315a62a4c5298a1313a6264c4a9891311a6224c42988130fa61e4c3a987130da61a else (if page < 73 then 0x4d3e9a7934ea69c4d369a6934ca6984d2e9a5934aa6944d269a49348a6904d1e9a39346a68b4d149a2534426874d0c9a1534226834d049a05340267f4cfc99f533e267b4cf499e533c26774cec99d533a26734ce499c5338266f4cdc99b5336266b4cd499a533426674ccc999533226614cc0997d32f265d else 0x4dc29b8136fa6de4dba9b7136da6da4db29b6136ba6d54da89b4d36926d14da09b3d36726cd4d989b2d36526c94d909b1d36326c54d889b0d36126c14d809afd35f26bd4d789aed35d26b84d6e9ad935aa6b44d669ac9358a6b04d5e9ab9356a6ac4d569aa9354a6a84d4e9a99352a6a44d469a89350a6a0))) else (if page < 77 then (if page < 75 then 0x4e489c8d39127214e409c7d38f271d4e389c6d38d27194e309c5d38b27154e289c4d38927114e209c3d386a70c4e169c29384a7084e0e9c11381a7024e029c0137fa6fe4dfa9bf137da6fa4df29be137ba6f64dea9bd1379a6f24de29bc1377a6ee4dda9bb1375a6ea4dd29ba1373a6e64dca9b91371a6e2 else (if page < 76 then 0x4ec89d8d3b127614ec09d7d3af275d4eb89d6d3ad27594eb09d5d3ab27554ea89d4d3a927514ea09d3d3a7274d4e989d2d3a527494e909d1d3a327454e889d0d3a127414e809cfd39f273d4e789ced39d27394e709cdd39b27354e689ccd39927314e609cbd397272d4e589cad39527294e509c9d3932725 else 0x4f509e9d3d327a54f489e8d3d127a14f409e7d3cf279d4f389e6d3cd27994f309e5d3cb27954f289e4d3c927914f209e3d3c7278d4f189e2d3c527894f109e1d3c327854f089e0d3c127814f009dfd3bea77b4ef49de53bc27774eec9dd53ba27734ee49dc53b8276f4eda9db13b5a76a4ed29da13b3a765)) else (if page < 78 then 0x4fe49fc53f827ef4fdc9fb53f627eb4fd49fa53f427e74fcc9f953f227e34fc49f853f027df4fbc9f753ee27db4fb49f653eb27d44fa69f493e5a7c94f909f1d3e327c54f889f0d3e127c14f809efd3df27bd4f789eed3dd27b94f709edd3db27b54f689ecd3d927b14f609ebd3d727ad4f589ead3d527a9 else (if page < 79 then 0x506ea0d941aa8345066a0c9418a830505ea0b9416a82c5056a0a9414a828504ea099412a8245046a089410a820503ea07940ea81c5036a06940ca818502ea05940aa8145026a049408a810501ea039406a80c5016a029404a808500ea019402a80450069ff93fe27fb4ff49fe53fc27f74fec9fd53fa27f3 else 0x50f0a1d943aa87450e6a1c9438a87050dea1b9436a86c50d6a1a9434a86850cea199432a86450c6a189430a86050bea17942ea85c50b6a16942ca85850aea15942aa85450a6a149428a850509ea139426a84c5096a129424a848508ea119422a8445086a109420a840507ea0f941ea83c5076a0e941ca838)))) else (if page < 86 then (if page < 83 then (if page < 81 then 0x5172a2e145ba8b6516aa2d1459a8b25162a2bd45728ad5158a2ad45528a95150a29d45328a55148a28d45128a15140a27d44f289d5138a26d44d28995130a25d44b28955128a24d44928915120a23d447288d5118a22d44528895110a21d44328855108a20d44128815100a1fd43f287d50f8a1ed43d2879 else (if page < 82 then 0x51f8a3ed47d28f951f0a3dd47b28f551e8a3cd47928f151e0a3bd47728ed51d8a3ad47528e951d0a399472a8e451c6a389470a8e051bea37946ea8da51b2a36146ba8d651aaa351469a8d251a2a341467a8ce519aa331465a8ca5192a321463a8c6518aa311461a8c25182a30145fa8be517aa2f145da8ba else 0x5284a5054a0293f527ca4f549e293b5274a4e549c2937526ca4d549a29335264a4c5498292f525ca4b5496292b5254a4a54942927524ca49549229235244a485490291f523ca47548e291a5232a46148b29155228a44d48929115220a43d487290d5218a42d4852909520ea419482a9045204a40547fa8fe)) else (if page < 84 then 0x531aa6314c5a98a5312a6214c329855308a60d4c0a98052fea5f94bea97c52f6a5e94bca97752eca5d54ba297352e4a5c54b8296e52daa5b14b5a96a52d2a5a14b3a96652caa5914b1a96252c2a5814afa95e52baa5714ada95a52b2a5614aba956529ca5354a6294b5294a5254a42947528ca5154a22943 else (if page < 85 then 0x53a6a7494e8a9d0539ca7354e629cb5394a7254e3a9c6538aa7114e1a9c25382a7014dfa9be537aa6f14dda9ba5372a6e14dba9b6536aa6d14d9a9b25362a6c14d6a9ac5356a6a94d4a9a8534ea6954d1a9a25342a6814cfa99e533aa6714cda99a5332a6614cba996532aa6514c9a9925322a6414c7a98e else 0x542aa851509aa125422a841507aa0e541aa82d5052a095410a81d5032a055408a80d5012a015400a7fd4ff29fd53f8a7ed4fd29f953f0a7dd4fb29f553e8a7cd4f929f153e0a7bd4f729ec53d6a7a94f4a9e853cea7994f2a9e453c6a7894f0a9e053bea7794eea9dc53b6a7694eca9d853aea7594eaa9d4))) else (if page < 89 then (if page < 87 then 0x54aca95552a2a5354a4a9455282a4f549ca9355262a4b5494a9255242a47548aa911521aa425482a90151faa3e547aa8f151daa3a5472a8e151baa36546aa8d1519aa325462a8c1517aa2e545aa8b1515aa2a5452a8a1513aa26544aa891511aa225442a88150faa1e543aa87150daa1a5432a86150baa16 else (if page < 88 then 0x5532aa6154baa96552aaa51549aa925522aa415472a8d5518aa2d5452a895510aa1d5432a855508aa0d5412a815500a9fd53f2a7d54f8a9ed53d2a7954f0a9dd53b2a7554e8a9cd5392a7154e0a9bd5372a6d54d8a9ad5352a6954d0a99d5332a6554c8a98d5312a6154bea97952eaa5c54b6a96552c2a57 else 0x55baab7156daada55b2ab6156baad655aaab51569aad255a2ab41567aace559aab2d5652ac95590ab1d5632ac55588ab0d5612ac1557eaaf955eaabc5576aae955baab6556aaad1559aab25562aac1557aaae555aaab1555aaaa5552aaa1553aaa6554aaa91551aaa25542aa8154faa9e553aaa7154daa9a)) else (if page < 90 then 0x6638d0f9af031685ac8cf89ab1355065b8aea5ab731015b9ebb5d76635d26812c88d9ba311a63dccb89b02360c5650ac8558eab19562cac255842b06560aac115812b0055feabf957e2afb55f2abdd57b2af455e6abc9578aaf055dcabb55762aea55d2aba1573aae655caab91571aae255c2ab8156faade else (if page < 91 then 0x57eac5dd62531906b8cd571a702c4d5896cc79add333b6abcaeb17e32f5a5c2cb36199fb4255746ca7d71930fe5a7cc5b161530c66382d05d6bdb17d5ca2c8f18e5adf6691ab685715ad5b5cf6d751ab5af5c6ae4d0a570e349d6584b40d9a82e4b677ebcd98f7b2d16870d1fd9ebb1606560c991998b5a5 else 0x166db0e75fb6b1dd9e0ac0468d0bd09a7fad455adcc3f55ec35a8)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<11153 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-11153)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 14, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5838) : wantedMask i=outRhs i := by
  by_cases he0_46 : i<2944
  · by_cases he0_23 : i<1472
    · by_cases he0_11 : i<704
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
        · by_cases he5_8 : i<512
          · by_cases he5_6 : i<384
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
          · by_cases he8_9 : i<576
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
      · by_cases he11_17 : i<1088
        · by_cases he11_14 : i<896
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
        · by_cases he17_20 : i<1280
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
    · by_cases he23_34 : i<2176
      · by_cases he23_28 : i<1792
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
            · by_cases he26_27 : i<1728
              · have h := outPg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := outPg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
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
      · by_cases he34_40 : i<2560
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
        · by_cases he40_43 : i<2752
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
  · by_cases he46_69 : i<4416
    · by_cases he46_57 : i<3648
      · by_cases he46_51 : i<3264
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
        · by_cases he51_54 : i<3456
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
          · by_cases he54_55 : i<3520
            · have h := outPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · by_cases he55_56 : i<3584
              · have h := outPg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := outPg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
      · by_cases he57_63 : i<4032
        · by_cases he57_60 : i<3840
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
    · by_cases he69_80 : i<5120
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
        · by_cases he74_77 : i<4928
          · by_cases he74_75 : i<4800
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
      · by_cases he80_86 : i<5504
        · by_cases he80_83 : i<5312
          · by_cases he80_81 : i<5184
            · have h := outPg80 ⟨i-5120,by omega⟩
              rw [show 5120+(i-5120)=i by omega] at h
              exact h
            · by_cases he81_82 : i<5248
              · have h := outPg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · have h := outPg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
          · by_cases he83_84 : i<5376
            · have h := outPg83 ⟨i-5312,by omega⟩
              rw [show 5312+(i-5312)=i by omega] at h
              exact h
            · by_cases he84_85 : i<5440
              · have h := outPg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := outPg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
        · by_cases he86_89 : i<5696
          · by_cases he86_87 : i<5568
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2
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
