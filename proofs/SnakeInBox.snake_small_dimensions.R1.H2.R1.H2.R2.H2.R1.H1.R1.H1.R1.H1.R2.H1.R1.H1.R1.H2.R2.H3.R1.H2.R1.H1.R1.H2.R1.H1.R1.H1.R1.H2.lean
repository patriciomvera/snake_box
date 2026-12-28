import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 36).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3500d2033c0ce03300cb03200c503100bb02e80b202bc0ae029c0a5028409a02540940244090022c089021807b01c006d01b006701940630188061018005f017805d01700590154054014c052013c0480114043010003d00f003b00bc02c00ac02a0094024006c01a00640180058014 else 0x5ac16a0590161057c15e0574157054414e053414c052c14a052414505101430508141050013f04f813d04ec13a04e413804dc13504d013104c012f04b812d04b012a049c124048c122048010d043010b0424108041810404040f503b80ea03a00e603740dc036c0da03640d8035c0d5) else (if page < 3 then 0x90023e08e423808d023308c821f086c218085c21107fc1fe07f41fc07ec1f307c81f107c01ef07b81ed07b01eb07a81e507901e307881da07641cb07281c9071c1c607101c307081c107001bf06f01bb06c41b006941960654194064c192064418d063018b061418405f417c05d016c else (if page < 4 then 0xb742db0b642d80b5c2d60b542d40b4c2d20b442d00b3c2ce0b342cc0b2c2ca0b242c80b1c2c60b142be0ad82b40acc2b10ac02ad0aac2aa0a9c2a40a8029f0a7829d0a602940a4428d0a2027109c026f09b026b09a826909a02670998265099026309882600978259096024d0928243 else 0xf203c70f183c40f043c00ee03b50ec83b10eb83ac0ea83990e543940e283880e1c3860de03760dd43740db836a0da43680d8c3610d7833f0cf833d0cd83280c983250c903170c583150c503130c183050c103030c083010c002fe0bf42fa0be42f40bc02ea0b9c2e50b902e10b7c2de))) else (if page < 7 then (if page < 6 then 0x11d047311c8469119c46311804581148451114044e113444c112c44a1124448110844010e443610d042d10b042b107841c106c418105c416103440c102c40a10244080ff03fa0fe43f80fdc3f60fd43f20fc43ef0fb43ea0f9c3e60f903e00f743dc0f583d50f4c3cf0f303cb0f283c9 else 0x1464518145c51614545131448511143c50e143450c142c50a1424506141450414044fa13b84ec13ac4ea13a04e413884cd132c4c913044c012fc4be12f44bb12e84b912e04b712d84b412cc4b212c04ae12b0498125c49612504931238488120c47e11f447c11ec47a11e447811d8475) else (if page < 8 then 0x18f863518c0629189c6251868616185460d18005fd17e85f917c85f017a85e517605d117205c217045bf16ec5b316a85a916a059f167859d1668598165859516405871618581160057f15ac54d1530546150053f14f853d14f053b14e853914e0537148c5221484520147c51e147451b else (if page < 9 then 0x1e107821de07771dd87741d7874c1d2c7471d0c73e1cf473c1ce07341cbc72e1c9c71e1c7071b1c4c70c1c2c70a1c247081c1c6fd1b306be1ac46a81a9c69f1a746951a246831a04668199c6651990663198465f197865d197065b19686591960657194c64e193464b19286491920641 else 0x209c8242088821208081f2074818205080d201c80220047fd1ff07fb1fe87f91fe07f71fd87f51fd07f31fc87f11fbc7ee1fb47ec1fac7e61f8c7e21f847db1f607d51f507d21f387cc1f2c7c51ef87bd1ef07bb1ee87b91eb07a81e787961e547941e447901e3c78e1e287891e20786)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x28e0a3728d4a3128b0a29289ca1b283ca0a2820a072818a0227909e127509d0273c9bc26e49b426c09aa26a49a525f097225c49702598957254094d24f492e246891723e88f523bc8ee23a88e4236c8d923608d623548d223388cb22ec8b622ac899224888e222488321c886f213c846 else 0x2c6cb132c38b092c0cafd2bc4acc2b0cabb2a3ca8e2a34a8c2a2ca8a2a24a862a14a842a0ca822a00a7f29f8a7d29f0a7b29e4a7829dca7429cca7229c4a7029bca6e29b4a6c29aca6929a0a672998a64298ca622984a602978a5c296ca5a2960a512938a4d292ca492904a4028eca3a) else (if page < 13 then 0x3ef8fa33e7cf9e3e74f963e40f703dbcf6e3dacf6a3d84f5b3d58f513be4ef43bccef23bb0ee73b7ceda3734dcc372cdc83718dc036ecdb636c4dab3684d653590d633580d5f3578d573548d4d351cd4234e0d1333d8cf533c4cf033bcce93390cde3364cab328cb222c84b202c74b1c else (if page < 14 then 0x47251be46ed1af46b11a0466d18d45fd170458d158454513544a111c445110c43fd0f543b90e6433d0c643050ba42d10b042ad0a742990a54161057415904f413904d412904941210454111043410903f40f9019406101740510123fd8ff53fd0ff13fc0fef3fa4fd03f3cfcb3f24fc3 else 0x508141f507941d507141b5061414504d4125045410503d40e503540b50293fc4fed3fa4fe53f04fbd3ed4fb13e94fa13e74f993e54f913e34f893e14cc132e4c893204c612e94b612c84ae52b54a9529b4a2d27a49a5258495d246491123b489521548111f447991e547611d747551ca))) else (if page < 18 then (if page < 16 then 0x52ad4a552914a3528949a5265497525949552514935249491524148f523948c522d48a5225488520d482520548051fd47e51f547851dd47651d547251b946851994655191463518545f51794595159455514d452514545051354485115443510944150fd43e50f143a50e542a508d421 else (if page < 17 then 0x564558d55f557955dd57555c956d559556255715595561554554554f553154554ed53754d553354b952b54a5523548151d5455513544550f541950554094f953e14f553c94ee53b54ea53a54e453714d953614d553314c753194c553114c352ed4b952e14b752d54b452c94b152b54ac else 0x5b0d6c05af16b95ac56a25a7d69c5a6d6995a496825a0567d59e967759d966e59b1662597564f5929643590964158f563c58e563658d563458cd632588161f58516095821607581560057f95fc57d95ef57b55e9578d5dd574d5d157395c956e55b856c95b156c15ae56b55aa56a559f)) else (if page < 19 then 0x5e5d7965e5578d5e297865e0d77a5ddd7725dc17675d857605d717545d4574d5d2d7475d157445d097405cfd73b5ce97355cc57305cb172b5ca97285c9d71e5c717135c4970c5bf96fd5bf16fb5bd16f35bc96f15bc16e75b916e35b856df5b796db5b696d65b556d05b3d6cd5b216c6 else (if page < 20 then 0x62cd8b062bd8ad62b18a662958a3622588861ed87961dd87461cd86f61b586c61a5866618585e617185a611d846611583f60f983d60ed83860d983360bd82c60ad824601d7fc5fcd7ee5fb57e25f757dc5f557d45f417ce5f357c95f0d7c15efd7b95ed17b25ec57ac5ead7a35e7d799 else 0x6865a16684da0568019ff67f59f967dd9f567c59e0677d9d3671d9c267019b966a19a166659966649990663998165ed96a658595e657195a6555954654d950652993464b592c648d921643190b642990464018fe63f18fa63e58f863dd8f463c58eb63998df63798dc635d8cd63058b4))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then 0x6d2db466d15b406cfdb3e6cedb396cb9b236c71b1a6c65b186c5db166c41b0e6c35b056bf5afb6bddaec6ba1ade6b6dad36b49acd6b29ac86b15ac46af5aa26a7da946a39a8c6a11a8269fda7e69d9a7569d1a726979a586959a4f691da3768cda2e68b5a2968a1a27688da226879a1c else 0x7231c8a7221c87720dc817201c7571c1c687191c637189c5d7171c5a7141c4b7121c4470fdc3d70c9c2f70b9c2b709dc237069c15703dc036fe5bf56fcdbec6fa5be26f85bdf6f59bd46f45bcc6ef5bbc6eedbb96ed1ba56e89b9c6e61b976e45b896e11b806dedb766d8db626d5db56) else (if page < 24 then 0x76a5da77699d9f7671d9b7669d977649d897621d877615d7a75e5d7875c9d7175b5d677595d5a7555d537549d4d752dd437509d4074f9d2f74b5d257491d237489d20747dd0d7431d0a7415cfd73e1cf073b5ce47379cd47349cd1733dcc57309cbd72f1ca87281c9b7255c947241c8f else (if page < 25 then 0x7979e5b7959e527929e497921e477901e3e78d5e3478c9e2d78b1e2b78a5e277899e257885e1f7875e177855e14784de117835e0b7829e05780ddfd77f1df977dddf577c9deb77a5de8779dde57791de37769dd27745dcd7705dbb76e9db976d5db476c9db176c1daf76b9dad76b1dab else 0x7cf5f3b7cd9f347ca9f287c99f247c41f0f7c31f057be9ef57bb9eed7badeea7ba1ee67b69ed37b3dece7b31ecb7b29ec97b21ec37af5ebc7ae9eb57aadeaa7aa5ea67a91ea07a7de9c7a61e947a4de8e7a31e8a7a15e847a0de827a01e7f79e9e7079bde6c79a9e667989e617981e5f))) else (if page < 28 then (if page < 27 then 0x811204180fa03980d602d80aa025808e020807e011804200e801a0007ff5ff77fd5ff47fb5fe97f95fe47f8dfe07f7dfde7f65fd87f5dfd57f4dfd27f2dfc57efdfbd7eedfba7ebdfa87e95f967e39f8c7e2df897e21f857e11f827e01f767dd5f747dcdf727d9df657d75f5b7d31f46 else 0x854e152853614a85261458512143850a13f84da13384ca12f84ba12b84aa129849a125848a11d843210184020ff83b60ec83aa0e483660cf82fa0bb82ea0b982e20b782c60af82ae0a982a20a5828609f826608d821608481fe07e81f607981da07081ae069819a064814e04f813a045) else (if page < 29 then 0x88f623c88ee23a88e623888de23688d623188b222b88aa229889e2268896224888a221887e21e887621c886e21a88622178856214884220f883620b882a209881e2068812203880a20188021ff87fa1fa87e61f787be1ec87aa1e9877e1da875e1d0871e1b586b21a7862a16c858e154 else (if page < 30 then 0x8b5a2ce8b322cb8b2a2c68b162c28afa2bc8aea2b78ad62b48ac62b08aaa2a88a922a38a8629d8a662978a5a2958a4e2928a3e28e8a2e28a8a222878a1228289fa27b89de27689d626e89b626c89ae268899e266899225e8976259894a251893e24d892e248891a242890624088fe23e else 0x905240f902e4098ff63fb8fea3f78fda3f48fa23d08f0e3bb8ede3b38e7e39e8e7639b8e563918e3638a8e263848e0e3798dde3648d8635f8d7a35c8d5a3518d1e3418cee33a8cce3328cc232e8cae3208c5e3168c563118c3a3048c0a2fc8bee2f78bda2f48bce2f08bae2e58b7e2da)))) else (if page < 36 then (if page < 33 then (if page < 32 then 0x95ea57995e257795da57595ce57295c656e95b2569959a564958e561958255e95665529546550953e54e9526547950e54194e653894ca52f94b250c93ea4f993d24d793324a4928e4a2927e49d9262492923a486921646a91a2467919a465918645f917645a914e43a90e2437908e415 else 0x984a60f983660c982a60297f25f797ae5d897525d197425cf97325cb972a5c797125c396fe5be96ee5b896de5b696d65b396c65b096be5ae96ae5aa96a25a796965a4967e59a96625979656593964a591964258f963a58d963258b962a589961e5869616584960a58095fe57e95f657c) else (if page < 34 then 0x9d4a7479cda72b9c3270b9c2a7099c1e7059bf26f39bca6f19ba66d89b2a6c89b1e6c69b126bd9af26ba9ad66aa9a9a6a59a766929a3e68e9a3268a9a1a67d99ee676999e659995e64b99226469916642990664098fe63d98e663898de63398ba62c988e622987261b986a619985a613 else (if page < 35 then 0xa4128ffa3d68e7a39a8e4a38a8dfa3728dba36a8d6a3568d2a3328c7a3028b7a27e899a25288ba21e886a212879a1de86ba18a84ea12283ba0de832a0ba828a0427dd9f727c99f0e7bf9ed67b39ea27939e4a7909e3678a9e167829df277b9de67779dda7759dd27709dba7639d8a75c else 0xa6e69b5a6d29b3a6ca9afa6a69a6a69699ea67298fa62a989a61a984a60a981a60297fa5ee978a5d6974a5ce971a5a2967a59a964a58695fa57695ba56a958a55e956a552953a53e94ea53294ba526944a50693fa4e6937a4da92da4b292aa4a6928a49e925a48a91aa45690ea42a908))) else (if page < 39 then (if page < 37 then 0xaac6ab0aabeaaeaa6ea94aa4ea92aa3ea8eaa2ea88aa06a80a9f6a7ca9d2a6ba9aaa67a96ea55a94aa40a8faa39a8daa32a8c6a30a8b6a2ba89ea22a86ea16a83ea08a80a9fca7ce9efa7ae9eaa7969e2a76e9daa75a9d4a74e9d1a73e9cca72e9c7a7169c3a70a9c1a7029bfa6fa9bb else (if page < 38 then 0xaf2ebcaaf26bc7af1abc5af0ebc2af06bc0aefebb6aea2ba2ae7eb8aae1eb85ae12b82adf6b7cadeeb79addeb76adceb71adbab6dadb2b6badaab63ad8ab61ad7eb5bad62b57ad52b50ad2eb4aad1eb46ad0eb3dacd6b2bac56b14ac2ab01ac02afbabdeaf5ab9aae1ab7aacbab02ab7 else 0xb662d97b642d8fb63ad8db632d85b612d81b602d78b5a6d47b4bad03b3fecfeb3f6cfab3e2cf6b3aeceab38ecd1b33accdb32eccab322cc4b306cbfb2facbdb2f2cbbb2d2cb3b2c2ca0b26ac8bb20ec7fb1f2c7bb1d6c4bb11ec3cb0c2c23b07ec1bb06ac00affebfbafdebf2afc6bd7)) else (if page < 40 then 0xb9c6e6eb9aee69b9a2e66b996e63b98ae59b962e55b952e52b93ee4eb936e4cb91ae44b90ae3cb8eee3ab8c6e1eb856e13b842e0db82ae09b81ee02b7fadfcb7eedd5b74edd1b742dcfb73adcdb732dcbb716dc4b70adbcb6eadb5b6cedb2b6c6daeb6b6da1b682d9eb676d9bb66ad99 else (if page < 41 then 0xbc9ef26bc92f21bc7ef1ebc76f1cbc6af15bc4af11bc42f0ebc36f0bbc26f07bc1af03bc02effbbfaefdbbf2efbbbeaef8bbdeef6bbd6ef4bb9eedebb72ed7bb36ec8bb12ec1baf2ebbbaeaeb5babeeaabaa6ea5ba8eea0ba7ee8eba2ee87ba06e80b9fae7db9f2e7ab9dee75b9d2e73 else 0x3040c0e6fdbbf6afd9bf62fd7bf5afd5bf32fcbbf22fc4bf0afc1befefbdbef2fbbbee6fb8bed6fb4be92fa1be72f92be36f7bbdb2f66bd76f5bbd5ef50bd3ef4dbd26f47bd1af45bd12f43bd0af41bd02f3fbcf6f3bbce6f38bcdef35bccaf2ebcb2f2bbcaaf28))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2683 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 59, refAt (2624+i.val)<12353 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2683) : refAt i<12353 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7299, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2683) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7299, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 108300905697454569 64952539288112498 45250253131024178 4585476833094114) (.w4 376272547845702614 374442978008312282 242147672003159706 145734384511156230)) (.seq (.w4 140246502749312902 173852449642188694 71715862997700422 285910185486781170) (.w4 194968124096580562 51028671800084126 31740407519583310 195031254553794782))) (.seq (.seq (.w4 109987122562534645 12174726911300678 7248377963681154 225116649928458250) (.w4 223992536736798118 92405678172734342 71715601142057882 90147676373976886)) (.seq (.w4 103239672994793262 102390807138996110 74803991552263430 356843069614656614) (.w4 19352459260668306 12144560445400974 7248377951228998 227366061740331522)))) (.seq (.seq (.seq (.w4 24136520075384650 267052882420891650 31739389750611190 345162381996269326) (.w4 105348910249092014 377108116604917158 211883696876358966 45248156924979682)) (.seq (.w4 64248628478414606 64671626892609434 356851328834799402 140389924699835254) (.w4 181914686626136614 64952393484012382 4619763726616370 58766725606082237))) (.seq (.seq (.w4 62699927631634030 140389924675201458 356843357048997326 4440374837356430) (.w4 140386609070678042 313776096692316643 377250207289773210 103803748487072666)) (.seq (.w4 64530112032346966 113224058949017534 374443549221398430 4440331778762394) (.seq (.w4 377257942183256090 377145568746734466 51159440871335305 277049831162315654) (.w4 377109469800107162 24570153079081906 113226756192798158 140108449943715970)))))) (.seq (.seq (.seq (.seq (.w4 375144500533864334 347703447909247378 13872403250981339 49194444817270518) (.w4 232292896035243650 228350236496300862 62702590602454990 120119586001454046)) (.seq (.w4 356280119658614090 40466603450017694 261281017711624198 58618738251990718) (.w4 279578573684179934 109715564673043634 19780972371050898 356285775996459338))) (.seq (.seq (.w4 64248628478414610 119699211739138038 74803991645858194 21747187131026526) (.w4 12173803492384523 78900826937846 71711653843904354 45389753462884150)) (.seq (.w4 105060674747433950 103805324534025358 219594199565019022 314061179435421598) (.seq (.w4 119979677385688690 92405102589058826 374575898311068766 322791262967892906) (.w4 64952539288250254 65374562735949618 103803507724328894 45399266866562806))))) (.seq (.seq (.seq (.w4 356843352843027422 214418297641346714 150659784134298962 40463323044713850) (.w4 61302654479043678 316026375882999122 234404993447301090 103797881367498422)) (.seq (.w4 316064880261006602 364300781944381813 31595989198514154 79612926854110) (.w4 31738075634013770 364302388254543186 143914615347684118 4578179685097466))) (.seq (.seq (.w4 356280617584493534 64952539258490638 64530112032343858 374435740735184830) (.w4 4619763792678030 104078566008490505 247633076162464862 313352020021282462)) (.seq (.w4 119981876482873446 252698148424426187 140952651193713918 353044390025626) (.seq (.w4 40322611161661454 57069053731473062 216631763338346 313357491935320014) (.w4 138278819323905454 119841632891243466 99017612842574546 137996322214710022))))))) (.seq (.seq (.seq (.seq (.seq (.w4 325739560701600094 135752180521697410 64953359584922502 65374562735949618) (.w4 64530112032346966 374435740735184830 4619763792678030 52150036360533989)) (.seq (.w4 58624184236150935 104500791436058778 103798040458634182 285910202667174514) (.w4 230081219837756090 104224058258432153 288023661728048722 154466413722536882))) (.seq (.seq (.w4 52151281761977866 135604235843339530 90144339184519158 103239672994793262) (.w4 374435740661908006 113082711512131470 188068512538634142 90434107779515842)) (.seq (.w4 188660533757674926 66079070780329298 228350923757522014 130960238094913206) (.w4 90567741416476286 119697983336024710 104498639850121118 90147676614235450)))) (.seq (.seq (.seq (.w4 64953359560673070 374435212675581746 65516172315134890 347696107744069442) (.w4 169800696818865467 262550360833988670 158544768796661718 8515122741451990)) (.seq (.w4 23855006547378194 184162444667328914 3308565904688578 48913172809843310) (.w4 34560015113322502 356277701575639590 377391235459032730 227362376687750238))) (.seq (.seq (.w4 293657709428016578 340939754651850042 103798040458634182 174164636913044082) (.w4 285910176896584194 119697983336024926 113082711512131470 376968989760232770)) (.seq (.w4 203165991550790086 111364373771790238 284224891910689722 284265414833416094) (.seq (.w4 269871549411299581 19352368881926402 245842169244484566 111405196330601809) (.w4 71032581331786 137997499033522674 24559746377913658 113085868285166118)))))) (.seq (.seq (.seq (.seq (.w4 376273179298565450 356850774623857062 64671627174546310 376307470473037610) (.w4 364866072593242081 109962668131026386 236512478327939146 52436046740007054)) (.seq (.w4 45249063218777838 65374562735956934 204704392778686398 376968525834814534) (.w4 257057041829005018 62989876643824030 356851328590876018 365119378150991758))) (.seq (.seq (.w4 134897537583220054 225116306671206406 376974186574063758 22167659857118938) (.w4 322784618795565074 140389924666025870 121106530833072542 221285665076750238)) (.seq (.w4 47932279738404786 219339377853278470 132515720717215310 140249183117840050) (.seq (.w4 62981406884564258 374442977771717574 370668337406060899 13029386755319945) (.w4 225109631951898258 21745863962336394 289156351773443410 158832311256321942))))) (.seq (.seq (.seq (.w4 94656743520799074 64953411131346286 366033633823098674 222275324942953) (.w4 111677003233821042 148841226332612902 289156351773443410 33999251123546466)) (.seq (.w4 103804770484553470 140389924699835266 113223754021145510 116717938845624722) (.w4 29206613090707562 65515768314528586 64671626988029762 109962346122512170))) (.seq (.seq (.w4 344880344361541706 117455593881675402 275504815593554870 215120470076624238) (.w4 300550638115949402 115625126042210118 352245309974146 145318331026572474)) (.seq (.w4 356286802579098522 64248628508167950 64811595606853798 174164636913044082) (.seq (.w4 285910176896584194 45247547165838210 21747981477815418 132513530074170422) (.w4 9677202 0 0 0))))))))
def a0 : List (Nat × Nat) := [(1505,279803768244486409549238321183),(2668,42207857139703960719601180409113993246),(2680,28580694044513990066724987059235561501),(416,190077058360959055446772481255529446228698116925939716),(1061,2832368885889039257407262238526078722832179205),(368,788660724934921828905228272714552895588693585186124094062471195787268),(1746,5753724305070008690738961348392307049216843780),(2673,510093261013304258494051385360),(2678,4259850713966131903763422064213416486520479749),(2595,2832513178574351437185168950726675537454555201),(2633,240184246304657139756861464587),(420,128720113934821616958449538134559797823179579598299140),(2648,2832473704988453168822682164659549404846891066),(2603,526796985012157900716325324934864582484025),(73,104912667526605272209804384953468774904122889190762867148013690885)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 10390000815243557 31888420687912601 33717235026165778 219342904237557114) (.w4 105348910204524802 21745099492491558 132367651790192642 97886091021323914)) (.seq (.w4 64671626886186806 118294139163838250 347692409843296658 332494371677045031) (.w4 115618232887091274 64248628452986638 65374562735956934 92396177718845374))) (.seq (.seq (.w4 322792856635772006 52571625152161434 103100357187241431 356284405877904466) (.w4 14569532039433094 244295985651059858 218920176397518409 337137673522585238)) (.seq (.w4 115618516285987614 57491266147255766 47921842817795646 174170486827319314) (.w4 285910176896584194 14569635152727950 104500834288740806 70450445316984526)))) (.seq (.seq (.seq (.w4 4293105766042726 140394468682173586 356850774531313390 52611247290132882) (.w4 102817615390643413 275637040347285858 63967127915138414 363317234294787030)) (.seq (.w4 356281055631443062 76775287125773190 65515729693771574 64671626988029762) (.w4 4296103581124394 108308872519950362 374435543201294790 363359621578696606))) (.seq (.seq (.w4 52601613380162849 103095796134907065 103664033074053470 183075178216492178) (.w4 365535702233322273 120831541348467602 33428737838486306 300548026725504082)) (.seq (.w4 304066013228109638 98589778463100118 90147676373976886 140249182846125870) (.seq (.w4 4296103620840402 374435543201292314 94092844428502942 135750032805660486) (.w4 13018439072415746 212847893873722 134906733193402622 131519562213205658)))))) (.seq (.seq (.seq (.seq (.w4 24278245404120742 246794518228182390 45247547132028814 372743553858470010) (.w4 356851328590876566 225109619111559538 224124452401250922 20874631207127962)) (.seq (.w4 12465758299557542 275637529973818250 63967127915145382 21745512075693014) (.w4 224124456648376690 322784618894530814 64953338122413966 64671626988029746))) (.seq (.seq (.w4 14569940231063338 10353029408425222 140397127330376034 347702855220137106) (.w4 117448095105984599 120826387536090978 92818952877576818 37939359646157442)) (.seq (.w4 370640424172453890 328132982736225214 289156257382209818 118290303838912806) (.w4 356850774540094470 64811595606206866 285910176896584194 372789033128634822)))) (.seq (.seq (.seq (.w4 10383429506241393 278172767489950917 140389920370923194 353326310572002198) (.w4 33991726355912150 105485902205492962 7400097849747766 351863060496958)) (.seq (.w4 105349296491660666 10347394532189142 270850750230498206 43137390992754186) (.w4 333196005848974390 103804787674910390 64953411131353490 104922961078585138))) (.seq (.seq (.w4 41176588077041438 10390000525050270 257068513666606733 14567096756145062) (.w4 79034155627152646 33428574588308754 339672816840149886 70375299816286)) (.seq (.w4 173179139476888142 118715612974090370 289145301146868826 64952913172693286) (.seq (.w4 104924082065049394 45247547058751262 347272941830606530 347702838023883654) (.w4 115204743258865959 326867307396926626 103372804127398610 331369304794530742))))))) (.seq (.seq (.seq (.seq (.seq (.w4 104642413807609438 13159180994290006 641584406529350 37930069563867146) (.w4 49048520095498858 132514513825890306 94086019716550414 174164636913043706)) (.seq (.w4 140246876448819714 14567586346108702 104928149256602886 285910185486781030) (.w4 347272941830605746 106478782982851462 246477907395674406 79532219239294))) (.seq (.seq (.w4 235103634523098042 371335994259870522 10347454884159514 347272941653794402) (.w4 356850774448211206 98589469242362758 90147676373976886 140394369920599854)) (.seq (.w4 347693221319478182 329542693863325991 101683314312021846 356282176943754306) (.w4 103655138066630646 369974562509491354 31879379884903549 33576437369605250)))) (.seq (.seq (.seq (.w4 322792718960886722 228065115009517114 50876621413624270 177407702441724854) (.w4 103797365890155974 64811595593230738 64109127974592446 54396196781359818)) (.seq (.w4 21752207721178938 132367651820208130 347702854976481166 51722579922299155) (.w4 74531784358855370 329540288729910298 71709119805330786 104921775461829342))) (.seq (.seq (.w4 216776795281492610 639196390162866 104498948801897430 369939034643961946) (.w4 21745404437929490 132367651820208130 285919634451015566 41167671832153998)) (.seq (.w4 369974283563109510 212903916017737 54396703673221122 40191099563480714) (.seq (.w4 134476248571380282 274087514909641606 203049778107064346 98167827755636621) (.w4 104783391576891842 203020697103433734 322791262967894050 98598037450067730)))))) (.seq (.seq (.seq (.seq (.w4 65516172075403062 64109128110245698 289153534380680314 112811969649905558) (.w4 329510925286320030 80294106614270154 15275560270500802 101965970409720962)) (.seq (.w4 73527723629706 145735032844654018 255376270986651014 112380480036209194) (.w4 226104788912250466 328560945970875314 369937312407555230 41166031123713158))) (.seq (.seq (.w4 104931172849484490 374435255640074126 64811595606854246 174164636913043706) (.w4 285910176896584194 347696249342339526 61292999431858531 132367883789211746)) (.seq (.w4 268457178052591911 104507963996308366 120264459536246670 132513530074169666) (.seq (.w4 111648206694066578 120970715589453414 374435757915580302 203829912738015134) (.w4 273385927756546446 343759937549967434 51024656144075618 322225323755242386))))) (.seq (.seq (.seq (.w4 268463633231061974 300967121003283050 356280944065711798 71707711029579538) (.w4 64811595577362598 285910202667174514 356851328590876558 341087723902445210)) (.seq (.w4 64952539510540370 51063134883874610 51020747615182473 33991267013036954) (.w4 275118032455404914 115624468925980249 256497296047543582 276626691034775554))) (.seq (.seq (.w4 275783395579986310 340095548697018438 77901367674871434 285910185486780270) (.w4 45673599470469242 374435543183328198 336406177452468126 322088151058416526)) (.seq (.w4 62280030207808294 121105646220544982 93944461889316750 65234615494313782) (.seq (.w4 374435543336814394 140394468729497502 66085907199272602 280146253519719242) (.w4 103655567566637958 33717501200770602 280184045181668566 0))))))))
def a1 : List (Nat × Nat) := [(1976,1159409361415776231501552017218777895610631567460886924302307597475866),(2467,2292152472784005990885330826666015),(2455,911196408632662859226341187629),(1442,187094134388929774567289842376516677207611721413664772),(2648,34231779280658337673898157375306022928),(73,408381046782883730099874137579438878220293),(1907,2286098637324268823251706890174625258842349573),(1593,18819119679275192190862377520728162706960006258693),(362,190085919740596254503810481069800509686659055371681871),(1954,190085919595640048752862528679177315318440674948816900),(1990,3359385888384117609045829125115840627437214687394592448516)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 105633889667062293 33715177692793582 120967399877186610 325887990431557110) (.seq (.w4 224274011960708050 113226614469364250 135611460251749722 64953359562910098) (.w4 65374562735949618 174164628322847270 285910176896584194 347703340333476294))) (.seq (.w4 120692757977667815 356850774444287626 75227222261407371 111959496244532006) (.seq (.w4 356850774466304878 280175931897219974 274403895038647925 278316820946816113) (.w4 275074610304328642 64953217892951966 65093079166814002 274368891065802686)))) (.seq (.seq (.w4 70714509303314 140108209197884670 235007032229825414 68612809151288701) (.seq (.w4 61435171722954826 49050323964470906 145036675763604234 326725294088065650) (.w4 10347394707956674 372605079591126470 107737809464921102 135611460138765314))) (.seq (.w4 70018878349707998 65234615493789478 37933033312945978 224265851518918262) (.seq (.w4 132514513621680450 376265951105060530 235007032229825414 108723393005161585) (.w4 274378623657117434 11336211863248402 132367651820208130 103805380387613026))))) (.seq (.seq (.seq (.w4 320814709476140942 338694947051317599 215120427097729374 51722579697534462) (.seq (.w4 374442977868717438 285910185486780314 21752207666119370 132367651820208130) (.w4 111932078254008206 278316820770661786 346991466853901250 64953217892951966))) (.seq (.w4 65093079166814002 71032568881086 356280991311668478 84522990687200922) (.seq (.w4 106893436276647342 135745445820435446 64953359589378782 65374562735949618) (.w4 174164628322847270 285910176896584194 203550031394704338 322787230195714998)))) (.seq (.seq (.w4 278312061966035294 97894350243958046 372751963195508534 333196005848981010) (.seq (.w4 224276060527201974 111923965060786630 325887990441379922 346991531053353498) (.w4 270857669597404850 333196005839274602 356850774557920950 91420425543945998))) (.seq (.w4 376270400404653886 347698809359372174 104507367191386647 372611002609114858) (.seq (.w4 356280557655756134 372754720852879262 140392815351634150 173177485914447599) (.w4 77384779506170 2463178789425542 4293260177113998 143312706853347354)))))) (.seq (.seq (.seq (.seq (.w4 347700689267697306 286094740437376959 66611626296286125 347694001932183194) (.seq (.w4 146764626835834731 121777504801067001 347700706427512474 173645487136743375) (.w4 145843696914206789 347699585463461530 249925205896371131 287006554535566273))) (.seq (.w4 347700728056227482 250206680873344995 151618233199042537 347700740815038106) (.seq (.w4 155490351121997807 287708996436825913 347696772392003226 157742150937776511) (.w4 323454729341178225 347700753859978906 157319938472321019 323741285264204781)))) (.seq (.seq (.w4 347696720885950106 288205802764669263 324017670704664937 347700762450437786) (.seq (.w4 288487277741645827 288696581216870409 347701874814068378 289472440161051663) (.w4 289963257266774061 347697279200241306 250769630827287383 290100442817172289))) (.seq (.w4 347700822548391578 171112212343988283 172166005283168325 347697197486155418) (.seq (.w4 170971474855498507 175544800220357697 347697317748385434 291161290022884219) (.w4 180047321810935893 347697515321075354 291583502488343603 180328809672548449))))) (.seq (.seq (.seq (.w4 347701947727586970 327330824563893331 327541313413915737 347700887007766170) (.seq (.w4 292568664907751543 292918830421581949 347700908450358938 293413089838669963) (.w4 327821753303507093 347700929957701274 293976039792615583 294326248254808229))) (.seq (.w4 347701973603559066 184623011238683755 183988070269132977 347700964183484058) (.seq (.w4 328315986983297215 328384750501568705 347697682962949786 186734073565975759) (.w4 188913916721307857 347700989957875354 190674723243598039 295875425778607237)))) (.seq (.seq (.w4 347699637142791834 196304222783052779 196935966442463453 347702037937366682) (.seq (.w4 251614055758210215 330214372209926369 347697957842560666 196585697760024015) (.w4 195528600148844773 347699645639272090 330567786799078387 330778374430336181))) (.seq (.seq (.w4 347701015859799706 330989999264538863 331058814319927537 347701024449996442) (.w4 297072264539316471 206929410447451341 347702085191313050 332256636660917459)) (.seq (.w4 332325464600027389 347701037336077978 332678849126375683 297704051054551301) (.w4 347702119635592858 297916689470235891 297986621247923457 347701063073900186))))))) (.seq (.seq (.seq (.seq (.seq (.w4 212066821493530907 298264363898050413 347698378719602330 251895530735179607) (.seq (.w4 333874693663433997 347701075992225434 241340219098702119 298971805141247253) (.w4 347700277095802522 299183326866611775 262378185563119173 347700208342247066))) (.seq (.w4 334226961499725311 334294999163018781 347699847631971994 254147330550963375) (.seq (.w4 299675505467925793 347702175472002714 334789911453672743 275186113047241021) (.w4 347702184039130778 279339340990031151 277437234256092869 347700517593917082)))) (.seq (.seq (.w4 282294828248243999 299533715712581965 347700582039004826 282717040713703259) (.seq (.w4 280533325855923785 347700367272945306 300168489286016659 279970384492437073) (.w4 347700607790589594 273569103962087283 299816277316019521 347700599219136154))) (.seq (.w4 335915811361562475 283068529086637389 347701136074450586 300731439239962975) (.seq (.w4 301222599932584301 347701183335999130 304390613940609419 305444836252393941) (.w4 347701290714113690 307627576175796719 307837463748747817 347701363730785946))))) (.seq (.seq (.seq (.w4 308753476083687987 308963398015328841 347701398091572890 309738638503092819) (.seq (.w4 309948590498587237 347701432452228762 310442325945524851 310933774391911033) (.w4 347701458222950042 311849700830388875 312059717248426657 347701492583736986))) (.seq (.w4 312553388272820907 312904167948362425 347701535534196378 343374898251342547) (.seq (.w4 315859715333366513 347702300041127578 317197725392872859 318956034566464329) (.w4 347701750288197274 320997637582005147 342882077601768889 347702317246162586)))) (.seq (.seq (.w4 336197286338536875 342459968215918105 347702433209886362 342811948297397783) (.seq (.w4 340348704027125085 347702403143149210 347737760390489595 366280538414587977) (.w4 95496013649913758 96760169627716362 78188549556113438 157418293123157062))) (.seq (.seq (.w4 356843004851850262 64953217826490150 320533011265455922 356282009130435466) (.w4 320565851432495006 157418293396837037 101683263009131542 64248628714087318)) (.seq (.w4 25123619564358254 268741645449013134 316451564817813882 61864573734814094) (.w4 774466362213954 50877330059755538 110690629658154614 111958259133781042)))))) (.seq (.seq (.seq (.seq (.w4 68472930913160306 64952758267480686 64671626988029746 25124805181114154) (.seq (.w4 288022459017134202 173179216770828858 168297724759311882 109424288625397029) (.w4 165720988859174118 33991258409343686 339539371947001258 93944363327498142))) (.seq (.w4 103661885460121398 364974495781161498 168254912206538158 173188811906157682) (.seq (.w4 289145936513009162 103805324628791190 289570571636123550 99433949799421559) (.w4 110837152299945066 103372658026677766 285345788089271830 38354979223961614)))) (.seq (.seq (.w4 135751089318331450 97884883863677330 356277718483535670 268784308380435398) (.seq (.w4 497720173340193 54259105732955242 101683263009131542 356843279820987862) (.w4 64248628730466066 25123619564358254 210868144326911886 637332426787694))) (.seq (.w4 115194809182394230 51024342569263062 45670352456197386 77900289638602826) (.seq (.w4 64952693842971094 64671626988029746 140107333167417130 356277718553923474) (.w4 329821115114127482 145320293748510514 112068902802235386 20061767859807666))))) (.seq (.seq (.seq (.w4 358110608812091522 58900500953766622 81701027382634 104506422187466182) (.seq (.w4 140394468668149650 221460799584142278 356850774531320210 366269315627521655) (.w4 101685131089354242 103796721919922982 248870242542094874 111957653434342534))) (.seq (.w4 322088120987756714 135610931827385302 91410976579717742 140112894944413502) (.seq (.w4 140394468668149650 356843069612038294 321236574018447246 309556767918204538) (.w4 356841454374290950 37930903074702026 364836558576354702 353714234135350)))) (.seq (.seq (.w4 140111039672680454 79456213353729938 151509633631062682 108448961551212622) (.seq (.w4 54257417805962118 135745445770372010 76775287125772278 79589027557869762) (.w4 103661885460645702 92679920581152658 104505769229623334 84523644321202890))) (.seq (.seq (.w4 221453700055108622 103805324772973078 224276060451317662 136728564038149035) (.w4 14009056031476698 71709892939287370 84515011448866614 208784705172245518)) (.seq (.w4 212079058813550 342347954106736558 247912201909895522 61017086498252734) (.w4 358001378999993906 0 0 0))))))))
def a2 : List (Nat × Nat) := [(1593,34231779280658337673898165621643231248),(1954,27405988166849117985384546308707760084872027430917),(1990,24106032426562066448805953415743194739505936528663931754110981),(1949,47190109106865848547330305327722897413),(2647,39881383643391955174530350002676908078),(1964,23295358714811824800731982844836590937602072477712),(1669,280426735867153102224573624142166963126277),(1979,2832499567445929580496637078172748253868843024),(1573,21924442611907753887043937759357981841987863814148),(1018,14463148157286311075848),(2031,3162250),(2032,8600786563465656695987342203224104),(1771,14979720045044033576982),(473,120295719893927177397288974),(474,120295719893927177464438798),(1042,137229757468399761939398865),(1022,2044760689026384072),(865,5685254),(2035,1900645498802733223),(1233,14684536119863217873034),(1041,5531202837120497618815223496441676294811680880),(1036,7849926414759872913695999737864304),(1774,14979720058238575763478),(1775,1828579108671651991),(1776,122115970929257375696330889),(2039,163816901808084640410468362),(2040,671137796),(1777,1828579107061039255),(2042,1900645498265862311),(1077,66469351008853933637338196607832784904),(2043,8884740302150012743977460259160214),(1104,71454077744452045857006338250678288430),(1486,598026),(2044,585355792708574806987160671192089600573486),(1119,90392696606991248045969661372990226544),(1120,6066147101132438939945557282845024982844669968),(1116,11034264722533111284196935028244592),(2298,8634112179769053921480),(2046,1035948324644520074),(1117,16751679366370193670344),(2299,539805936100539636901523570718),(2300,116973018866162433204035696),(1107,958242970551728772290603786352),(2047,1146403811119123651546091495500),(1114,1765521016367480969),(2302,8486484176287133450440),(2048,39216688520812842862388331462930808908),(2049,918828892453707914),(2050,162609747182190948232282285),(2051,1332099048916508247919192023179),(2307,69521647307025671013392389),(2056,163818672929739186202296477),(2059,981886984153948298),(2060,5192893613643958030392557590388874),(1237,249605717082312),(1781,1828579108671701143),(1232,90397239903882178356043602485839462560),(2061,302204308686765697351341425204149658828810),(2062,1361796612689158250263632650250),(1215,1765521016367546505),(2065,4219236421937902848174583299784720),(1223,14463148179827440476297),(1218,163212844861758235527528592),(1214,1361796914735956552102936952972),(2320,135804317450445),(1247,10061199349584963090482998250414256),(1246,11034819323902136020199321525395616),(2068,232008631779495),(2069,15570087932240445366425),(1279,14684391995879048994954),(1292,14684536119864157397130),(2071,986401581783646346),(2072,232009168699559),(1281,20661317249437013737672),(2324,8043744303019680432328),(2325,5192893616968430283386939671945328),(2326,9445746389468660891786),(2327,38219726969058771126401664828189032586),(2077,76473450434692002919022730),(2078,1013420427748548746),(2079,1058459175821574282),(2081,5798332599785099205609170787136642411057496068),(2082,163818672943251084596035741),(2084,633898146528836138978705514669),(2085,42540468468892801309263347063453081757),(2329,633894821650705229329114153056),(2087,162608713813199712123174942),(2088,283148496200047802870934613267831546011664),(2089,71454564539620948229203329464621400206),(2091,783713206245908618),(2330,77380661276711841275822218),(1311,90392209727633959340866732315502575656),(2092,1049900703437373331454634819624),(1307,1765521015293739145),(2095,5192923324204458162164433327046752),(2332,42374172982648940469360833958887112734),(2096,2459078659933798538),(2333,9408979016955557699722),(1331,91056945434841133047522188568892145802),(1326,74607099935040201795459441089601167390),(2100,71450751399566486925718962634530865290),(1342,577184031175719357311722122735365511053352),(2101,72783792577501569200548330010160988310),(1354,42540468476320441028381221307049918630),(2337,76473450475234845798285517),(2102,1044939876373586285621138481289),(1786,67798862978184572502589700526341947416),(1394,76439818598061412901243408752342868044),(2103,323982380169720618827346476567562629267466),(1399,90391722962187708424116132850837864464),(2345,39282473054285564441332579982055886200965510053934),(1787,8397922850326970200036208895262862),(2104,515044717463179285298995609736),(2346,12866250537165196683193292953906576729578367031889052741060018224276668428),(1395,1049891636567621285521231478928),(1396,8600712287064185025893585703436432),(2105,129207314743373),(1389,958242063857377588063275327633),(1788,1005329421488026036596328554645),(2348,1148557008301531274),(2349,40047699461569972376522882719931539594),(2350,133897758966343505333002410),(2107,20587714933370408788113),(2351,116972871337245292126339258),(2108,1381613022049987399428299022382),(2352,557135586969072033102411473034),(2109,1381613021939306934986041712686),(2110,20587651864282719821969),(2355,162609747182190948232274093),(1470,618024232730625356539046215586664657707150),(2356,633902377326397356321883537546),(2360,83750816461511175147622644006203752632),(2111,1096889230755344734213195022504),(2361,4178671609985039976826289437941898),(2112,1995205147589189777),(2363,62569475199425374628061329),(2113,9445818443763358605457),(2115,40926841079921642657021540911660292317410372034702),(2364,4795223764168248825715846127370697349191123086),(2116,9408924955614798782602),(2368,77077839571038219663900847),(2117,1381618161755608192678408478766),(2118,70457643527913984457831706087023353992),(1506,1262836062597495661908169654462),(1499,10345153024798684462351725809352879),(2119,9408924968810616037514),(1493,249605180350664),(1789,1005329421303671193548713287829),(2371,321803300081737021159231342772758991052706527788253228),(2372,2636212634269612016196403702252680273997820994145394999340),(2121,19849845180319376466077),(1714,8600712289785338139276864742826128),(2373,1112517766123471048),(2124,225446981420694090929976826255964017116225086575921075092429291646),(1935,10345153024798684475862524691439775),(2125,60754868836259284382785674),(1937,6021876399258121044535890818800401851752783984),(1864,10953016229480439370587787005886480),(1919,89727453772688268680149401515477532688),(2374,9736190507899404426610504722137293),(1927,557140422820037028701778075665),(2375,5363631427214082225552194831858700868063019038),(1835,8742349965067355917842667558912175),(1805,3310494196925087849127650511430782504905950953587662651420),(2376,49330296820464425219058345017656438102024105582622),(2129,404121284726644755496257613364896486585708699310219409),(2377,2609483948683817246562992514713242570935353484),(2378,2843663554497051908260799648454886230154420363),(2127,1820000467407898385878530046091900616235458880058703264798874243571824),(1955,5352813209422147098339281426526380538382712848),(2379,633902378211836565510864461962),(1984,571990564729430853725554081930),(1969,141148989337531027540877452),(1971,633898146565729620528920592543),(1991,1386568108265955043031371022520),(2005,1346943145421806507640707219480),(2131,70457643527912170884612324858273005608),(2128,321803117572438316384875258434933839204604196437442590),(2006,585355792769441854928924781898308508590126),(2008,958238436969098634606987772049),(1938,84747493576673431732130091351823335599),(1993,563575062505952050859508704218728304328734),(1956,33234269955281583420639977615642689552),(2132,958242970736119650186578296911),(1940,3114352740878066288465946664376115797544282997708450668682),(1989,2522144997769838792),(2012,2301459819935662280),(1943,10345153024496379202454626388893855),(2384,8439412978049556887391211046155310352643452578206663690222376926907461752315742109726),(2130,42373767297312016538193767249405362255),(2010,130270059030651353299034254),(2386,19849845180320383099037),(2387,5375056781532599151441711306105412088250048656),(2011,300084744381540666479800975024367829421226161761009694),(2135,77380661402812630842196106),(2136,2843641773101991834302627439329042584073011210),(2139,6021762023009478224899899744236314263421026320),(2140,1139042057894036737541537112209),(2146,539806542260757075577579872415),(2162,585355792708574806987160671193740545736750),(2165,39050291629948603299009340701441875978),(2170,8486529215032186175567),(2171,20771479539566443760050708880854171679),(2185,23386869860848445201536684787202860240541966278702),(2186,1027556428896448913522551939229),(2187,36391795056224777402022056866647490632),(2188,347130055983364065800766935390185915146352),(2193,318542515367776699515243330070806720225334),(2194,4827780522660502544793806486970414),(2195,150218478941607278637842632),(2196,71454564532186356448667334812823044142),(2200,618024229160941073336980850106742271516718),(2201,12555582882900269556444105068077126556425854615216820618133512),(2202,670718672187489891428682123437471758425754712543260285721617671410465863599472648),(2204,1112517765452382408),(2205,1022604366802820230716452831256),(2206,5172640920344237274183541821243549),(2209,1718903132549096903896155947622696195797239288724365281240413144858670),(2210,76473192157757521463304330),(2215,19997324544670413750445),(2216,42373888962056961774502386595305447434),(2217,162609931631601341081018541),(2218,19997202923840102178956),(2220,347127562991156143914488645135742962589742),(2222,77078356093385831058251966),(2223,145080433491748017883693261),(2228,84743457364779277289017186416024158398),(2439,42373605038037001156394260769241554974),(2236,77077913258930373622227082),(2244,10912570269142810655256270700265659),(2406,631425892895606260649101426826),(2253,89395775644810650299901490176084664459),(2258,9736188032019325855849954923888845),(2266,5375056781532599151441711306064877492378927240),(2278,549707946917881238684175671435),(2280,510091749597793343622480011402),(2414,9445746395515974844554),(2436,564906782418818710906530903764440602705985),(2410,188591260519052095595102480892030718405708518287204490),(2388,2821346474747744676982786965927277883378368584),(2438,11034140916135995819003435453464718),(2433,42374274412031140448559188693501435950),(2437,4178681518341574132744307604906165),(2435,40047760249370407595707244823136518303),(2391,2799239952392271064605759209816070),(2418,626470505961050931658254065740),(2430,5687308020777850872811219473501984402779390127),(2470,4503239691822548699600442388234380),(2277,14908850611024821809428892666980738510944471967558642092178124693416697884),(1195,956036938687362409653626496869028940993636718631894603002890907660023856038641675),(2412,628941549413677223244156436508),(2602,1617700889492408574670675594433639839641506047007381222939124708900875),(1437,104500839435950022858250664176837201880264479533346035207376199684),(1554,345748155015779099575631134726447149039647),(2282,1739009130661310754736514423586251416392847498043250765730040762327056),(2543,1764434023855965811145432654839460575410582844350170820127605420468271174971428997355367102114532159041887773742429769901309628997299635552686980462800881631236)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 20064895353563069 108589754985285030 285910185486780610 289145300953140098) (.w4 92678924157783958 103805324628790238 136877272713069842 104505769433698066)) (.seq (.w4 108721297076716234 372750408616449654 145318301089606086 51169215240314874) (.w4 268185087422956434 25124809307136038 202313457421461390 376273050557685486))) (.seq (.seq (.w4 189618385732183966 371338966358363022 64953217890458378 289145301088798514) (.w4 51165671812075414 231309237104613450 321243167978490802 92677029830526406)) (.seq (.w4 221456612042148882 374435255434028958 285910194076977702 224265954693025682) (.w4 278597028979091910 104497587465393783 8937249569837446 92540162105868358)))) (.seq (.seq (.seq (.w4 108723418543498674 202313393007036170 103798036195385070 91410976579717742) (.w4 25130366958110526 4303366454974694 278629327020171290 118160492699782497)) (.seq (.w4 376273102210803598 181908028320885090 111967106671249490 325887788346838314) (.w4 135611460177437622 78885404543887762 94084988858469106 65234615494838086))) (.seq (.seq (.w4 64671626988029754 372746401418774314 356288434575442634 321699215995116054) (.w4 21187539692232089 60024553832252018 133209697083393542 241153692787478222)) (.seq (.w4 319130705534331186 32160077535714438 288023704772479950 25125921736821658) (.seq (.w4 278593107472883738 376268519367186582 356287841757768082 340102476553689839) (.w4 248867502578797082 276479777321720966 242570911786016486 374435255640070294)))))) (.seq (.seq (.seq (.seq (.w4 372747522269581198 356288434575442634 157809312527751702 8937249483982538) (.w4 145321272904450118 103804787648962554 289145301154333386 242562996193925654)) (.seq (.w4 270260979586242790 32017853909763786 278313530998459210 321665380443556786) (.w4 106610582591835006 234970061078993646 374435255434028958 91410976579717742))) (.seq (.seq (.w4 90147676374239038 140394369920599854 376268519171762530 347132383575385998) (.w4 356850774531974622 101683812597671563 105352393220233474 347138865835877826)) (.seq (.w4 11330031637302426 132367651820208130 71708917981718430 65234615494313782) (.w4 356277718689449786 60447993891228186 274937162513057266 157416128519018450)))) (.seq (.seq (.seq (.w4 109001822553702410 131663951306103194 180928926970085794 21745099497607366) (.w4 140249183118361066 62840875564473798 140394468647043982 78188549380614030)) (.seq (.w4 157418340367797366 216105516497177626 267894167764667514 215424822740494) (.w4 356706025665528438 48772379660976698 133352831231262722 110419891915784262))) (.seq (.seq (.w4 104506375072062918 64398827779723026 64953217833436962 25125921872611122) (.w4 140396238440572814 113647439598258758 341123377375552922 109004644355081253)) (.seq (.w4 75227221950144042 340238141684255562 62849697703863746 113515120283552926) (.seq (.w4 93945441141860254 65234615494313782 25124805181114170 158093793806854030) (.w4 341924796966966322 22035362111891354 60035677781691550 133214653475654578))))))) (.seq (.seq (.seq (.seq (.seq (.w4 276912340734512834 32160451019611270 347137839356382158 292807610950945306) (.w4 372750081962875414 103798036195387278 78885404543887762 94084988858469106)) (.seq (.w4 65234615494838086 64671626988029754 376264838627657514 372782706641670030) (.w4 109989029546626313 289576258181212618 374436230597648378 14575055330674470))) (.seq (.seq (.w4 106613558980814991 95074656822168842 236653782582633674 322789781204969650) (.w4 120260628370892942 64953359587805350 64671626988029746 33006091644110634)) (.seq (.w4 102531261150727534 31325385038702122 71526245803918 356851328608837994) (.w4 14013952262056079 338688122323275122 104922574452499722 200343222791907470)))) (.seq (.seq (.seq (.w4 73497890980162 68472832076884246 140112894944151350 120964878743044986) (.w4 116717711228741534 120831721738144410 87893814975204618 219625281187814246)) (.seq (.w4 135744496800178214 64248628471859758 64530112032346966 31317241648062398) (.w4 356851328597436302 87895472882359143 200485871578455702 325744448323526242))) (.seq (.seq (.w4 241861069903432918 48625959947406282 70379510367414 12877881764151318) (.w4 45247482622968194 135745445831704990 64811595606854246 91410993760111218)) (.seq (.w4 90147676374239038 140112894943889198 120964878440402834 356277555563145118) (.seq (.w4 365292975040561426 137578455096201110 102535882585743434 374436230391605150) (.w4 64952539221919534 64248628446037810 184755424970082894 29206385574088041)))))) (.seq (.seq (.seq (.seq (.w4 356844156114633102 317546520797184890 145596619061135914 247771601745552806) (.w4 279152810335605890 288021866339699958 340102321900430746 66076665344887322)) (.seq (.w4 4299595227269710 365292975054979346 64390568587234670 64953217830422306) (.w4 31318375655212850 108308370349566306 223959677339117970 371480880579288526))) (.seq (.seq (.w4 71538022512273310 188660705680494410 333620503486073206 111677213813836362) (.w4 289145464035285462 106338509130636750 135752197509163150 71707840167349126)) (.seq (.w4 64953243616217614 140388808144127794 376273050368019318 14573929255905166) (.seq (.w4 340102476553693503 332043113442380314 108723023421711402 278038245071330766) (.w4 322792096314098282 104503626161913858 232012855887472342 356843898315280054))))) (.seq (.seq (.seq (.w4 64811595606855442 91410993760111218 90147676374239038 140112894943889198) (.w4 372744245108084626 356288434706776778 109851474547743195 252844667016776522)) (.seq (.w4 70388106860394 62847807868051130 140107332943676870 25122648870424470) (.w4 252880972195899278 54818898965889377 494159657107822 37929923710353410))) (.seq (.seq (.w4 4293260177117798 114491950533486295 213537449332769590 30762628357753282) (.w4 37940051023301842 116611495371676350 101683262788277590 71717177203959510)) (.seq (.w4 76493129231435574 103239672994531110 19774383796323194 9647619784640342) (.seq (.w4 4295661265037214 213539996283117594 115476052022730558 230352481564557318) (.w4 54400865514751489 374854302402151822 177834894 0))))))))
def a3 : List (Nat × Nat) := [(1964,190835578803613243834875589442897573485865648519348240),(2648,4178683994220988485583269955846160),(1312,289610892997977083679235614533470937014391056594337808),(1760,1617728453099949360690353009646515448674923927582343123631786651156511),(2595,34231779280658337673898165621643010064),(2639,792315780876008607573944434719),(1907,2509130595290429442413085055022588499176521756),(1654,280426735867153102224573826815695066890245),(1796,93183432164126427373749041936202645694083220935270046170647350967166080073742),(2485,21924286493077576503715718676593428717934334918667),(813,38732380580638191713023637156132854197691569610805),(1406,472488948124412371734918083772523462751329253958559915056323864639485419807039492),(1636,64913934307933244606823390980972100705761163363807787787788591750122767073294),(1356,54283312384227272917929417528535025614009469506745382856673714950131717324814)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 71427241193053281 50883630766033738 376831112744732094 120404479765974846) (.w4 305057678004528162 331372457303410454 92255440339537254 145319954420403298)) (.seq (.w4 289577447870369822 135604746983383034 70722776533110546 64811595606854158) (.w4 64248628471859758 174164628322847270 285910176896584194 25122648870424466))) (.seq (.seq (.w4 232710040788871310 372754110951129362 232858998498200454 14573929175027606) (.w4 322784644585167418 31318371426311914 365284918025061290 232858998826019270)) (.seq (.w4 65657372545486742 199779461311433894 66086432199213854 37933887745759934) (.w4 371344309173420430 279160992538755074 339530584422549242 66922765563274650)))) (.seq (.seq (.seq (.w4 103661885460121398 25122648870424462 356840196146922034 289145300919199630) (.w4 90995623214256022 137713734912091863 333620503370074486 135751982764201202)) (.seq (.w4 90566762106268050 64811595603315074 31317241614114750 356287841670076886) (.w4 140394468648749958 184411970418319398 108441514077915802 210898272390422982))) (.seq (.seq (.w4 276761428345035454 52011021264683010 140107333233476882 25122648870424470) (.w4 332073420820686734 91410976579717874 210939035959232318 108585408333160121)) (.seq (.w4 289571812685194966 96767913231196154 90147676373452582 376270400404129582) (.seq (.w4 9651390680475790 232858998498208098 111932164088860566 356850280763435178) (.w4 322079719994100334 65093079166816014 366314348422438846 240872638694626373)))))) (.seq (.seq (.seq (.seq (.w4 62844990176166234 140107418843022790 210865644601937814 107318036541285418) (.w4 61301602552974350 211327435473562 322784644545976638 4299595382597334)) (.seq (.w4 232858998512615698 94086178630346654 90147676374501190 140253632432244526) (.w4 25133016921477014 232896231916120206 270859464731853417 61158587321126578))) (.seq (.seq (.w4 371336466477426498 51165917483966490 365284917894776586 140107337528443818) (.w4 376273050368020374 28362041291417486 113367205900524222 325740170328089298)) (.seq (.w4 278037020851115534 21748153301273758 322791258901125686 333199192893227010) (.w4 130960272454785474 64953359626997518 65374562735949618 174164628322847270)))) (.seq (.seq (.seq (.w4 285910176896584194 113224076062691218 232051806967900562 201156162343217353) (.w4 352790816168022 208755020428679578 21188343117316894 17381747715017858)) (.seq (.w4 211121615473090 258043849250376826 134476248571389534 31317241614110482) (.w4 113646778184565298 113234182114975342 208756755831662994 201472446966071818))) (.seq (.seq (.w4 220044010138829290 131520847306232618 215437707378690 230605214592998078) (.w4 258049394213857742 103235227774028678 41167671719953274 183318943137473738)) (.seq (.w4 374435543402349258 283347624659979418 286760507442926810 77901389086138406) (.seq (.w4 285910185486780550 113511864881449846 112633051083384734 87894021298389798) (.w4 198660536240114558 23443217948943402 105349219348316166 258052035661860690))))))) (.seq (.seq (.seq (.seq (.seq (.w4 64114290500510922 98589469020066906 65516172075403062 64671626988029762) (.w4 31318371360245546 19785043979862730 356843365832138778 202705043831852950)) (.seq (.w4 224097618500590666 48768728998025678 213158120136607134 50601893995159414) (.w4 62847640114627946 338688234167666118 19781492034177562 103797361769259034))) (.seq (.seq (.w4 103235232069128078 25124908341199738 356851328825625746 257451926802082246) (.w4 73583575368822 132937349058986546 256916416334995482 258045429806335406)) (.seq (.w4 31325238852125386 356281227542210914 376273101975136158 33709701658224995) (.w4 4996492413310686 14573685176336750 116431365543104474 211468854585918270)))) (.seq (.seq (.seq (.w4 37369469022178162 238060620533138358 228352851981048686 104506374889737130) (.w4 285910185486781170 118019256719051650 356843352744725842 132508384824854302)) (.seq (.w4 315044013985404639 37935292390121902 356277718519710234 119700882480628126) (.w4 356843558993340818 214275972322988455 19216914472968954 54676529258759234))) (.seq (.seq (.w4 161637630444504598 119839000127275010 158832269482205942 31880440687561294) (.w4 97886090785784718 103655138066631458 14577112891982538 374435740750382878)) (.seq (.w4 356843563485170306 91413137187736466 159006902756116286 158125893303340077) (.seq (.w4 148553562279316814 84514534816550230 102395179371530070 209913363348652046) (.w4 371484140364301378 78885404571273114 108019185616488246 113083016754430666)))))) (.seq (.seq (.seq (.seq (.w4 131241704479983390 219765949739371138 91413137187736466 105350735320647486) (.w4 119989491530146774 374442977770409242 247103013068679522 33997713732734293)) (.seq (.w4 219766439462503358 322791258673712018 135604562324690654 65093079166815110) (.w4 374435740989464510 119989491438914702 356851277057166618 375280664048735967))) (.seq (.seq (.w4 65093079142041398 130683362180696654 39627191688040358 375286127019098114) (.w4 70443324235129786 64811595581825018 353322231264255934 64109376965643546)) (.seq (.w4 103383112068959558 66079083343449326 376272547857501278 321842341733272574) (.seq (.w4 315044013985440141 71526428516782 328133111558382306 94651031275770550) (.w4 103803718405399622 100278447662761766 65234615494313782 64671626988029754))))) (.seq (.seq (.seq (.w4 108019185822402346 14569931703911114 119700882480630926 116463426459347346) (.w4 32021178153894794 372746899719137166 137576763166140318 79028521477933666)) (.seq (.w4 314903796058891766 103513451361665974 31880440687567802 83953079674143630) (.w4 64811595606854246 174164636913044082 285910176896584194 119982310258321862))) (.seq (.seq (.w4 341896365435988322 368949568570330018 48488366352704246 634527770288866) (.w4 37929927986970626 64953359597250878 65374562735949618 64530112032346966)) (.seq (.w4 14577202777890750 356843554705966878 288022476209596818 228916081130252535) (.seq (.w4 21886214943343194 211121265246702 204563406100825434 219627531524312774) (.w4 289153955312635630 131040434 0 0))))))))
def a4 : List (Nat × Nat) := [(1327,285875569457858918049037823399694623098787346944049166),(30,4158235677982536479386276548943877),(1648,2821324694349990980506492935114163747639508997),(1654,1918038332250498634680613715573572538976280605),(1429,22837368199040533858948755048438109150431051726859),(1944,47134855182295383096044663220352518284823916314635),(2013,5731589637607470604560825980572873590712000554),(2648,510093261013304258494051508240),(1461,118241329849397616517194591962555866598794588430925834),(1463,304927232540441521600857546431081620832261),(2286,304927232540441521600857546431081822502928),(2621,167636706383123380840659603260795838239823895296466948),(999,63911712573845706327686535136287852242046980916198898121842779883952079353727678935023620)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 290803129259724701 29775202331592878 130679059549324326 39619091388632990) (.w4 119844381838737410 300551359666391970 120123026341438966 33707665726841590)) (.seq (.w4 145314663263570814 103798040255340538 64811595606853798 94084971678075438) (.w4 90147676374501190 103661885459859246 14577112891982538 356843554705966878))) (.seq (.seq (.w4 260579124714383762 314907678905671706 103795055155815138 356288378643481290) (.w4 372746688928877850 322784644676396958 33998117265908451 314202866108801782)) (.seq (.w4 205979134994359254 103797546250340126 119698000598469774 118019257046083986) (.w4 206015388816837970 344176927318287625 338688431513339642 119984994605276666)))) (.seq (.seq (.seq (.w4 64952440474249102 119708716707546930 118011680478669202 290805122404919650) (.w4 143907571606423726 116464693309801274 117308362627687926 199076336258720502)) (.seq (.w4 135741752251455326 98588571305446278 65516172075403062 64671626988029762) (.w4 241156832626673450 356843554618017546 241199743408613778 65657592553606321))) (.seq (.seq (.w4 70445209923687342 101684852140608074 135611073638763614 71707839878465318) (.w4 285910185486780270 241157335123035026 119698000556925306 118014670002399634)) (.seq (.w4 372746534646910094 341895257098758046 33997713539015726 241157335137452990) (.seq (.w4 118014669729636730 64953359597244174 65374562735949618 174164628322847270) (.w4 285910176896584194 119698000598469774 376273102210804066 214703165829785486)))))) (.seq (.seq (.seq (.seq (.w4 119843625916239782 198653647112572166 98589778439902042 90147676373976886) (.w4 119698000557967150 3318203715234194 94093900966994986 135750032805660486)) (.seq (.w4 119980270283167247 133352835527153166 44967012861021874 57641611791502242) (.w4 775265258642178 38639048360787974 64113525925807162 119698000594534814))) (.seq (.seq (.w4 33013813758208402 356851277051139806 74952364428077510 344176927301117194) (.w4 356287287722182394 285910185486780314 119564736601328970 316345857321405438)) (.seq (.w4 188660787259445841 288021870650394534 340094969157322834 63412741950342998) (.w4 119564736547196242 103231903369593246 119700684953032414 356288434463123810)))) (.seq (.seq (.seq (.w4 374435255434160030 85641525542455194 285910185486781062 98596551643662983) (.w4 65516172075403062 254670460901230402 270262645777040722 117456916660420610)) (.seq (.w4 259037404057505130 94648299615097694 356990489818900918 121115065096929346) (.w4 120966489353038234 135744939023731926 64811595606198610 64530112032346966))) (.seq (.seq (.w4 14426853260074942 94789776090005614 374443536046827406 103518879443953566) (.w4 12888919839020714 289145352686469122 41310737321894090 100849506458206618)) (.seq (.w4 233413499497579782 204281918201201882 5982805873858322 289145240941821954) (.seq (.w4 356280647909967590 140389920368306078 45247220631274646 143907271195008427) (.w4 93671671345121890 64671626886186806 45250180116580138 256917038866139747))))))) (.seq (.seq (.seq (.seq (.seq (.w4 145030971957651210 322791258684328882 289148754308704130 267200577798341610) (.w4 85782353476783474 118997156432128410 98589778257585834 80856558306133814)) (.seq (.w4 65234615494838086 64671626988029754 140110369709295402 14426853260070802) (.w4 356279844525910110 356851328834798854 289145241025554843 14426853260076554))) (.seq (.seq (.w4 295628944043246854 120964840095288242 121114549512246106 135744939021240930) (.w4 64953359573126022 65374562735949618 64530112032346966 363601501229621182)) (.seq (.w4 374724018940087090 94797588645620134 77409607985038 5981414140477714) (.w4 363603811918749722 356277392009275802 94787959110961970 374759637356456358)))) (.seq (.seq (.seq (.w4 218497839132910741 110411748658455510 371195587450699778 368532123446879486) (.w4 289145189276651190 45107952247840118 140112894980458230 25273827433582486)) (.seq (.w4 112811969975225490 300519780082715802 329540297250245374 64671626988031130) (.w4 112944727331899178 329583449038851206 355014353793526201 257203174044927510))) (.seq (.seq (.w4 140107337301951746 51161321995702162 374435543129466766 54403407258036126) (.w4 265089227784781826 25265456627125942 250697021009364398 70027760473935898)) (.seq (.w4 64670991230502694 100416229339793194 211280328327210 55389799020829982) (.seq (.w4 110417070197244826 101683309944704026 289145279349855950 99296708378959474) (.w4 363598550388908382 329540073879439110 64390199190424710 64671626988029730)))))) (.seq (.seq (.seq (.seq (.w4 203157642051258154 375137035914776466 374717018070781066 94797571449366930) (.w4 199501692910871703 322087712943575066 110411748724378754 228072077333957658)) (.seq (.w4 101683309944707170 368522416956184710 130960238094913206 257205858399485970) (.w4 113647435296867782 64389537765461774 65515768362239778 65093079166814018))) (.seq (.seq (.w4 64530112032346966 140389924699840446 374435543094068374 103233840700925854) (.w4 54114129203076239 5703972167031638 21745468862433042 77088222682266)) (.seq (.w4 340804055198015514 360781142005579890 100841569435716730 25263639863431058) (.seq (.w4 269628716358765714 216947476156584577 289156502099395122 31737865091488902) (.w4 300548159912742042 25272436065246702 140397080090315914 103804770502250386))))) (.seq (.seq (.seq (.w4 64530112032346966 374443536092962750 171777446059550622 120121359761480370) (.w4 140920753549542558 41595265920602642 215407644669416211 300548065411932918)) (.seq (.w4 55246806586035158 39618893666518374 5981538676178966 41588698769072426) (.w4 374717189957422222 356850774623857062 90147676662336390 100847135692752686))) (.seq (.seq (.w4 285215770094176902 775248084671618 6122276164534278 45258374891765930) (.w4 14284973524714646 45286571377492034 70761960514381 3873358552039594)) (.seq (.w4 243582801818624026 97639667029838549 120833710451921329 266205932142922454) (.seq (.w4 1337188710814150 140396517367417650 120967567092416918 102111427051104158) (.w4 17381747910181462 322790137589344006 105346139663696954 18714286))))))))
def a5 : List (Nat × Nat) := [(673,62267243776038117491949584),(2673,702363909273661824950069587019545006161932),(2474,280418924887922515441659779142982429827089),(2434,38386973796931585125376017),(2583,2832499567279674599646629677687950140227584030),(1948,39880998109225458723580087284734763013),(1981,4315488234112373120004193943262104319939551385),(1220,4103816288270896595867486035914950942029774865),(2662,62267243776038117491949632),(321,22931150516638851473908461392638386180),(1730,215079559011254576006797117970579447750660),(693,10304090551881978195678208441360508),(1137,116710740139140569396213832182314506096844528362126693891560788367390468612108),(142,241914375016755928966983853933932309364124411298566246489113852892386384053872219730599185622339458007051)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 342355075145731285 61017086663925250 70761740305970 120974653835514310) (.w4 97887065773385958 285910185486780610 289145240823597954 284504240853159830)) (.seq (.w4 120260301953764146 243550537990210822 374442977771717574 374714325116070122) (.w4 279410342239865478 97603597932895202 353324043820931746 172477483616379842))) (.seq (.seq (.w4 368383629265798898 111678025472740238 121106002478309270 93945260693720846) (.w4 64389507664381750 65093079166813986 120260302005149630 14296101482080658)) (.seq (.w4 103796790671508166 120930081992288142 370353855290483930 33707223565271042) (.w4 45679260286520534 98589520524414734 65516172075403062 65093079166814018)))) (.seq (.seq (.seq (.w4 64530112032346966 140394468646920126 368522494439132506 94798133781004694) (.w4 45715389564783494 9651820215736733 24981859844031026 370385955859398766)) (.seq (.w4 370362127410072865 24981340465471514 356842794734391190 51728312351434638) (.w4 97570952892322062 196684344472053562 64953338136300926 115870369933362994))) (.seq (.seq (.w4 98589520524420314 65234615494313782 64671626988029754 118544833183680298) (.w4 284511267636716766 32163204297204782 225960898861007754 211129900271138)) (.seq (.w4 6122276461412354 341360043148771498 45258404755219314 14296101709217858) (.seq (.w4 135745446052036718 64953359849294726 65374562735949618 174164628322847270) (.w4 285910176896584194 356288387145206578 3909749662354054 368530126250647577)))))) (.seq (.seq (.seq (.seq (.w4 295374068684360498 189647199512237397 113516112634774410 219620981578730394) (.w4 130960272454779042 93944461889310342 65234615494313782 140107247268071226)) (.seq (.w4 109004287884854426 14991911997997494 6271831235436674 24991794421370002) (.w4 97604906739410830 31878172941165410 292804802040105546 2322342652477890))) (.seq (.seq (.w4 15413832322318514 62847386712080430 374435543118972058 113509068920259270) (.w4 99434008748730270 53981096842038422 224801224414530706 70375232051478)) (.seq (.w4 37092598191818254 97886387371313506 140253632432506678 292804802040105546) (.w4 2322342652477890 295338089706487910 265360553622831282 113224896410879738)))) (.seq (.seq (.seq (.w4 356277714460551570 276908173452873622 37087573059372462 634712683774018) (.w4 103795484711001462 140249183117836998 374435543109144470 339354401926745222)) (.seq (.w4 292812438654100526 110409042799167842 135609179635516690 64811595606855442) (.w4 91410993760111218 90147676374239038 24989629469230894 374435543201163150))) (.seq (.seq (.w4 374714694575787142 356840019942247046 325888011909498131 95352635636911886) (.w4 94084988858469106 65234615494838086 261815596329404218 84521544204485058)) (.seq (.w4 3588877068209218 356280415705178138 64671626988030854 113227593878013738) (.seq (.w4 37087796472785298 356840019924822426 133352835458434079 492712551581354) (.w4 63403799941946502 140104932113449874 103091358267576214 106611664708640342))))))) (.seq (.seq (.seq (.seq (.seq (.w4 356568397831279170 112382000681395974 5708039547195826 23433953872514074) (.w4 15833437740269742 266353816348330826 289145279349850674 37091408531358586)) (.seq (.w4 113224574466985114 356844181790589038 78894789110075150 64389537729152822) (.w4 64530112032343842 285910194076977702 374714325199293234 204667611714365326))) (.seq (.seq (.w4 364020659801104266 265927064183580470 31880595288821070 33990021388241786) (.w4 64811595606199638 174164636913043706 103655129476434434 118008820256932550)) (.seq (.w4 356848206337477970 106477855253634435 314909920659185026 135611442993504158) (.w4 64953359597244178 65374562735949618 174164628322847270 119699203148941826)))) (.seq (.seq (.seq (.w4 118011835005479314 238734270348070226 48766731619998934 70375187350630) (.w4 298715501575995574 29630104540777266 37928931543557754 103656237519012010)) (.seq (.w4 5876827386741446 267338579460035381 70761788543486 14293679080538278) (.w4 162096319947809034 192180130671825205 346569413071545806 119842917111111502))) (.seq (.seq (.w4 31880440687561430 97885111533241230 118008820256932550 113086237679750482) (.w4 130683362153965470 237783685466365142 285204870228286486 211499258939018)) (.seq (.w4 266206116753244162 33990021226899066 103804770483643134 119979145110818122) (.seq (.w4 315227679538749706 340769339975081889 300554516650331006 98878520289594298) (.w4 106477855253013726 353329769112478462 64953359626866002 65374562735949618)))))) (.seq (.seq (.seq (.seq (.w4 174164628322847270 285910176896584194 284926693773347634 374435740744352150) (.w4 356280119398181274 272162008000302362 120129056604104181 301538785786004414)) (.seq (.w4 135604171613865738 94084988858469106 65234615494838086 64671626988029754) (.w4 119557258980820778 119700684865740706 103796790671518098 272162008000309134))) (.seq (.seq (.w4 2322772009754441 259775301109488854 225957252356053453 130679055270482086) (.w4 313218214595861718 40322499492513182 70375187087370 37929914936132670)) (.seq (.w4 356843567538048890 33003377290314438 215407644744786631 105633425990689526) (.seq (.w4 135751643666779022 94084988858469106 65234615494838086 64671626988029754) (.w4 24983981793412906 356277387976052038 272125492283900842 374442977770409102))))) (.seq (.seq (.seq (.w4 103796790671507566 198230532794259435 297589425791894766 205271972858364986) (.w4 215402387446498734 284931349523792810 3873933904773526 356279844780966598)) (.seq (.w4 94833309636568990 320955198751183513 115619533935807674 89589459510168334) (.w4 90012496608432686 120268909086050102 94790329871308430 132513530074169586))) (.seq (.seq (.w4 155273748592667026 102254540676335794 289573277440872482 135610446468554746) (.w4 73115687221137170 85922502330747014 64811595581822314 227899244437249982)) (.seq (.w4 52710229015593518 322784644538860079 52706788634335218 89722650757464623) (.seq (.w4 35114602591880942 329821377071484118 32302816584338698 84234794993264918) (.w4 90012496625603946 285910185486780406 11331633597058394 156073986))))))))
def a6 : List (Nat × Nat) := [(2631,2799168141593200704118181232517131),(1091,7464803232265804259183153469988912),(2098,5517323009321471457902487738253329),(1657,4158235677982536384806836083466257),(2023,11693273199654259255137594419807588740668283994116),(41,5753766506896713073940102258621601911882743814),(1151,190076966983666494499882062559012042598710122232463364),(2024,279803768207655981692206972945),(1845,48050501789741696854223175883373247427833954877444),(2225,345761116469472746721396568284576920887313),(673,7600981906254653014154),(2343,344399987103270389710539618160182895394895),(1190,954184265673626321009321802269188678530690039994257827959926890311299590133121029)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 85924280508686697 356843597655116422 167276504823998866 62141934142166406) (.w4 356280647632884378 71707719619775366 91410976579717734 94795423693997886)) (.seq (.w4 130962432811928886 374436131761356802 327710648774272926 145315148519511818) (.w4 300550212914191974 167551229335774270 103798036194855306 64811595606853622))) (.seq (.seq (.w4 174164628322847270 285910176896584194 203158234601294470 132513530074173066) (.w4 257026952673569170 105342029661932442 45108218509199066 132370348798444506)) (.seq (.w4 207556886722580150 74241415337288845 329962256567403055 347835427820735354) (.w4 24139977802713382 90004791673424738 96759821475841846 65516172074878758)))) (.seq (.seq (.seq (.w4 64671626988029762 74245225159001898 51440215654599990 374436131761356802) (.w4 66086310977316766 269867288672930918 120833203648535442 207520680075527918)) (.seq (.w4 120264468126174162 51440215635465870 19355448640864258 115626719549656354) (.w4 374434980540645934 42857920840705950 43702488586986402 223986841623659766))) (.seq (.seq (.w4 99293989671605262 86773833573015142 21745404580531570 300972232006503714) (.w4 90147676645428918 140112894943889198 115622046581198738 374434980540645934)) (.seq (.w4 35124660388341662 320955529533131830 163751566045022470 356280080677671974) (.seq (.w4 285910185486780926 106470175725260122 207563500952422794 2048083408788617) (.w4 23433519808315410 9367230593466494 32299453532281970 182336276091571446)))))) (.seq (.seq (.seq (.seq (.w4 22870913547046154 2469239311893126 71708918035057766 65515768348477238) (.w4 64671626988029762 4437506789410602 140390758062293546 203158234532489102)) (.seq (.w4 85920835896542682 356851328596249222 193870995083274267 93662986846406446) (.w4 65234615494313782 9366083702589242 32580731030936690 103804920808281778))) (.seq (.seq (.w4 115616441541005198 216668771381871150 118996795659191554 356848627039278734) (.w4 140390758062303634 101268810489505678 324471265104300358 82545025962675254)) (.seq (.w4 84242169379621146 62137506039532906 111675272508279766 90005233803270158) (.w4 79589027557869906 74247750394382150 167556803915481214 118994145660047254)))) (.seq (.seq (.seq (.w4 45109614492453510 356851328674631002 120824012402239515 251148541281766158) (.w4 114637077623147574 163472517947394914 84937906878619058 204565631194700062)) (.seq (.w4 224546664863049738 64952539245645582 64248628446037810 74243305172836286) (.w4 120261560435802666 66077309541357198 4444254134799462 94790329820450006))) (.seq (.seq (.w4 167556803994003342 267518208084217750 329120782135531289 94651439394528226) (.w4 205838637861381190 120967558549932622 267474850114897646 361209908646053718)) (.seq (.w4 103798040284309390 64953338092521982 95774736370698034 91410959399324350) (.seq (.w4 90147676374239038 120268909085787950 289145305186637454 19636408071951002) (.w4 356851328573705526 204423068214274075 327710331968356422 173885601684984458))))))) (.seq (.seq (.seq (.seq (.seq (.w4 71708918187238522 101544075741301490 65093079166821438 174171813841669902) (.w4 285910176896584194 374442977771719074 57499026263214726 43706834892686910)) (.seq (.w4 320955198751187798 24136494392083830 134763985782115170 255520242506075886) (.w4 204424811785692990 273807813807377770 121107256857005014 289145305135654938))) (.seq (.seq (.w4 174165809709912730 285910176896584194 203158234621218702 118994145660045374) (.w4 167594054497405574 78464648025412125 355857236939313710 207528720226520310)) (.seq (.w4 64953097839381870 52708455114802994 109988969245510870 45112977224040870) (.w4 285911100365147090 130820608774049114 132513530074173074 322047539149744530)))) (.seq (.seq (.seq (.w4 225253440438998018 163186112214274762 300967121005905566 356280948360679094) (.w4 64811595583131406 101544084331498022 216668771459598398 118996795659191554)) (.seq (.w4 356848627039278734 23437474551277970 2044277731558374 10629243047847810) (.w4 52714914947466134 356277026951594110 83390176900710703 190207353409184146))) (.seq (.seq (.w4 149819765917286702 21745404435177370 64952693858831238 120261560602920754) (.w4 115616441625151882 356281236270678086 118293550816102746 117410575336548754)) (.seq (.w4 22870913547052778 10625682540007690 101546236162021130 109987955684085646) (.seq (.w4 45112977224040870 203158234756746194 289145764683125402 115620131023950366) (.w4 374434980540645934 114601834228164510 356280080677675938 350510297835349918)))))) (.seq (.seq (.seq (.seq (.w4 153474929016376146 52708455078891278 374435616103137406 207482881416046494) (.w4 41031439822423362 633986790529398 20900232155037702 4433825738457390)) (.seq (.w4 14851161690415130 356280561893313638 115620131044401086 167550872658313774) (.w4 203158234532482002 219590647627065746 322781436082717878 229201649256171214))) (.seq (.seq (.w4 132508384909003730 329649377658736530 103375093351647062 329970335234464658) (.w4 356277542398659462 94790329820450006 300967121043260010 62146491347177142)) (.seq (.w4 229194253282512234 94790329820450006 374438287666644226 217906887122691998) (.w4 120826718239392562 89302933648640406 102527996960508178 118997830764930958)))) (.seq (.seq (.seq (.w4 356846101622228226 132933426814223834 153474946374238214 194150580203104274) (.w4 8376472656356506 360640310091909946 224546664833812050 64952539245645582)) (.seq (.w4 64248628446037810 74243300841955262 203158234532482002 66077309510288858) (.w4 289145305335532646 118994145660047254 374435392843360142 262834923135149982))) (.seq (.seq (.w4 194147869932988130 92822654960084122 120829935013923182 62137505970982254) (.w4 111677213833235414 329967865463511550 356278328357622302 97885111533637390)) (.seq (.w4 64389507664381750 120264468295780130 19636408010348174 108302610536271158) (.seq (.w4 169206626795858322 327710331968357278 173885601684984458 98588799210562682) (.w4 90147676373976886 326443703119185710 285910194076977702 329997921721323278))))))))
def a7 : List (Nat × Nat) := [(139,61964569486679552786776143),(1539,4315539960023029817337906479044656620817752158),(1190,34231779280658337194282819705194938400),(1628,4158235678889747325909714130558981),(1159,34231779280658336935978863077360140304),(2344,957176847303207441009367372943964903301103848148551022495274459365388)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 131100967177357957 132513530074169666 146834455683606930 114634247016876390) (.w4 102527997005859942 180638346608715734 59612395979479262 300967121005904490)) (.seq (.w4 64953097839382198 120264463865022258 273808475218974350 174171813834853738) (.w4 285910176896584194 118997242312067490 109961233750894494 327710649705768774))) (.seq (.seq (.w4 328556973132947450 64953359567358854 64671626988029746 121114571018405674) (.w4 285910194076977702 25404050059267854 81279462309954506 286019274484549906)) (.seq (.w4 71153286610487166 31038128909650278 230602603194155018 103797138269213518) (.w4 64953359584922110 64389735307609906 65374562718910242 115619478209367950)))) (.seq (.seq (.seq (.w4 356280561721085298 374442977765689174 353573268879248306 254957292426961418) (.w4 140248075010385910 24141991007191942 374435616416795490 335310649251309470)) (.seq (.w4 153474929015458642 166995026491806734 176273710875742786 173889037525912506) (.w4 111682977442104954 353747286930692606 329967865463505450 99293989671604286))) (.seq (.seq (.w4 86773833573015142 167552960014394430 120262449413164246 135611442929274166) (.w4 64953359589378950 64248628469499698 65374562723629270 174164628322847270)) (.seq (.w4 285910176896584194 108301781607582534 322188409782086034 343754530152589718) (.seq (.w4 153907810242986674 120969757598090126 71708917981849486 65516172075403062) (.w4 130959843100919618 300967121043260010 153942518126939830 73398270420913253)))))) (.seq (.seq (.seq (.seq (.w4 102537308437547074 317718408623491506 11334064389293802 132367651790192642) (.w4 140255779977760398 356851328595594194 43839747189416775 28224113589158982)) (.seq (.w4 101269000314749882 322227887817820290 290416306468882482 77902342396125022) (.w4 94084988858468382 32020941905135430 356281236270678086 62983554435975002))) (.seq (.seq (.w4 374442977762935218 9359401784614975 71045410258962 134483532935534410) (.w4 62980492281719098 32021388787125126 374442977762934854 140388537590816794)) (.seq (.w4 175298455843612558 256357005391628354 70724726207219546 91410976579717150) (.w4 94795423693997886 256399409649618210 336295915839360265 92115527334171002)))) (.seq (.seq (.seq (.w4 101270473491156022 135322198181740962 61858943115135922 774058547026166) (.w4 23433524124778502 33848974432866570 32017854001513138 135611442919705702)) (.seq (.w4 73115992158047110 64390199154116406 118294139163838242 317723704304806290) (.w4 161461825601997446 117448932392108986 137011073870402894 295206071233480622))) (.seq (.seq (.w4 70159877838407694 66219653392828246 64391539231235190 71707736800167714) (.w4 285910185486780446 240172133929126726 120965772096242578 167557675872354994)) (.seq (.w4 94797588645612550 33848974612273835 237916730528963242 24280908295636714) (.seq (.w4 103804770667667482 140389924699835014 167558870125317126 363881090784863047) (.w4 62981402590258958 351812520127564754 74382586724815449 68472926370604058))))))) (.seq (.seq (.seq (.seq (.seq (.w4 91692451556428398 65234615493789478 233665577307932474 373165929372386082) (.w4 329258530238040510 66078490671915494 62981402903645286 21745962921037146)) (.seq (.w4 73497948004190 132367651790203158 64811595578805886 106471215012716478) (.w4 120964883038012282 279128360473929630 31321867205935106 61151595174003250))) (.seq (.seq (.w4 15695320371240702 117448790829892386 329257374871134694 64390530126389086) (.w4 64952539225589538 31317254668748594 73396616682865582 356280119373532262)) (.seq (.w4 62990916277308422 71968828596063 140249161576684090 19774628607888338) (.w4 62983228067880986 52431566149616898 140246064859774978 144752897651346386)))) (.seq (.seq (.seq (.w4 80433478332781418 117449121368704942 304207227170784054 116753134999241774) (.w4 204703155804116310 71707672356921182 64389537729152822 65515768362239778)) (.seq (.w4 64671626988029762 103234111218321194 73396616695317370 68331458739506182) (.w4 140388537622536218 356280119465943878 63026637503925614 69596764762605757))) (.seq (.seq (.w4 191764339409225562 161359995153355906 197815329599457650 340102322148414974) (.w4 62983696173311002 111677213565454926 120974606781450134 68471955749545870)) (.seq (.w4 78885593546164214 76493129231435574 64248628469500462 285910194076977702) (.seq (.w4 108301781607582534 167551143462775186 340095809914118982 358812084239280318) (.w4 59604037920296882 346003460906616146 73557799796750 300973954508858238)))))) (.seq (.seq (.seq (.seq (.w4 374442977782206134 31317340432437134 58056114500478862 224127665322367563) (.w4 19773619510116638 351780578695914898 356286647689348014 374435392877431686)) (.seq (.w4 37340315904714654 289148840095580594 275498330094381230 103657444534193518) (.w4 65516172333491754 64811595606853442 65093079166821438 87618258503143182))) (.seq (.seq (.w4 94797588645612834 64530112032346966 275539690567180222 44023756274870237) (.w4 43989289123648533 256922978744598530 70161046031507094 164459634358815550)) (.seq (.w4 106613082081268626 341930899953362474 356280561773126778 98589520501345158) (.seq (.w4 65516172075403062 64671626988029762 140249182880597802 356843597848317846) (.w4 65234615522240914 275532956294907706 304207665312241189 109992212036264982))))) (.seq (.seq (.seq (.w4 191615239314148210 79589027557869558 174164636913043706 103655129476434434) (.w4 32873076269845366 116707905802013798 138141865781560086 37790702223823762)) (.seq (.w4 16405089387744618 97884265427699482 135610532303538838 356287442537743226) (.w4 94796780950717350 98588605666232946 65234615494313782 90147676426405690))) (.seq (.seq (.w4 92825098856498990 44027076575956070 43984135252677853 111677213565454926) (.w4 289145305462282750 115626337172138262 93945441128228014 94084988858469106)) (.seq (.w4 90147676374501190 326444888530159406 94798125500140914 285910194076977702) (.seq (.w4 356285359199162126 308294313888351459 115625675778230730 356283787437083546) (.w4 308332079501223838 0 0 0))))))))
def a8 : List (Nat × Nat) := [(1190,4178683994220988395496983757324304),(1434,7849918982282716275695941282160785),(485,2576061637162216430515717862039563),(1454,21103462022434591890384289705262055428),(2651,436943829350516322010659856090819459391499),(2257,4178683994220988395505232309248016),(1957,280426735867153098295564922093494667321402),(312,280426735867153098295564922100093951795265),(2190,1570587215889751849071814992517113764955989505084274313713719257292805)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 64811595583136313 285910194076977702 308323803103563662 74391112146167205) (.w4 120271481929140762 343762660494606462 308294292570967254 275496783843230946)) (.seq (.w4 167557675888485438 135611460251749382 65234615782673286 94789797492492090) (.w4 254667827893342102 87337659695171634 254701046106361110 74241518415974957))) (.seq (.seq (.w4 115900828608695458 254670701366316238 19642120286045942 71831228977042) (.w4 275532861662635262 32306329550006061 352938475970431878 109152692029688905)) (.seq (.w4 41167629050779294 115900837197325126 21611611968446634 356280080678060738) (.w4 64952539245652370 94789797492492082 52013392026079122 132508385013596162)))) (.seq (.seq (.seq (.w4 100701768376295063 101684293779531410 101545192591656158 16221334586328322) (.w4 104642834499829998 111958937910977610 135745445823319126 16542854761619390)) (.seq (.w4 218498088241530194 361065622474687394 347421134336534430 326870481173285690) (.w4 216668981919421838 147846748072781614 135744462375684970 69033715931219958))) (.seq (.seq (.w4 101550823134267174 495800317709266 43842916936516982 45111778871552462) (.w4 53840187457342342 356285359518718186 47922371121317386 132367651820208130)) (.seq (.w4 356846101666268614 111222313235974790 352938033569273194 47500356291077777) (.seq (.w4 22454605537576194 235669006742132902 74240474674036974 147850880108668718) (.w4 49199243365647582 224407568054943762 45108278591036790 103798036194854034)))))) (.seq (.seq (.seq (.seq (.w4 64811595581827474 203157457195966398 130957820004214686 47921778372841106) (.w4 132373776133326346 275533931242786486 275502874375692457 203157457195968914)) (.seq (.w4 101693599855126430 103804620200414170 285910185486780926 324472618090800939) (.w4 352761007866848590 21606479474923166 356280080678060738 64952913172696850))) (.seq (.seq (.w4 76493129232484146 79589920910411558 140253632433030982 132373776133326278) (.w4 84234008916594358 147890805879285562 43844832496520157 50876621718490010)) (.seq (.w4 177407702441723386 108580348861550698 107878585822284790 71831231209110) (.seq (.w4 356280991311668478 64680302756433678 64953209243502378 65093079166814002) (.w4 356846101598511038 275533931034643410 322221823319680801 329259853080234034))))) (.seq (.seq (.seq (.w4 135744904661240242 94084988858468518 106476635227752262 329821818624378002) (.w4 102537308361133278 271983560933313326 356850774476654326 294186584272735110)) (.seq (.w4 374442136127349638 356846101598505798 106752600028783759 147425622234964934) (.w4 100700801901860602 271983560775507034 338828791054927606 289155218002480130))) (.seq (.seq (.w4 103798040489827990 64952582184053138 65374562735949618 285910176896584194) (.w4 203159677730228870 213964575243577246 85922970721389434 100138242797799486)) (.seq (.w4 203720643376782406 41167092138972082 64953411124013458 203157663526094642) (.seq (.w4 106328759542032286 209348906193454510 54396501816315790 132514513621681822) (.w4 319975657526234802 35933009773797790 231731101707340670 36241193934587590))))))) (.seq (.seq (.seq (.seq (.seq (.w4 277048134828883970 356850774732637442 140107268825353094 61996450710097810) (.w4 495796210800447 358391203460096982 52005751279259314 45114819718745038)) (.seq (.w4 223711405381953979 42293103513770426 375847247281193990 107735924131039626) (.w4 62001252484844546 356280200962711190 140107062412774278 356846101666271122))) (.seq (.seq (.w4 350790696148573847 169240173474031638 101271650306562598 258186137327435794) (.w4 138137480757580354 115338806359298962 330391216253111030 119418432666279486)) (.seq (.w4 356280548917716782 95351879663030030 94084988858469106 65234615494838086) (.w4 64671626988029754 140249183052302122 101551862494860942 130967123152931462)))) (.seq (.seq (.seq (.w4 54395385002135182 132367651820208130 115900343449987103 64671626988031202) (.w4 35793526492956458 20481752015634938 47781685129319114 174025987038713274)) (.seq (.w4 324897991667682110 36383829794694082 50876612816083202 222440060714811410) (.w4 52284726602177906 135611442820098070 64952582177368466 65093079166814002))) (.seq (.seq (.w4 140247799901134782 41174123074754190 11333368696607386 47922431212716502) (.w4 132514513621681674 86773832433897138 36384259360361214 174173669237391918)) (.seq (.w4 285910176896584194 101551862713094810 361389575962692230 117871286736063809) (.seq (.w4 90144339184519922 117692836020029230 103092699290862070 84236577332202686) (.w4 300545655967780218 356850774514673686 174164619732650494 285910176896584194)))))) (.seq (.seq (.seq (.seq (.w4 86773832537049734 74239624392412462 361346754849342474 64530112032346966) (.w4 319975087330369470 356851328573705030 132514513621680666 326451038126050994)) (.seq (.w4 135604167176686798 94084988858469106 65234615494838086 110659341947701050) (.w4 105352011081253790 145314680264007674 115203596701471566 146160372063603938))) (.seq (.seq (.w4 54406066625513222 132367651820208130 95351836772870030 91410976579717874) (.w4 90147676374239038 140253632432244526 101551862494862998 167558870125316742)) (.seq (.w4 101260689601636383 141657300939374610 255368308047551862 326445923605873338) (.seq (.w4 352902896467773882 135611442849844542 98588841895201670 65234615494313782) (.w4 64671626988029754 319967936320046890 356851328573705030 235383472942650071))))) (.seq (.seq (.seq (.w4 71461864014862 145734367364841978 4433825941226742 361063621978823770) (.w4 374435255640074126 41169995367123782 86767283759120891 319971857377198586)) (.seq (.w4 356851328573705030 83530789817717463 324471265104298406 82545026037124158) (.w4 112100147518966042 121391970037606202 300545041692429694 90012496592971798))) (.seq (.seq (.w4 64811595593222134 319968674849163478 19635145569536838 64671626988028938) (.w4 94797588563167018 118714719554936267 106610590935752138 64671626988032726)) (.seq (.w4 101551862722791210 169705116822735494 44685812614634673 24566484940296250) (.seq (.w4 147143718006752718 356850774544420162 90147676662336390 101550823134529326) (.w4 258437402459703942 240748234 0 0))))))))
def a9 : List (Nat × Nat) := [(1190,510093261013304247497190400016),(2257,40924276159372835018528496157699955971760398385192),(311,1786242522905883904942492199531936740196501005937228148731681562026013),(2507,560819406210055914022455627867311189737500),(337,3958861427532790633856077592742357835658682400),(2506,57223235451865638207510632042729640472028448244600512400497376876330251255824),(2273,39880998262736069146398014605762232350),(1957,34231779280658336935978844934411599888),(2565,280426735867205105378958598353820863496238),(258,526799644279445855297567864170657253687354),(1045,334871914574552774282516643122784418349102),(2567,280426735867153098295564710397922492153861),(126,84753780375029015123211523059744987495661639849360954352065789963),(1205,18819119679272699340695698160385803901850555465739),(1906,1262929743156258243170118247492921481337684516926147477515),(1836,386882686680318983396144779536705579826346449539547147)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 146157245549839881 52284726633627774 81300750435474 327710314999254090) (.w4 176282494120692658 328556973132942266 85928124456444990 374435255434028958)) (.seq (.w4 64953359589378038 65093079166814002 64530112032346966 41168608098983870) (.w4 356278513051049418 258430307266142234 35821206327724450 63269689440010798))) (.seq (.seq (.w4 361352325520623022 103804787883451270 140388537389492626 288276589182653082) (.w4 138141711321602678 145314680264003426 341927034483581018 85930199123566942)) (.seq (.w4 338828791114172958 135608977765370874 91270492782660486 64953359589378642) (.w4 65374562735949618 174164628322847270 285910176896584194 275539707906427526)))) (.seq (.seq (.seq (.w4 327571608985602053 376406624032330306 73115983627751182 64671626886186806) (.w4 66220087356360490 141803650703133318 60729778874554006 115336577269307746)) (.seq (.w4 132367651723352198 203158844506318734 41167302433508214 101551862514910466) (.w4 361389575962692230 115341224423917573 289152954692075522 203158848767469598))) (.seq (.seq (.w4 45107952107457398 94789797524211446 26364123429153170 114915670407185106) (.w4 113789405474916614 356280080678326830 133777756943525790 347410651110910314)) (.seq (.w4 224407568008157442 52006786424313058 130535933899506834 132370348871585418) (.seq (.w4 72308160413109942 19920563109570221 26391438227998398 47922774857155174) (.w4 333199540586873586 132367651723352198 90012496635039378 140112894944151350)))))) (.seq (.seq (.seq (.seq (.w4 52005751279259538 319968593225778322 74249915345734470 167556387622027822) (.w4 103517693708569222 21611852588327874 274086260813270974 289152954472668722)) (.seq (.w4 64952582208163598 65093079166814002 52005751220805566 26359948446991618) (.w4 361345767156686186 374442977990747014 140249182874307398 300380013181211290))) (.seq (.seq (.w4 336014037048957266 107177814676277510 72271829177270886 73008046212618) (.w4 220897656409885674 132367651756644722 75507674821240718 94084971678075006)) (.seq (.w4 101550823135315782 275497913520949894 338828795356318674 108158673251019154) (.w4 167558869965809694 283382545940387487 131663049260207082 73537564699987902)))) (.seq (.seq (.seq (.w4 271983560933310466 289152954663371314 108158136396486302 135611443076598778) (.w4 73115283494210438 94795423693735734 356846101666271126 94340330229009270)) (.seq (.w4 316453514765863650 47784459700996910 106611991172154562 192178404301277854) (.w4 329683027777489618 92819923399022850 105484300214536230 111256139227660306))) (.seq (.seq (.w4 167978286394449866 52284726413825058 331367079949700302 333199643666097326) (.w4 356280991311666538 97885111500738318 78885705195915902 94084988858469106)) (.seq (.w4 65234615494838086 64671626988029754 140249183052302122 319967936149919374) (.seq (.w4 356851328573705030 251291211722169935 101967886188749262 153334191591719882) (.w4 64811595581820686 79589010377476010 91410993760110842 4436381302327102))))))) (.seq (.seq (.seq (.seq (.seq (.w4 176248843924212942 331373110130838450 48907963089228818 211129954141958) (.w4 338263268396439666 234120207112276006 115335967310413950 272969182693893618)) (.seq (.w4 135611442851292222 64953359589378950 65093079166814002 64530112032346966) (.w4 103235232069132222 94789797524210834 195668624681150866 101968392874169002))) (.seq (.seq (.w4 145734367286199242 18094596447210286 41024984395351286 188095672559802626) (.w4 19359498721892506 356850920512225978 64811595583131406 285910194076977702)) (.seq (.w4 130957489323313798 140108449839386258 47922431212726158 132514513621681674) (.w4 27375169292308146 310679313388742326 66083142151637958 31459276107485430)))) (.seq (.seq (.seq (.w4 222441911850175602 24559282444898982 86345990416172494 68473918519708066) (.w4 41174440630355766 130823825533634622 101551862703263374 140255797384383110)) (.seq (.w4 21744202128232334 56930008454989198 132367651820208130 92824394604909227) (.w4 121389504677219254 181345379958984062 356287970790015674 64811595606206366))) (.seq (.seq (.w4 64530112032346966 262833260839280574 112098369498450510 24564225939805242) (.w4 86768202884779386 168114183337481974 264948490164044394 97893795984117430)) (.seq (.w4 140112894944151350 374435186886250386 94795028514678686 304489982320480939) (.seq (.w4 112101002276707302 64811595581820686 79589010377476010 91410993760110842) (.w4 322048870317885246 66083919730511898 300547927996566798 16818626021365494)))))) (.seq (.seq (.seq (.seq (.w4 634360322137226 234125726105011446 4441024348493938 135611588817650362) (.w4 64811595581819782 79589010377476010 91410993760110842 90147676374239038)) (.seq (.w4 140253632432244526 101551862494858102 19635145553160594 289145773357211214) (.w4 140390758129537706 153307224725989262 116039654752196722 356850774531049890))) (.seq (.seq (.w4 43709307862355858 16854570652206414 80683206253717 142078817694197570) (.w4 289146426119619830 179376471233499030 141939063482944458 41169990999542714)) (.seq (.w4 113757619657575374 256919413899469730 133068603403340830 300547936590043086) (.w4 135611460028015678 64811595606854534 174164628322847270 285910176896584194)))) (.seq (.seq (.seq (.w4 289149849211309966 94787954703536022 16301237016397230 181622242014209885) (.w4 255509406226521178 153342407815398278 41171915259841414 356851328580002694)) (.seq (.w4 19776510028612142 167559007372124186 292144249183866774 194149867081505761) (.w4 66078842882034166 121386219215981682 356286124010442110 90004791467911070))) (.seq (.seq (.w4 69033715931219958 90147676373452582 74247750393595694 140394468733026862) (.w4 180780518779688335 84936566775030938 112097415918192470 22736249069306538)) (.seq (.w4 121528416798048382 194150524215430370 292103910578521862 19638010233291314) (.seq (.w4 319967936307988542 374435255640074126 140389924657630022 320012891733037722) (.w4 173884407741753333 256917034564396074 19780160620538170 214456833186930714))))))))
def a10 : List (Nat × Nat) := [(1836,12053200158767436426831967520397912157238376453530346053681163),(254,10345920455935610831134971693887349142661683133922767884730372),(1957,4178683994220988395478840808783888),(513,18481945442309711855538753512624291519639682235557123645898757),(2567,4178683994220988395505230094532624),(1089,18270922748552587208152682062876086165813695307787),(119,2157921349932360768210475991956206779706926527985251336196),(2273,4178683994220988427036474800078864),(1523,19166318550900974128249733551617492500291026812105494892654328582885840612959717068309896500608800144271738011654)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 108441548392699853 300548159913003774 108160077967329698 275504661082082298) (.w4 135611460251752078 64953359597244178 65374562735949618 174164628322847270)) (.seq (.w4 285910176896584194 140389924699835014 134200171504046746 66221740977097598) (.w4 130537269686897502 47755830694579890 104923880060298898 233977531583399170))) (.seq (.seq (.w4 88460488701578974 172765181919699470 134199970551507306 101684547016271538) (.w4 492742570480274 228065119304484166 265367382829111822 41167092202803326)) (.seq (.w4 70723446281800614 91410976579717150 101550823135053630 25124805045587858) (.w4 130535938200898514 211187941147119282 322081953451544602 64952582237791190)))) (.seq (.seq (.seq (.w4 65093079166814002 211214910332542910 148409234196600801 211179790558632194) (.w4 64952728472725390 275498746880395058 132514513621680746 94788719284784818)) (.seq (.w4 118159302797725819 103372662440266162 68479678069811510 94795423693735734) (.w4 356282065186652874 110659380459540146 115908649816490894 71716640538430666))) (.seq (.seq (.w4 215161160609630006 111932056777856641 90989056422646462 346287744781591474) (.w4 322087712924307478 42720530109629710 33855460022747154 54397743069468642)) (.seq (.w4 4302661729977682 135611460043214518 64953217830431122 65093079166814002) (.seq (.w4 64530112032346966 140107062412779454 106478782673915794 275498746672645574) (.w4 109847862557837783 73116804138476478 66225713557604150 336161843180046294)))))) (.seq (.seq (.seq (.seq (.w4 135603347029559362 174164628322847270 285910176896584194 32160077649716563) (.w4 295488615629786062 104506375024090566 374435255640070002 103661885460121398)) (.seq (.w4 289153534333355462 167556387308900246 295516433896253326 168393893233755653) (.w4 371337600463994882 55663190870263366 118433682482332446 341221225540029610))) (.seq (.seq (.w4 92540050594925322 64811595602536850 140246867858623022 90997135003944390) (.w4 356843507652823106 25125926170599022 65093079166822286 323169315681935294)) (.seq (.w4 28087550853319226 117025998566656066 295481021910945054 374436226302674778) (.w4 64811595583129562 285910194076977702 106471073272499014 88603073185253114)))) (.seq (.seq (.seq (.w4 167556387308900246 79315475936814990 70588730332481858 333481870561972050) (.w4 90996709812934374 115900846010337862 83954050337279178 64952693848738414)) (.seq (.w4 64248628467140402 90144356364912854 65234615494051630 94789797492492090) (.w4 111114401060263655 101683327204664206 106193648457942058 290976413073344186))) (.seq (.seq (.w4 56367251936322518 37930280023300658 222157340275704278 211129986256814) (.w4 220193097238249474 242006278129124010 33847501259084042 83961338661119902)) (.seq (.w4 285910185486780550 103657440239094598 274088176323333074 356277718553927706) (.seq (.w4 371339078010572715 51168430275109846 325176236834227090 115197158431590938) (.w4 103798036195381162 65093079166822802 64530112032346966 103657435901927358))))))) (.seq (.seq (.seq (.seq (.seq (.w4 88603073185253114 167556387308900246 311350815667726222 212310775658516230) (.w4 115757561279611686 192884239019347018 90996709812938150 115197158347442602)) (.seq (.w4 64952539288119198 65093079166814002 103514340720050890 111537270895450435) (.w4 101683327204664206 54256150964536362 235948119419724758 16537812422034954))) (.seq (.seq (.w4 104079682845346738 304626295692787734 267613049242065010 4433825879104222) (.w4 374435255434028958 91692451556428398 65234615493789478 140248006231263034)) (.seq (.w4 62840875640228738 25125926170599022 219241996724110 115060157512745766) (.w4 32160077590635966 23999257407195562 274095275987241854 52004419732709402)))) (.seq (.seq (.seq (.w4 285919634451015582 140389924699835014 356282065186652874 32020018530650583) (.w4 300274759449781422 356843026375315558 64953359568669574 65374562735949618)) (.seq (.w4 64530112032346966 88595015659621190 167552023602728626 145034403750813334) (.w4 65234615560250306 277719413549893434 37508059108541190 108866410957968270))) (.seq (.seq (.w4 73819052727668958 140107268808969034 25124805045587858 132508346170419086) (.w4 353207432709266 49328509002777970 369650394476284846 192143362502233110)) (.seq (.w4 116182136035936846 147283287060319318 345722655938910426 195695943576655282) (.seq (.w4 174025987038714410 356847781003332398 64811595583129590 174164636913043706) (.w4 101544067151104514 104923837116387218 322082168199906550 91413137097558938)))))) (.seq (.seq (.seq (.seq (.w4 23574777048139582 493369381421066 48906283662771574 374436548414741122) (.w4 25123237390124830 112066686538557326 25863187215619434 152917145905597669)) (.seq (.w4 152775450636258342 92819060181373526 118574724926605142 146159040822313694) (.w4 215118846669818798 44694003188834646 345587776974031770 356843103661393694))) (.seq (.seq (.w4 64952539510541190 94789797492492082 88595015667879826 356285359326036090) (.w4 37929562730725618 54396566154839242 132367651820208130 73403905327800663)) (.seq (.w4 56480223417665602 33285543474829390 133781533456008326 156292655176814294) (.seq (.w4 147988872859161586 321516933347874458 356843507462245734 64811595606854534) (.w4 64530112032346966 4293260177246854 43137197685153430 222437195978966454))))) (.seq (.seq (.seq (.w4 49047025448060046 18086268345189946 21750704422453254 105346054055985154) (.w4 104507414271435734 265219816172755042 140115042523484050 65234615560244914)) (.seq (.w4 221629450282796858 176978368809341273 356850774684673474 11331345705536110) (.w4 132367651820208130 65234615560250306 170614422520137530 120545341917170646))) (.seq (.seq (.w4 172758340170091806 98588842068871998 90147676373976886 88597347798681390) (.w4 145034403719614290 42720530109637570 148414246575210514 275494400230621306)) (.seq (.w4 140115042523484050 65234615560244914 300272736719013690 120653975724690054) (.seq (.w4 121496845654362554 90997169415588282 322087047354192626 634622424714138) (.w4 206413170 0 0 0))))))))
def a11 : List (Nat × Nat) := [(1957,510093261013304247494975684624),(953,483259449656010053703126303475814051209291),(1500,296760289479402719450939672883618233573448),(1054,2297255820223779095316956981045840776580431877),(1528,1256796017173439934816991907065397328330428278219714461742),(2388,179609876004208342386126468188889713332374569659138120),(1465,2297255820224083336420932420969712789720875054),(629,34231779280658337194282827951532097552),(747,9939711231832238902939917933494827263873311902326235186062110878513709061),(183,560819406210053446605374397848512497254428),(2133,280426735867153098295564791470962122031109),(2166,4178671603033089216645176048025605),(1257,1379409132565171977855330191870743728464538071218201509893),(1212,554657590938203472387019178042),(1574,474655743744327568507096996992362437887263883333455630080170892284562495458857005980024176645)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 300267960655484897 356843941265080442 65234615530622734 140107062584477498) (.w4 167556387308900242 35510195906619278 271699796501267462 32017853979627910)) (.seq (.w4 112067043113246746 73399417086616946 103804787883445066 102390807277669190) (.w4 137436353219953651 294777858536704930 172759658860187474 374435255434028958))) (.seq (.seq (.w4 64952693848737958 64530112032343858 285910194076977702 104930670302005894) (.w4 175332133673174814 236942073739942381 66222337747649522 174174068696885150)) (.seq (.w4 285910176896584194 356277718553791110 41168917521697238 175332133673174814) (.w4 356850774581644361 44684172119544199 157838689008688502 25124740585031718)))) (.seq (.seq (.seq (.w4 41169999843108750 15273394437719838 115197171304042886 157875376478168990) (.w4 102667999927403237 110836967644931462 108871728280438702 374442977762282610)) (.seq (.w4 174164636913043706 285910176896584194 195980064321112710 133352844024157046) (.w4 36803332108002698 265360553860727834 145736836968154358 300272255420531242))) (.seq (.seq (.w4 41167311129350038 356282064953476894 117552115908022162 192882946244151214) (.w4 73124015124580298 33287613632285510 220183935841538094 641163469983634)) (.seq (.w4 44685408879451510 88599598448450650 71708643309322954 289153895112443702) (.seq (.w4 64109093614985558 304451457494225562 35539555255781294 101965326312604094) (.w4 195978316322635794 255368767720855666 356844718579449982 64811595581819782)))))) (.seq (.seq (.seq (.seq (.w4 65374562723629270 64530112032346966 25125921694621630 300272255498921870) (.w4 167549936282963862 216917004546416278 222438554543710 32160077607017606)) (.seq (.w4 140389920371051470 153443864618664650 103516930302220402 41167671848538998) (.w4 94789797574944670 167556387308900242 300272255498921870 336155172960702358))) (.seq (.seq (.w4 211185438451638482 64952728266803034 120372182854338354 98735639550427982) (.w4 109849013702820750 73819052580080998 103804787646335042 64530112032346966)) (.seq (.w4 25124805003124670 120446978525830806 101267664527499685 2465901921243786) (.w4 111544572326118286 135611460032204134 64811595606854534 174164628322847270)))) (.seq (.seq (.seq (.w4 285910176896584194 275494400195496774 333450088909574810 93945982291085894) (.w4 91692451556427806 325177065723725606 135602556513487398 121246860246945839)) (.seq (.w4 133071742770678530 371342230518435534 195982237523053394 54537484040345486) (.w4 374442977675772570 64530112032346966 52292384453103502 289145764683125402))) (.seq (.seq (.w4 325184315900497814 285910194076977702 111925936253241990 218307061418746) (.w4 90996710059479086 65234615560248410 25125921872611130 275496796895646362)) (.seq (.w4 4444121121491590 356281236270678570 138003549709503838 120545367614622234) (.seq (.w4 255370313841579010 73115313835157406 64671626886186806 94789797492492074) (.w4 120439780261170050 118574956829025689 74390110483615006 300548589402006554))))))) (.seq (.seq (.seq (.seq (.seq (.w4 65093079166816014 64530112032346966 120407214624579518 103659605051776090) (.w4 145736922978393750 356842794467922806 115195904427727963 208618586508954850)) (.seq (.w4 342209183708938758 22036302541951278 104079691228844070 344456834853307910) (.w4 216948648726562238 23434456235183818 222438519276034 301538519446658182))) (.seq (.seq (.w4 255371417498486190 356846346459089878 94094437822697234 101550823135315782) (.w4 103657440239094406 356282065186652874 140394808216455638 98033944102802294)) (.seq (.w4 339532345340665522 73622401652354 23433502944067590 212164540694857794) (.w4 147709201725456938 289150519445621630 135611460002455894 65093079166822802)))) (.seq (.seq (.seq (.w4 140247799901134782 167556387308900246 92827533051668366 148549756885601246) (.w4 322783089635956970 219631019010883586 132367651555050686 274094357002125330)) (.seq (.w4 94798125294093766 356277718553923470 64107182321503222 88597562743526042) (.w4 101690022099789726 346716717495946206 176277937123564918 98173290992962490))) (.seq (.seq (.w4 224409243348837550 374436226071471930 95351879662111058 94084988858469106) (.w4 65234615494838086 64671626988029754 25124534598174506 356842605507192718)) (.seq (.w4 167549936282962854 256916415044624022 140389920304337286 108689343321670346) (.seq (.w4 157843941645027770 167550872896219022 356842605507190422 83535381188481415) (.w4 188381743284684818 106898431120181194 371198280220476298 83952100421602282)))))) (.seq (.seq (.seq (.seq (.w4 69033715931219998 64670991230502694 91418922303293226 135609295317043006) (.w4 356843189851458118 272228336373796530 60739442627123186 104498974825718802)) (.seq (.w4 291396989006846050 102387555965147322 333196005839280362 70724726222818998) (.w4 91410976579717150 101550823135053630 25125921736821382 157840393973213070))) (.seq (.seq (.w4 52005751172573086 224449517109184250 103091097459952621 271699796536003570) (.w4 74106596332733326 101552988069759818 135328596724255618 28365083114281530)) (.seq (.w4 99434319126528954 73115992407090438 64390199154116406 325174733591217954) (.seq (.w4 135602556513487398 62850178540964422 212348558268105614 101266122662814657) (.w4 371339919746211718 73115932058390286 65234615494313782 2466005131396922))))) (.seq (.seq (.seq (.w4 54509258666614810 134902167755228834 212305677438885766 140256333936394310) (.w4 91418922540532426 135609295317043006 353332354506361414 140394468703274438)) (.seq (.w4 136169050054104979 212305763559483598 103795815573950310 64811595600693238) (.w4 356282065186652874 91413815593346074 94795423693997886 107737861232332558))) (.seq (.seq (.w4 300516571742144982 174169490266327802 285910176896584194 88597562633948162) (.w4 215688508654069662 324894345488960330 219624039634117570 265226593591952574)) (.seq (.w4 73115283753471666 65234615494313782 140107268742907706 356843219635605394) (.seq (.w4 272260848405092539 356709015015066590 289149853771566002 70714509301946) (.w4 291398556688653022 87611751629655018 135603883806624638 224443091753569158))))))))
def a12 : List (Nat × Nat) := [(1500,179608140314900626612192277454328570693646078827946056),(1035,348483375506321650364372609469225194225736),(629,4178683994220988427036474800029712),(1121,4178683994220988395488737420066832),(1594,8302591129628329733927592825739996735477167236049127429201675378902435676401734647814)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 101550823283427121 275494400237963910 108160047930348186 157874981576839558) (.w4 365007110767053841 216950053383381958 256916416334991042 106328153911526830)) (.seq (.w4 356842605507187078 98598037450067730 65516172075403062 64671626988029762) (.w4 140107062584477482 167556387308900246 188106318746986382 274095082704277138))) (.seq (.seq (.w4 52003268729701522 213436506914916090 349557692356175566 221741226750842793) (.w4 273664048299836830 33148495639027738 140248156337276666 286163812932194198)) (.seq (.w4 109145394967024982 160797474624178046 138560522012138594 174306211950955450) (.w4 41167671743160670 172766607925382366 101403377163899210 258186141699219502)))) (.seq (.seq (.seq (.w4 144893670484546826 48063516593426258 211108680639426 265650270950591386) (.w4 135604575210639030 70722776533110546 64953359568669198 94226082838939442)) (.seq (.w4 65515613729130278 65093079166814018 64530112032346966 103231714490916798) (.w4 275496337421697914 103796790417101466 265333612697036702 232716624755752978))) (.seq (.seq (.w4 104924082068062470 215967522624865426 174306757418222502 64953359832917166) (.w4 65374562735949618 91418961195238266 111960810248275774 101685075381521522)) (.seq (.w4 64530112032346966 88603562579664830 356843069351594822 167549936496748430) (.seq (.w4 15277204241751702 143876086232449738 66228475322109778 90144339184519198) (.w4 155769940523419438 140246502931506669 160829721213993674 286191982590495773)))))) (.seq (.seq (.seq (.seq (.w4 20621514791518654 344741372081012786 255229099473833914 2182910722506758) (.w4 227363476232669998 255659644228141074 164456851369036722 146303029491867642)) (.seq (.w4 105628864586256214 300550225791750178 115900699760469054 215968863654056410) (.w4 135603771966818078 95352412520910610 70018878349708018 94226546696325218))) (.seq (.seq (.w4 65515613729130278 65093079166814018 64530112032346966 103231714490916798) (.w4 167556387569730426 356843069351594822 140393906273321522 232680844407023502)) (.seq (.w4 116048420761698566 289156060047412582 98871608520707990 61151148650499294) (.w4 232710440188583522 211181048815091838 374440349408237562 305190010246729622)))) (.seq (.seq (.seq (.w4 101547211263510998 356287841757760134 117732769675255311 87751840563139926) (.w4 121530362499763262 192182269578876243 109145433416862286 88174723059748062)) (.seq (.w4 278027159596242258 21744751776567910 333202516999215670 131241747431497086) (.w4 64952539283787406 31318371360245554 103514379066350042 192082360274979718))) (.seq (.seq (.w4 236227889287865949 215997627035616322 320113419659971645 73397432817885638) (.w4 116041480172144470 114883420638743934 66079083492745670 110693571598683334)) (.seq (.w4 8236246264777158 215969026872121202 232856035236057562 374435255640065822) (.seq (.w4 285910185486780406 31314857907261334 268427436318730126 278038249271918862) (.w4 80219271925586 265651314627644314 31314857933999798 101551411737072978))))))) (.seq (.seq (.seq (.seq (.seq (.w4 88605121961724806 304945845710429846 14712726180143821 167129360268993170) (.w4 87755985122437322 339532014901069890 356843610541591778 64953217863323406)) (.seq (.w4 65093079166814002 356277907425135490 90997121142459262 167128458565586142) (.w4 23293542847158550 140253632627015682 270714419430752970 356843069357892066))) (.seq (.seq (.w4 167556387368019854 140394949950376582 92544822290587235 93946411791355238) (.w4 65234615494313782 92540633604392762 88175135620140254 340939806185264351)) (.seq (.w4 227365426183083366 23432798282390930 326443295212250606 19781968777122446) (.w4 103518283452194842 93953700363968014 91410976579717874 90147676374239038)))) (.seq (.seq (.seq (.w4 140253632432244526 31317241540972438 167556387368018402 356843069351594822) (.w4 78225565263758 19776831945114742 289149226624689986 51165917483968826)) (.seq (.w4 140107337295136522 63438378529787798 132509471505193069 160801404578238098) (.w4 25125925939644190 85323359715787642 97752190863738926 331933801003945814))) (.seq (.seq (.w4 108166893862587130 331369691293877394 270711876814841006 103231903623087882) (.w4 167556387382036950 374435255640074126 98589520513010398 65516172075403062)) (.seq (.w4 65093079166814018 64530112032346966 167586057014157246 318992420229945601) (.seq (.w4 135743551799495782 64389735307609938 65374562735949602 102530930410333598) (.w4 356850774457650362 76634114950408594 275498630962947750 135744436425395386)))))) (.seq (.seq (.seq (.seq (.w4 64811595593222654 64389735307609938 65374562735949602 118292429580602162) (.w4 120271194055970102 356851328817239694 92820546464030359 15132636619155830)) (.seq (.w4 64952539256521146 88633125082433330 368521115450547861 353330189865525610) (.w4 275539708065942818 99571775509302633 347976663663450550 250444553181530262))) (.seq (.seq (.w4 105348910034913410 73540592855224146 83952289152175890 65937491187402714) (.w4 64248628452984930 90144356364913266 338834228501612334 84234279521159986)) (.seq (.w4 45109975266954550 2322278268734810 114631429549919074 356850774590685886) (.seq (.w4 76634114904402322 226099772550227622 24418708104088762 90005766631000930) (.w4 65937491187403090 64248628452984930 285910202667174514 94789320640891698))))) (.seq (.seq (.seq (.w4 118300641588873562 111646913908910482 104508488034100322 70392662656358) (.w4 226103594763747510 356285359439282278 93662986846406446 65234615494313782)) (.seq (.w4 140388537561188154 118294972215141790 120261560435805494 275539707906435474) (.w4 24706926148521145 356843533451594594 167276505845635911 222865644780848022))) (.seq (.seq (.w4 70375232054094 2330988278775982 245668532565377126 151507593532869878) (.w4 45114772515653358 64530112280202194 93663785717008894 65234615494313782)) (.seq (.w4 140389924835624762 118996117036279198 120262887594207034 94791811676051086) (.seq (.w4 272364929427646866 120966575036112486 98598037685734690 90147676373976886) (.w4 94795423693473582 117870285862242775 104507414439072558 275531921035303010))))))))
def a13 : List (Nat × Nat) := [(1121,38387564173817733582381101),(2483,38387564092745243305549829),(2168,21103786540988250575392517538294513680),(1673,187854643853387842821153867374362836049924),(1106,310371750309739734429095191516649228476554),(1653,636378256593167217903184445486),(1534,6511247728146776616902701797974027),(1500,1388568906479171168233185127081018324098843586023818396246629857738780),(292,34155733428283682488442925),(1190,62267243776038116149288976),(1745,4995715414991676267033811907774078004167581713),(629,34231779280658336935965352278478028858),(1957,23403573388966520094272263664848119712271513678977000228003855)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 368529202869116565 289145189276657678 135602483693559158 64811595583129562) (.w4 285910194076977702 203164904705429390 25273806014195614 321910228761388942)) (.seq (.w4 137997546481718334 285910202667174138 156853938952250303 288024288676620030) (.w4 84233644085814214 118152800194333746 135750548437541750 65937491187403262))) (.seq (.seq (.w4 65516172074878758 64671626988029762 203157642051258154 104499137944265663) (.w4 172756927260984830 101685908518273026 368529203139645542 356843941265090574)) (.seq (.w4 64952582460215054 65093079166814002 25265456598425534 136737380555007886) (.w4 110271243415652942 285910185486780406 17808697596872527 65804738290458714)))) (.seq (.seq (.seq (.w4 64953359568670478 65374562735949618 174164628322847270 285910176896584194) (.w4 205406825978071882 2322939601158246 88602656645259290 356281236190602654)) (.seq (.w4 374434980729654066 118686163267299230 174171917111075166 285910176896584194) (.w4 356851328785260182 303960683291937238 147705589814333705 140255797367475070))) (.seq (.seq (.w4 17813254772007555 303926224724364670 135611288390541954 94084988858469106) (.w4 65234615494838086 64671626988029754 140388743719618346 25265456693061022)) (.seq (.w4 374441912763623310 94791811648399262 300546914390550271 147707097157271982) (.seq (.w4 356850774770657514 64530112032346966 167550872642068414 112100530091626599) (.w4 224828659516244566 212594459089174 318418749945741314 345443079406163414)))))) (.seq (.seq (.seq (.seq (.w4 121396866300317906 135611460199845166 97885485182947090 64390323708167990) (.w4 64671626988029730 140247800072832810 147712818041389158 167558852727472846)) (.seq (.w4 86767283759124583 300549414064132307 106610590935748818 88604073913951998) (.w4 90147676662343582 94795423693473582 327710648700736154 73557950796434))) (.seq (.seq (.w4 103797941654071242 93662986846406446 65234615494313782 106471009025984314) (.w4 118996439175072138 374435757876774146 24420658243901070 321983061850652754)) (.seq (.w4 111684931651446137 65939655858918174 64248628452984930 100840405479918194) (.w4 24702927552710374 337605477285177230 254285215974759517 186550283228351261)))) (.seq (.seq (.seq (.w4 337566624782682454 24702957628761022 103804770467250870 64811595608427006) (.w4 106471154944647102 118996439175072138 374435757876774146 321974892999153294)) (.seq (.w4 15134384872033381 360791488876317594 71707719619782542 91410976579717734) (.w4 101550823135053630 118292481139348122 62136977756719750 356846101858946394))) (.seq (.seq (.w4 324437954705426902 109992431154566206 360508793893358426 358106541273196586) (.w4 137997546278423106 73540837505311682 3588876924028874 321939863182842938)) (.seq (.w4 120262805919172326 135611442850237750 83952100438510470 79589027557869598) (.seq (.w4 91410993760110842 90147676374239038 101550823134529326 203159677730228870) (.w4 35933069796648862 36241765335638362 86483188795770126 318560965227776862))))))) (.seq (.seq (.seq (.seq (.seq (.w4 275495525438923166 321937775607088582 94789797558029266 203164904705298318) (.w4 374437201021839262 238347733996374486 138560273036287994 291401404291814290)) (.seq (.w4 326451039169219302 118293490470291850 73124552057753358 64953359589378642) (.w4 65374562735949618 174164628322847270 285910176896584194 93003185509567110))) (.seq (.seq (.w4 133350348861408765 104498575439374486 180216447935518166 112099975783321738) (.w4 135601663413652542 65234615502047222 64671626988029754 101551583414257450)) (.seq (.w4 101684396807228038 3595074471920058 2322939601159942 321939841694113818) (.w4 338828284289289166 64953136494614158 140397071661205298 35857988411008910)))) (.seq (.seq (.seq (.w4 54538158585089193 306464631889793346 356843091006398502 64952693842970790) (.w4 51162352923379506 371309516717762446 116179786866563094 322080957019264750)) (.seq (.w4 103798036195386326 64248628446964114 285910194076977702 51161321995702158) (.w4 106195271071016846 253965232562312014 210054315870724090 118722033884269318))) (.seq (.seq (.w4 15130373169286230 268322290148901306 289145279349858946 103798035921968754) (.w4 64390199185573918 65093079166813986 64530112032346966 25266663477939014)) (.seq (.w4 106336997276714414 356846101825784350 64811595600046482 356282065023999934) (.seq (.w4 326451037872032214 88603970688191846 135611460109149118 64811595606862226) (.w4 91410993760111218 90147676374239038 94795423693473582 248756917950714522)))))) (.seq (.seq (.seq (.seq (.w4 3588876995464954 132935382062541114 367265722342771610 356840385253803158) (.w4 64952913172695942 140389924835624754 41352509937355570 70160994625981685)) (.seq (.w4 111675667405144970 356848511330101526 64811595581827474 31923098217553854) (.w4 74101850321521717 103093794681071414 271694861680706490 32018236330551498))) (.seq (.seq (.w4 64952582198987654 64248628467140402 356277714224745286 65093079166821402) (.w4 120967541377142542 271729015512442782 322081897579350577 70168854320846054)) (.seq (.w4 64811595600693238 65234615736805178 92539037060892474 367398372553037031) (.seq (.w4 356277714224883614 95493947792916906 145174075927233338 240313653035862898) (.w4 172476654890978666 367398466847572994 188239799047490446 92535871673008230))))) (.seq (.seq (.seq (.w4 120965131926316058 135611460251749666 64953218115373958 64248628471858994) (.w4 174164628322847270 285910176896584194 167551057361832582 104507499000603582)) (.seq (.w4 132363781948902190 73115283543494282 65234615494313782 31915303094912826) (.w4 92827770393405361 64952539265698866 318675770712983346 108865843973400790))) (.seq (.seq (.w4 357553512774833382 64811595602530062 285910194076977702 367855726246038322) (.w4 279863511480599281 28922071605122122 322087274889939866 70168854338540878)) (.seq (.w4 367821104560409658 3588876825334194 135611459949633562 91410976579717110) (.seq (.w4 101550823135053630 100842694766955142 101684138869063726 295338089626534338) (.w4 52010600108720306 367853870800242426 0 0))))))))
def a14 : List (Nat × Nat) := [(1076,60453412284218859080712250),(2287,510093261013304247494975684666),(1337,42041399418952047119800099452398731402),(293,34231779280658336935978869676644622394),(226,3769196200995220387052810498310711464635277317),(2540,23112492602821913192158566109889415646447470346264),(2613,154166228412622374427138903887658203219864328474042385)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 321947877345798357 228069791400432282 331789751986097406 141796535294434318) (.w4 200065042087346290 132508870293127330 130538012743634610 140249182880598046)) (.seq (.w4 42714147790064434 118431053906511062 101683305737556898 15836573367863878) (.w4 265360553627164874 24982169109464518 65093079166822286 64811595602530062))) (.seq (.seq (.w4 43604327018078142 5704732356453217 43567076659626050 325176790950677798) (.w4 367821031552125990 295340722442273206 265360553627156526 41307717748590330)) (.seq (.w4 64953217892951966 65093079166814002 100842694724755390 167558852896555718) (.w4 132375000544609431 140106070210714758 57779577979244438 14996069757288450)))) (.seq (.seq (.seq (.w4 140106070210714758 289145240696324806 106195790706347926 135886256308037766) (.w4 92683240455611330 246645856464611534 325185359591575234 233280227523759394)) (.seq (.w4 106328154198968042 135611460019094678 100278327692561286 90144339184519734) (.w4 65234615494051630 140107062584477498 103656237648514962 167558852896555718))) (.seq (.seq (.w4 98879392182994071 121114691419180246 356850774544813422 64953359849294726) (.w4 65374562735949618 174164628322847270 285910176896584194 41316277726022278)) (.seq (.w4 368525994763790707 24984071736198942 37233162989175962 4012322286403602) (.seq (.w4 5981517454443402 368531281688199170 130819492016623286 24983981657624334) (.w4 73264773232821402 319589403509984306 188239811708788285 64811595606860666)))))) (.seq (.seq (.seq (.seq (.w4 64530112032346966 177092697614000062 325184401536655450 319548146063445102) (.w4 135608866028985750 64953359568669574 65374562735949618 174164628322847270)) (.seq (.w4 285910176896584194 41309530307103366 167557804972383146 271880516172458386) (.w4 80160004813293945 176277919766481786 98878215385320378 92544981337973982))) (.seq (.seq (.w4 271838064493792558 356850774782319530 95352261939505554 94084988858469106) (.w4 65234615494838086 64671626988029754 167550872813766442 373342633107327874)) (.seq (.w4 366413154261344997 120831923708693426 99153995198436242 300547902126230486) (.w4 87619113210028122 118293555084862966 32169870052494682 321937767007988082)))) (.seq (.seq (.seq (.w4 103798036195387278 64953359589386642 65374562735949618 174164628322847270) (.w4 285910176896584194 167551057361701510 159667155235414975 206959473914743074)) (.seq (.w4 64952582184045054 64530112032343858 363846465565297458 111684931582757810) (.w4 114635556974301982 65939655885914814 64248628452984930 285910202667174514))) (.seq (.seq (.w4 115625671515507334 5992216120862734 374436131761356802 295628922398025630) (.w4 105484313198791602 302661751976299310 51442191399987434 73897065382506)) (.seq (.w4 356280995763529742 73115502561660686 65234615494313782 100841303333340986) (.seq (.w4 120973696075240090 352302688958490526 109989561947194562 103092720941600106) (.w4 170086251971152654 24702957628754330 135752180323910326 65937491187403262))))))) (.seq (.seq (.seq (.seq (.seq (.w4 64248628452984930 100840405479918194 170127329287802202 318041243798935965) (.w4 82548350231841257 109991211312679766 5709585741186798 70409551947782)) (.seq (.w4 90003000498660174 285910185486780610 203158234584393118 289145773271089254) (.w4 111677789091205014 118996714274628018 300514913884776850 170084950751775138))) (.seq (.seq (.w4 118997238040823222 64530112032346966 338835328041426878 167551057563424398) (.w4 220889340226283922 146971864339121910 115303674596755914 220891974175099298)) (.seq (.w4 322079617015286654 225251847006126090 21749725171751190 100702008820170754) (.w4 264524199245056842 356843941265090574 64811595583131406 285910194076977702)))) (.seq (.seq (.seq (.w4 25265456634466190 30048992771942286 225957252385675510 50601893999617974) (.w4 6122082891138410 6157868689064106 16965015767685229 101266642451497854)) (.seq (.w4 44688475687162486 1619686002859094 265360553623356770 285910185486780406) (.w4 140394468900012594 70676049206727 141935335742581198 19773687984227022))) (.seq (.seq (.w4 268144432368001050 119419124080773710 289153534371506078 115307372800839574) (.w4 72553334338425098 101268807239540826 255230632867467894 633385314747490)) (.seq (.w4 73117456880180598 94084988858469106 65234615494838086 64671626988029754) (.seq (.w4 140248006231263018 5708232823873970 100849300485383582 295340722724088210) (.w4 289145279349850286 321941288930977806 2227488307348174 134476222754267741)))))) (.seq (.seq (.seq (.seq (.w4 337701199140817750 89301095417972922 84937593304323366 119419124080774522) (.w4 100840817819592606 356277722973405250 105633795243804867 331375588326967714)) (.seq (.w4 63686121113986222 374436225972374486 64811595606854294 91410993760111218) (.w4 90147676374239038 100847135692752686 356843069545974646 101692552955494962))) (.seq (.seq (.w4 3588876825731274 140388537630924826 356282064953615294 116883444221247551) (.w4 290554209339244550 1623345261646286 326163460985126930 86774370443396882)) (.seq (.w4 119278730187967598 6122254986182718 3588876838444654 103804908080013746) (.seq (.w4 64248628470941794 140389924657635262 203164904874511222 25273806014195614) (.w4 360820849261348278 15978096815186105 73441808683822 132510867440736454))))) (.seq (.seq (.seq (.w4 77902192098741938 64811595586537502 285910176896584194 25265529612208966) (.w4 109847866747201422 52013392118879886 231590432857168071 71856997472414)) (.seq (.w4 303500503162098370 73959137328963610 319413812360449382 360789792317705570) (.w4 103804770419671758 94084988858469106 65234615494838086 64671626988029754))) (.seq (.seq (.w4 94789797492492074 338835328083890066 167551057563424398 138004060620695954) (.w4 59612177125937770 223983714962310362 91413137011188074 140112894944413502)) (.seq (.w4 61292883522162578 23438210020084122 103795669667217414 31742503521421030) (.seq (.w4 167557804956517814 356851328596249222 349949238935851959 212573107590070) (.w4 58055590541469562 45151889654221702 0 0))))))))
def a15 : List (Nat × Nat) := [(1752,172884213408883360577013047382627041026052),(1770,39880998109221831355744364398264033297),(2287,62267243776038116149289018),(1569,4259615215139321614861094711688999068047491131),(1044,60453338425184970204577856),(43,371616925878826501424543387001280786432011),(1008,20462561848294688928396959104587287903135911256068),(365,510093261013304247497995706432),(320,849337061538513665450628237383412961463838743547276400900649997795387)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 106332285704930561 321947877370430342 356846101858946394 116748049557652739) (.w4 111679622981552970 322079200286937634 44685615044695822 73557811725530)) (.seq (.w4 130960276906645726 70020068121454478 65234615493789478 140249183052302138) (.w4 120263428741342622 228875675431283090 50174621901325706 179369935686539362))) (.seq (.seq (.w4 173884407746995930 24418708104094762 64953359597244178 65374562735949618) (.w4 31739548602535822 356843589067155342 64248628469502014 223537168537690046)) (.seq (.w4 189925904263217154 1479485385413906 5703925115191302 256924430743970650) (.w4 3588876838446970 120829544032444442 86773833573010182 120261560449442878)))) (.seq (.seq (.seq (.w4 91693641328168246 65234615493789478 64671626988029754 140107062584477482) (.w4 203164904705429394 374437201021839262 356278521611619278 133067807730410430)) (.seq (.w4 141941597487573306 264940252685999198 140389924699835270 264975067445134214) (.w4 213715659241095785 15945043870164878 224837150636704218 303500503162093742))) (.seq (.seq (.w4 109847866865688602 51166162575106934 51440520824554190 103804787883447950) (.w4 140247799901137298 51484561259696022 204706205436153201 103804787566389538)) (.seq (.w4 64811595606862226 91410993760111218 90147676374239038 94795423693473582) (.seq (.w4 356278521605333950 214555449172791962 21745099584111198 72656255667208682) (.w4 214592584270415790 214555901057895689 101260930069502178 61018220508028370)))))) (.seq (.seq (.seq (.seq (.w4 176840341363949570 356851156701088822 31314853583850094 106478782668931138) (.w4 176844322052342702 62567771772095850 93944462106495958 64389507664381750)) (.seq (.w4 91418922295166754 135609295317043006 356843309893486638 145321461122967954) (.w4 368806284363762426 111686503623362606 120975165127205298 98598037450074014))) (.seq (.seq (.w4 65234615494313782 64671626988029754 140388537561188138 51440507780137670) (.w4 120658506914669502 71012037209729362 121530186480686462 240875091191728866)) (.seq (.w4 189647019123609366 106197793091429818 101261947965479950 357115891485530) (.w4 201470239607430090 4015354319672986 144893670271290158 226799126098284370)))) (.seq (.seq (.seq (.w4 322087713072028214 101683305635718102 264526277796239282 132512954874011006) (.w4 135604566619655858 71707719619776274 73115283509676654 64389537729152822)) (.seq (.w4 65093079166813986 140247799901134782 321937960266304306 51450845842441370) (.w4 356287842009813658 53838362319953279 140386656147670778 115485191743636935))) (.seq (.seq (.w4 64811595606855010 91410993760111218 371304358427297598 63825965106403690) (.w4 121356185495998350 327816319948755874 115485243262963746 64953359588067910)) (.seq (.w4 65093079166814002 64530112032346966 317296027321475006 173180303475150206) (.seq (.w4 267754658698699802 54537484040343986 15410800093889594 266064228183509834) (.w4 2322772248821934 249183830153166950 135611460264592538 64811595602536850))))))) (.seq (.seq (.seq (.seq (.seq (.w4 174164628322847270 285910176896584194 100842694767086214 51440507780137670) (.w4 369060173861823422 226387242988404906 33145450239699198 24985188543433682)) (.seq (.w4 100700849257744107 322082344319522062 101685663592942026 111675199265115034) (.w4 300974495662811370 93946411801583442 91410976579717150 140112894944413502))) (.seq (.seq (.w4 31314853609672594 62280034763083098 356850774651898758 170225575505013138) (.w4 322080995604370970 104081160261144746 64952582198992918 64248628467140402)) (.seq (.w4 356277714222123846 65093079166821402 120262432301321998 56620475812358546) (.w4 228914479346686030 212637440476758 133352826937220258 120831451196500282)))) (.seq (.seq (.seq (.w4 289004902739023018 266916787862702126 3588876838440038 121113218261000626) (.w4 233276057301354218 24981860157958478 167557804672617346 356281227542073238)) (.seq (.w4 374435255434028958 91410976579717742 90147676374239038 94795423693473582) (.w4 314902151169871759 356850774530130618 64811595583129766 74240994410170882))) (.seq (.seq (.w4 48913172793036691 214312520843886 324892648902825330 83960784607445130) (.w4 64811595583129562 285910194076977702 356843198181477190 131241704479985274)) (.seq (.w4 105068581883645847 314910835449594854 109707369859060270 64953097633867662) (.seq (.w4 140247172835903282 140115596750556490 132507513091197574 300408302820040007) (.w4 51586931669796570 214983503522629030 106471915119775354 226517333585598431)))))) (.seq (.seq (.seq (.seq (.w4 35121049434783746 180216374715425526 143209184186147934 214979719781224418) (.w4 356287811705576774 64671626893922062 74241647279540010 118855379550670738)) (.seq (.w4 64952539341458526 130959125841381170 62702594897284750 203158213364354378) (.w4 10174845502295950 163612911543322314 130541530410327386 350797983554047670))) (.seq (.seq (.w4 10240917967670318 148136108636309833 140532921421600678 39900377222028114) (.w4 239324109703545946 356283512442520470 65515729711598078 203158213110204226)) (.seq (.w4 119701513850259850 84242169392736658 119984595179343154 285910185486780406) (.seq (.w4 140115059657214598 215015703013691006 356850761795308805 71711636649742222) (.w4 94795423693735734 324472827638155610 322082181015611114 64811595593224186))))) (.seq (.seq (.seq (.w4 90144356364912854 65234615494051630 74241647279540026 35115869722937303) (.w4 105345590182482954 322224494849100606 144752928577360898 251006296242458614)) (.seq (.w4 11191978496822510 356278865379656102 69033969400221454 94084971678074822) (.w4 119559595237640006 140247172821358222 353324632403152202 192884127368284506))) (.seq (.seq (.w4 64811595581820242 356843503143296958 215015741668528014 64953359592791613) (.w4 64530112032343858 135604854460416319 374435740739637138 119979050384690054)) (.seq (.w4 174165534610885914 285910176896584194 286862471276203918 288025164884545362) (.seq (.w4 139691872393961654 73115283499846446 91410976579717254 85928961927612222) (.w4 290980651143759934 163758773035934678 356843249728164706 291012503578545934))))))))
def a16 : List (Nat × Nat) := [(122,702371386323174394683925733127972383440908),(1524,1025081454663580028419758571673),(2644,554657590938054837105030709278),(856,526797982298250494690634478117001326297134),(820,5352524616573540686018113022670965212149514264),(657,23112503776334710694273199451267065108378423984152),(442,28580978084904243940087544863032451089),(995,7600981906254652850255),(996,526791335671464020600206368040308489945137),(1748,145643525990459642295282464889176709532626097850002202511865520133),(72,21011450196048678652902414345684958119217662066712),(501,289610618776846053104251343314580810338877898816102458),(79,958242668763045262151292248223),(997,34231779280658336935965325888789282821),(1527,2821332861292950634504978157134824568097202180),(2067,123945481940282988663998621237568316201270049416008204083546613277321400139800)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 140107268548141133 71711636638861706 94795423693735734 44832789830797658) (.w4 35114598440177618 356285776056230646 118855074700528966 206928285174533462)) (.seq (.w4 73115502526662834 64671626886186806 166957794541373226 101263820749212586) (.w4 132650359332738542 38915378017276198 35122208879739122 355863619260580262))) (.seq (.seq (.w4 356277044143394030 74241647279540254 71711636673466258 119558409826142006) (.w4 52147377836856974 119700401627144950 119979050384697746 90147676401896754)) (.seq (.w4 140112894943889198 102251546156181406 82684346081021262 114352273857127430) (.w4 328698419335861286 144752933063950626 251007464541720370 90005762106400846)))) (.seq (.seq (.seq (.w4 64389537733085522 65374562722449186 101544084331498022 71711636638861706) (.w4 84242169356420918 103801845792310730 11192296427556170 174165534610885914)) (.seq (.w4 285910176896584194 268008243451596686 76800465638894 35122995109105546) (.w4 52149439332288246 286867178560359766 104644329408367234 216107174498475458))) (.seq (.seq (.w4 135745445721997866 64952693858831238 216148380523366194 139970937681678765) (.w4 202879684655779710 116463761281057602 294637512058541990 85922467960268686)) (.seq (.w4 62701121730840638 103801845792310730 11192296427556170 64530112032346966) (.seq (.w4 214985393321483454 203158213141925170 71709411956296798 94795423693735734) (.w4 294673392216247578 289145189175596133 14856796666665718 140392205438099534)))))) (.seq (.seq (.seq (.seq (.w4 356280613410770014 64811595581820686 203158213364354378 108023970442972442) (.w4 140112894972071218 327676342899248006 111399638552480674 356280201200605542)) (.seq (.w4 64952539221919534 65093079166814002 119700861076706958 215014865721960350) (.w4 101264022379371857 145320246532973666 120129408793905894 71709888849844190))) (.seq (.seq (.w4 91410976579717874 90147676374239038 119559595236853550 140247172821358222) (.w4 374442977770409266 103802622976397198 227785388273080287 54540490614970694)) (.seq (.w4 44121204931493894 52144800686614470 216668561231354183 106474857154155910) (.w4 71707719619782542 65234615494313782 140251107042723642 260443769646818038)))) (.seq (.seq (.seq (.w4 374442977770409266 222583288366598982 212770676216310 32591661686390786) (.w4 288022485007404126 98168832779948946 216669029381645434 140394692030699486)) (.seq (.w4 108020302490182390 71708917981718414 64811595606854294 174164628322847270) (.w4 285910176896584194 119567923229821766 94790299817416334 140425104978808114))) (.seq (.seq (.w4 345306005683372189 41588698849542574 280456543449976454 136731089249051721) (.w4 373449758061824326 280422845079947306 353324035064401238 135745446051515730)) (.seq (.w4 97885485165906822 90147676373976886 101550823134529326 203158213364354378) (.seq (.w4 118855701686454666 296502987952957342 68619427748317509 151228532541428690) (.w4 84092790435679022 111396825161605530 307449601235294478 83952100186459918))))))) (.seq (.seq (.seq (.seq (.seq (.w4 64811595583129562 91410993760110806 101550823135053630 118855701686454666) (.w4 41598800542239538 296465449931706262 140107822716620102 111367921439680414)) (.seq (.w4 314909023217196190 307444709370832374 103798036139149062 64811595606853662) (.w4 91410993760111218 90147676374239038 94795423693473582 119560123806453066))) (.seq (.seq (.w4 356844177474786958 289119034007030578 205413702449303198 100841504932954542) (.w4 326833901950403278 83531872040585442 73546734447826294 62704819670812618)) (.seq (.w4 353324035064401238 135745446051515730 97885485165906822 90147676373976886) (.w4 119705959132366638 85926436537575826 356843528913095962 353365696367497102)))) (.seq (.seq (.seq (.w4 251709987977366765 137434179789462034 207382137526887158 83952984983150706) (.w4 69315173727537066 120130319068627662 180218745578394502 73115747372697546)) (.seq (.w4 64811595606853674 64530112032346966 102252950562514846 116470173691349326) (.w4 15554840560076702 100560601377610962 145456628935627654 180218968915387330))) (.seq (.seq (.w4 111396288341542954 353323025795585742 140386415619809514 135611442849974666) (.w4 73115687215369094 79589027557870322 91410993760110842 90147676374239038)) (.seq (.w4 101550823134529326 118864235788044934 356844177554083142 78463351012493707) (.seq (.w4 308570119546937414 116470770874389846 50878618707757646 189506427633337214) (.w4 21745602207093414 52150392703746586 356280200972665818 64811595581819390)))))) (.seq (.seq (.seq (.seq (.w4 74241647374175558 314911557067018130 94790325607800042 356843069393805246) (.w4 132508350465379962 86767683360428711 90147676470054230 94795423693473582)) (.seq (.w4 168009652696452402 154186703903070853 71049497216686 31737864903660598) (.w4 130539146604782294 85926436537575310 314911557067018130 94790325607800042))) (.seq (.seq (.w4 356843069393805246 78278169629351 139691833721293722 101545265513040686) (.w4 101402419168608806 149962689611078855 40463576369010794 132926564431371766)) (.seq (.w4 267620591204106242 259176994966414122 34695040040373126 259031003680835018) (.seq (.w4 223006352332885866 154469892730063758 71556353295954 105344898496532978) (.w4 92822655267054530 291963319121283438 106469823381046730 90567560973192974))))) (.seq (.seq (.seq (.w4 65234615494313782 74245225004074810 19362831520829330 118856105546031862) (.w4 356280119576169094 140107831273785738 99017994078627742 119984990324459938)) (.seq (.w4 64530112032346966 356843528913100734 220754096144879502 63264750212548042) (.w4 57070832123681111 149260045648073346 19352751123405594 243977260121916294))) (.seq (.seq (.w4 313774232472585990 172765095142460366 64811595583134770 101544084331498022) (.w4 253260599119153570 279726450536549614 322079887671370286 170507768649289722)) (.seq (.w4 111395738756909870 300547936593845018 280989359902755234 23293263395489478) (.seq (.w4 63268946633752578 205831821597017518 260444332208886438 356280248228056978) (.w4 130649870 0 0 0))))))))
def a17 : List (Nat × Nat) := [(1850,116971174007099781079621777),(1617,179601014624587477879682487777197677773108764326731780),(1992,172882219708864074548686723798878696644613),(1459,326692342184185952735923917595218681143300),(610,62267243776038116149166138),(1841,1256766084249370458061125759982409281535309500834925223951),(2074,84340847269243604606405176074839892667747297457219266298207510532),(1734,12454824293486449022419005710575137742597113640870938425925636),(1804,958242667250173535334343876750),(996,550057658658520103379556770961883821981984559611828024387253708848119097781099932209390247952)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 71708917981843345 64389507664381750 65093079166813986 64530112032346966) (.w4 374435740727320510 140110369554369842 294743766076827550 77903472011054930)) (.seq (.w4 64811595586537502 285910176896584194 364582016425299795 41588698849550746) (.w4 50883574128021174 244532444775386026 137998379698032634 90144339184519198))) (.seq (.seq (.w4 103239672994793262 132367587124118222 111395966252814006 118855976549031714) (.w4 62707787483253382 203158213095657362 374442977789414730 50883324898944910)) (.seq (.w4 314907592749290390 62703823231060378 85923863829089158 140246176640729806) (.w4 140107822716620102 132508385052010398 239047561235829551 774208702711330)))) (.seq (.seq (.seq (.w4 163607993806290946 302659630197310894 86773833573010174 90147676474510678) (.w4 101550823134529326 25265001348008582 119560776331503502 356844177476359822)) (.seq (.w4 210056608185035154 68612023421831166 64952539245646730 64390199158966066) (.w4 92818965651588898 328694566654088075 143907146431796226 105060709303525370))) (.seq (.seq (.w4 50886577314142478 31461994898591482 15554840554179822 289145240711404754) (.w4 73115889138470670 94084971678074822 64671626886711110 65093079166813994)) (.seq (.w4 41590708823853894 64811595600038706 119981541432958910 111395966282173230) (.seq (.w4 140250179276838606 374435740828241222 356843529156627334 94789320580992910) (.w4 326867053889096227 135745446026742402 285910185486781318 225961134221265486)))))) (.seq (.seq (.seq (.seq (.w4 70392411915810 100561485953302710 15554840554185882 137995892749834930) (.w4 100841032580276158 94788942566458062 111397349244864878 140250179276838606)) (.seq (.w4 374435740828241222 140115059879119750 292248114274273827 19352463406863254) (.w4 232538899973874422 70375232046606 51159849027048710 176417080995808134))) (.seq (.seq (.w4 118855701673215734 41598800542239114 119703433742847890 172766694048993166) (.w4 286755014286412323 241438376163091398 72033089428098 106192214016983046)) (.seq (.w4 291400094531785690 31737864913230898 205410025825832030 300548159912741638) (.w4 91271927257041314 100839181391958830 119559118531530642 135611442929274162)))) (.seq (.seq (.seq (.w4 76774677258899218 94084988858469106 65234615494838086 64671626988029754) (.w4 119700126772954922 118899420380991374 368247148102490057 39900575038115078)) (.seq (.w4 33567031304455258 242709063606272962 111394699152531194 71708917967164778) (.w4 103656259052963638 119699190535619274 118012389164788114 277893245902366622))) (.seq (.seq (.w4 279013052350662062 374442977770416014 171351445344193490 66078928873917702) (.w4 111396554709208110 119988318906941886 270857781395788546 71032341333046)) (.seq (.w4 279015221053823494 64952539258490642 103656053100447538 119699190535619274) (.seq (.w4 118864236008902542 356706372525329362 642142728297206 38070665538502662) (.w4 284395745627800266 368102248789124309 33569471092818982 135603694680746202))))))) (.seq (.seq (.seq (.seq (.seq (.w4 64811595583130502 91410993760110842 90147676374239038 103656259052701486) (.w4 374435740698739402 356277929208909082 71525506843058 367967773589574046)) (.seq (.w4 192884127287411122 71708918187232594 64109089249625910 118011633477422410) (.w4 78188991818868638 301672947437347182 367961562833160230 68470748797405018))) (.seq (.seq (.w4 64107903838783478 192884329469775178 143880128069307390 119843600176189470) (.w4 177262420971295002 103093558208825290 285770573233982558 314901163482618182)) (.seq (.w4 32167718149630170 135604171540073422 100277648835677970 96759946029893430) (.w4 90147676373452582 25124804974937902 64109127944578958 106479337033633098)))) (.seq (.seq (.seq (.w4 44825180122289515 217800048820554650 241864269525224334 54824662802176298) (.w4 359800187192682 70375187087378 38352140285974538 15275242349593658)) (.seq (.w4 31316047540063106 214703165797401518 3308286629973926 114355074347728991) (.w4 133493577332497698 134338899971869582 26671426936180706 70375187088486))) (.seq (.seq (.w4 37929914936137738 71707839878465318 108016789024737078 33154551246554910) (.w4 332323179685940318 103093699983378606 222302213833827210 66221740734221574)) (.seq (.w4 64106692694052626 66077262276791158 171210554137315366 94789995054568810) (.seq (.w4 374435740749733822 140115059879119750 144752945756148043 65656149457045742) (.w4 29206518603910478 116470191122227654 109708946073654614 373733234327883450)))))) (.seq (.seq (.seq (.seq (.w4 283797808865674322 316167358148316018 92821126244934450 64811595581820242) (.w4 79589010377476038 174164636913043706 103655129476434434 103234196911096522)) (.seq (.w4 73396616695317370 279017957076569182 374435740749733822 356843198444145542) (.w4 307129137506750350 214702136068742154 289146658082979938 200762029286555670))) (.seq (.seq (.w4 237644592944583302 106328733727139850 31315102783312202 103797147064669546) (.w4 356277718511460286 140107822587120638 279050882485135262 302237104231229177)) (.seq (.w4 238061123047467230 64248628478417522 174164636913043706 103655129476434434) (.seq (.w4 356843554654323402 15280890226092434 48767298707167855 37929932080349206) (.w4 80864920587011110 90147676374501190 119841134638073646 302242425669326899))))) (.seq (.seq (.seq (.w4 109715586030046386 103796910693226546 90147676373452582 25124804974937902) (.w4 356843554654332814 239472899255937426 70375434952502 44130799802587158)) (.seq (.w4 119981751854901190 32018244826499830 104219200421432414 143907296930634922) (.w4 105628864725455426 314909302189133858 118018818690589818 95351879689636742))) (.seq (.seq (.w4 94084988858469106 90147676374501190 103656259052701486 64109128175780554) (.w4 326444231688785226 94797588427378006 285910194076977702 283802991881588494)) (.seq (.w4 191650230428697126 237215993941272089 88181977506977818 191623700446782638) (.seq (.w4 103798040252449202 64953359566441250 65374562735949618 64530112032346966) (.w4 14257026 0 0 0))))))))
def a18 : List (Nat × Nat) := [(980,4178671611798797668151305557885066),(2150,3488891398633877708469993402908677),(2342,12706325275777392021193531047169213301029032637112998115115088),(1253,18818773919713322886149713857224141853776224067588),(844,7600981906254652850240),(2020,29322792850095094810960129798749784369215735832580),(1216,2676323559195902968201845594629212273040007197),(23,47319750683879921718107177476512322916794857914384),(1982,510093261013304247498197180432),(677,4178683994220988427036477954465850),(1361,21269230148696387831227314311587536928),(108,474677502379663280976960792679439697174000836391244436350286261079427950245560211357795983389)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 104930670302003633 118864235788044062 356844177476756542 65093079166814854) (.w4 95352798845542334 117307383231980607 192180594737357254 103098871036447790)) (.seq (.w4 32871852193027398 103803980184232694 64811595606853622 65515768362240626) (.w4 65093079166814018 64530112032346966 119699190227209090 356277907497888146))) (.seq (.seq (.w4 137959880723991646 268987358285466058 104225939410356802 32871779160627970) (.w4 64109587491922678 326444003768338470 120122356247757690 71708917981716218)) (.seq (.w4 91410976579717506 94795423693997886 119700860969487234 356843198444153234) (.w4 66227245986713486 356282103879902278 64811595602536850 325184315679378306)))) (.seq (.seq (.seq (.w4 135602556513487398 74388487918525946 108018915233041734 316564055416842142) (.w4 202172595576307714 316624931175599058 98164413258604005 87619113227852318)) (.seq (.w4 316596056125806902 66223609256550198 324895706748357726 51167927824623042) (.w4 336155152712270738 98588841894284570 90147676373976886 103656259052701486))) (.seq (.seq (.w4 374435740749726410 325184315667982222 135602556513487398 74388487918525946) (.w4 108018915233041734 114324284650235806 104363008857674214 356282103879895818)) (.seq (.w4 119699211739138670 106611811021301662 65234615736804774 103802137683101498) (.seq (.w4 66226850687060034 70723682717344502 101544075741300766 65093079166821402) (.w4 111368200333107134 202172213373373002 106468921502797138 374435740699395894)))))) (.seq (.seq (.seq (.seq (.w4 325184315667975042 135602556513487398 74388487918525946 108018915233041734) (.w4 336152446697416606 289676121531157810 335311505123516946 117308044553160622)) (.seq (.w4 314909778865488718 120122472202177870 336154641324379030 325176237051022294) (.w4 108024537196731898 93945441141860238 80856115924502326 65234615494838086))) (.seq (.seq (.w4 64671626988029754 94789797492492074 374442977789414730 15841661628157234) (.w4 220445959160259 103654300522975902 2604620734071498 87056913850663338)) (.seq (.w4 28359495218564334 75651185739402098 314903710393243554 119987910984537626) (.w4 119840765506423562 368102248789379498 93943250596205214 70018912709314358)))) (.seq (.seq (.seq (.w4 65515768347952934 64671626988029762 25124805009409834 15836616317537074) (.w4 65234615765764998 62842890007021370 32064390065753418 99996105141586613)) (.seq (.w4 82833918534813714 71567815611982598 145173908485772254 143913911003057942) (.w4 92677884839663218 32021178132796646 71709892912154362 73115932055112302))) (.seq (.seq (.w4 95773967567619894 174164602552257214 101544067151104514 119566419973704578) (.w4 119700861046686146 91419871493171602 94795423693997886 356844177474785038)) (.seq (.w4 324895595016913807 288020251600030122 99153995211803982 300547902221781754) (.seq (.w4 341924401882407002 70724189258452310 64811595606853662 174164636913044082) (.w4 103655129476434434 119566419973702346 119700861046686146 140115042464115090))))))) (.seq (.seq (.seq (.seq (.seq (.w4 65093079166822302 118047706647306174 242708406757039345 31314857824686686) (.w4 223390628230661882 230599772932736442 143907739105299370 189648810221315142)) (.seq (.w4 64811595602531006 90144322004126254 65234615494051630 42294864504883002) (.w4 225961133957154078 57633408180228626 774066968790550 38216835895721998))) (.seq (.seq (.w4 356278109300917322 374435740735704846 37974827484777034 326269972776162109) (.w4 117310561483432750 29203894376140014 176841118848590594 37647748529982510)) (.seq (.w4 93944461798346618 96759898785253174 65515768347952934 64671626988029762) (.w4 25124805009409834 65093079166821402 33145596239744782 165440317096921674)))) (.seq (.seq (.seq (.w4 374435740653784390 37974827705240454 232575951615100429 187251230449670458) (.w4 202170963297110926 92677884532690258 62840300169530462 103655138066631634)) (.seq (.w4 15836616317534922 356843069612035402 135602556513487398 327814713860096890) (.w4 314904564927236938 103803980189869278 94084988858469106 65234615494838086))) (.seq (.seq (.w4 232121386445768506 38076098407506426 99152801210771798 88181977436328922) (.w4 2604101127054070 64811595606855442 65374562723629682 65093079166821402)) (.seq (.w4 330384915402919694 119560097746455894 25124809310405058 94790325855915338) (.seq (.w4 64530112032346966 356844177696694206 281267927290905003 216532848549756942) (.w4 38105441659323458 314622235144031409 248578493998367562 237362353519926138)))))) (.seq (.seq (.seq (.seq (.w4 322080956981254166 366693671352476630 313496335325267886 372321495845110602) (.w4 119843685788615738 300550363231095754 135744432189547562 64811595606853662)) (.seq (.w4 65374562723629682 91418922305260358 103235085970245438 330384915421397882) (.w4 25125243060030806 64530112032346966 14991942045081534 108016505607883398))) (.seq (.seq (.w4 103805324534025522 330427328306292622 281549002645900549 191614341753545530) (.w4 330390864174850842 93942730994944046 101544075741300766 119566419973702346)) (.seq (.w4 103805324534022594 135602556513487398 62842954637050746 94790325607795994) (.seq (.w4 325220041237143486 15411616380159025 117314306635661862 103515109269513018) (.w4 106610595476737358 31316008973837338 108016505607884058 119700861042623178))))) (.seq (.seq (.seq (.w4 356282266881822606 93953700334348190 64671626886186806 263076418338883370) (.w4 350939980316214986 120966759754042582 103804770470930502 285910185486781054)) (.seq (.w4 105344765352807306 135751175316245190 108300269817111542 374435543083453038) (.w4 61160069407680414 159814665915931182 42011607262368462 44132277465448454))) (.seq (.seq (.w4 327007241535685534 93241212496319034 111675620391062898 103804770472629638) (.w4 64811595606853622 91410993760111218 103943360437094206 105345199180943342)) (.seq (.w4 374435697779739794 323911472246892446 359620750367722094 355440049813389314) (.seq (.w4 35396223501674530 157980869475896682 106329987891663866 94508210677032846) (.w4 114950735670 0 0 0))))))))
def a19 : List (Nat × Nat) := [(659,5172524540680515492524592597180554),(1911,332277880688512785773194343661718741050511109883658268),(112,34155733423786130577661969),(1191,1918038330422384192540192092703295052424912913),(618,64305582967706196458657687428728889401),(1175,234135372228144175233298551670045025738769),(1231,8884304528516100051610920358715446),(210,4884198070558934515296795623343763650601558073),(667,927854236603351178),(2493,20463309021269965387346169049236923588330165346320),(298,2497962527010919786967573184625187958110502928),(26,14543336322835719050822699321427156800657339090650350845077889137421970446032536858783478426622582528083467952145)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 104500756940660669 118292820440713734 93952158470841318 42010580602130190) (.w4 356851328590873866 111678416421159019 103804770538164618 64811595603052882)) (.seq (.w4 323347340960407486 135603437222694674 357871675608337774 115616592197396537) (.w4 356277065700812730 323910518559804294 93952141262655246 42010580618383122))) (.seq (.seq (.w4 3775618051804306 130675030810499677 362892006981837066 363174083026944002) (.w4 327006962362682734 86063871370007098 14425706485844570 98589778463098026)) (.seq (.w4 65516172075403062 65093079166814018 143626985682575294 113226524248968090) (.w4 356851328595593926 93952158470841318 92258913698025230 94933686150335854)))) (.seq (.seq (.seq (.w4 106608761303666034 97886533181965482 285910185486781170 93952141290841078) (.w4 374443536193883922 134903854433413022 315746146624415590 115334794784343022)) (.seq (.w4 90850517793967194 293229849190532362 90567457923868558 103943360436832054) (.w4 203157779308022682 42021030512372134 323910145103825874 93952141252693774))) (.seq (.seq (.w4 353046939873677074 354875201485347618 35254953460702846 76351395592735570) (.w4 67767813016853446 103937802815080534 107737319843629922 324192246855697674)) (.seq (.w4 96198456438623186 38774936013081894 55662555018107970 109426968501485766) (.seq (.w4 174590521610537362 81702576719076990 32302228146817806 65374562997046138) (.w4 76493812134644222 69315173727537782 105345199107278638 356277709939477638)))))) (.seq (.seq (.seq (.seq (.w4 105766995206670178 146440747609433838 157980594576231414 94509361933257222) (.w4 325323429619762998 93946416274279042 231028744588994462 190354945571098798)) (.seq (.w4 103515762352924738 81706493781546142 326028233772305258 65524727686565950) (.w4 97885012736542530 64390323735562366 64530112012945186 24561940958088074))) (.seq (.seq (.w4 356277709939475046 105344915667225434 45389869465675502 13865415310641962) (.w4 92256711550766166 90287919985789454 64953235072820214 94655889002137394)) (.seq (.w4 356842768742032358 79153105706050 362616330120140390 367677764243629926) (.w4 250163211282483890 75085518146964518 45391127891224462 112804487806389034)))) (.seq (.seq (.seq (.w4 88781060775938342 245516550771253237 103515762360128802 343613285948920990) (.w4 207238466397342950 13870410130983694 45397875289164586 90856749780764514)) (.seq (.w4 107737989858528090 356842807417440890 90003618876558214 90567457918355354) (.w4 76493129231435574 64670991230502694 143485041477879594 106330387319557018))) (.seq (.seq (.w4 135610454983517214 135744174710524546 21603962547145570 102951930764044174) (.w4 76211680038559718 75085518147099590 8762977826705390 28791680495845394)) (.seq (.w4 109144986718634182 115061712221963822 163753730712215526 115759721721956230) (.seq (.w4 326863239895786494 84241422074841870 90851965377385466 107315764509609122) (.w4 102528009761791042 97885111520798606 76492802814052878 96196034003405430))))))) (.seq (.seq (.seq (.seq (.seq (.w4 65374562723629162 285910176896583602 375141975130181614 106469192320887186) (.w4 323910145103825870 93952141252693774 245066920124288786 211263010964586)) (.seq (.w4 45391089467857270 219485113734103434 212903733172598 106469647308226562) (.w4 42855478140768819 80999421812870182 135604184545691010 64811595598860050))) (.seq (.seq (.w4 105766183211567778 633677505661183 71045207629814 75088408764943398) (.w4 116183793928045026 99578097426696914 75649881214617854 103513498646547710)) (.seq (.w4 111115315823582006 66500853439472770 102248558018105410 157980710554766470) (.w4 356850774530001554 97885300499352454 64811595599383166 90286287889964990)))) (.seq (.seq (.seq (.w4 92263351532850098 323347267988169718 349207249971382894 174728815273253638) (.w4 245105402049268346 356850774542453790 45391084941544370 149400271299117450)) (.seq (.w4 354880642919769982 106471125056169870 80548094781228298 35396554317826246) (.w4 89159911377938498 89195422266886230 80016913710123253 67914722505466298))) (.seq (.seq (.w4 101129929316829366 291787084866850574 35396554317826246 356842987891927106) (.w4 95773997636323838 91696883992823914 89160293456873254 90848812851071786)) (.seq (.w4 143625856102114302 179935449704630958 77197757296610014 104500340628327042) (.seq (.w4 135751175332373494 69316080002469870 65515768348215086 64952912911992642) (.w4 89195551049844530 229617771485141321 362646708345709326 184298831456704917)))))) (.seq (.seq (.seq (.seq (.w4 105627894010024862 362617618528275066 100559656388077414 356850774519260290) (.w4 94508030540450694 285910185486780942 105344765352807306 323910145103825874)) (.seq (.w4 93952141252693774 13864027801849618 104079661323422183 35404659027814466) (.w4 101404081321746434 374435255640074126 105344765352807306 94650099421612606))) (.seq (.seq (.w4 77198654946354150 241023790462764298 316705376943277322 185285462738018458) (.w4 344034424850548030 217509790451304018 111817014976644554 103804787883445322)) (.seq (.w4 323910518559811986 93952141262655246 171665936647524114 32732545114247277) (.seq (.w4 102245787673756266 328836021520370474 144049228148573642 171639475438947306) (.w4 103804770414037478 103937399049882166 254526103578282502 203165991550780586))))) (.seq (.seq (.seq (.w4 102814226451998622 84234356849058890 135610454983508074 106331315249547906) (.w4 285910185486781150 226906737623901214 56939053795971366 149394031492269578)) (.seq (.w4 103800535864508418 135610454994914186 106472052737903538 75086535225607626) (.w4 154465048007052091 11331027870487162 280744671444767503 91834301424145165))) (.seq (.seq (.w4 103804637360491426 285910185486780982 135610454981675930 105343670359229898) (.w4 106471081900581862 228491575394871059 351915530766587994 54396776884015398)) (.seq (.w4 104500757198602242 323347594405684214 351950865389129490 112667993806413925) (.seq (.w4 351917248613649210 90849418441460522 107042316824153238 210060594925996518) (.w4 84234425774443214 179970810197775354 0 0))))))))
def a20 : List (Nat × Nat) := [(298,507615868744378250138405568570),(26,2821323332389593540110237447908173496818548752),(1808,2821323332389187857249798316471553999906414608),(548,12706227181844740479399071349301611491360270959864462109442064),(2576,808869985891293435639887482712010680860286002673223746957408421011485),(2524,212278022935761869136264441794570328754960843110261263983383404572),(718,7589380457020572628460984782175704253382785991885113712732833678432171350847254569101),(1994,5731528373819971191497580185143514077291995181),(2500,2086177462070373491397379594336172905531022136822680517407062860446098698268753720323734486777868),(1278,8472024952556677601835686332751215328476435746954662689611550481497740868163289846723422428613252083950080805643395788902241783587852516384727483945747590916350296230992412688)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 90567560973194233 70019007198594870 64248628470942254 65515768358701742) (.w4 64530112012945218 106472293088567230 323910145103825870 93952141252693774)) (.seq (.w4 3737310961667858 203165991550780586 354880641965074334 45388920282349962) (.w4 112804612432138306 254526103647751158 356279767210721386 64811595599383430))) (.seq (.seq (.w4 90286287889964990 323347594405684214 375141975122840174 106469192320887186) (.w4 55661679053537387 208087366703589358 109574750026793158 117173818249644882)) (.seq (.w4 169098413759466314 156720734625532058 95211249543617582 374997810186102854) (.w4 99856767820170506 103802846326885694 64953411112732570 64390353797973810)))) (.seq (.seq (.seq (.w4 65374562737915682 143626985682575294 105346148536617882 203158707024372710) (.w4 106478800179112358 24840916261994602 217204200295442318 309696105254683018)) (.seq (.w4 95211249561965526 217267876700039054 107323297955515465 103804787753946334) (.w4 64952912896526326 64530112032343858 323348517999026110 21603954060757614))) (.seq (.seq (.w4 95214345316181902 253823326676125538 64811595587594310 135744174710529982) (.w4 3740433679722918 356278233842125666 262134535069280327 112804694059191594)) (.seq (.w4 24559351333325814 64952440474249102 375138642368071474 3730825821497746) (.seq (.w4 359656517890123847 315755518276474902 633586394301870 28782124517757806) (.w4 117167302694340142 71426927576680354 103372675351387910 83952100420298734)))))) (.seq (.seq (.seq (.seq (.w4 104506310390253366 359235211470640782 323909479166969686 375005146057215758) (.w4 315748074951347154 103804770482849198 323347594628107146 356843537541171822)) (.seq (.w4 186267502554818543 116321224211111198 114218863569995138 156720064605129510) (.w4 119145259776414958 359235211495147418 70441932668340054 106479354065260558))) (.seq (.seq (.w4 285910185486780982 115338510209845766 356280591803949838 105353436891253638) (.w4 356844044308390886 205134795817920495 176557565286222174 138419535379898354)) (.seq (.w4 79738402254922391 71434177451460834 83952100167327494 96759821475841846) (.w4 65515729693247270 209736583667189570 252137843965624938 309414617622453626)))) (.seq (.seq (.seq (.w4 101687616997262602 324617504630710874 83249379094239254 359664158483096542) (.w4 91693035684038554 64390353801775734 65515613758883618 104501968251586370)) (.seq (.w4 100281660331461318 92396177926982166 107885393158801362 106479354065260558) (.w4 285910185486780982 115338510209845766 356280591803949838 105353436891253638))) (.seq (.seq (.w4 356844044308390886 19071752910579695 29486193897571050 114212021637022178) (.w4 84375257542626618 77063281857465210 103514782934305082 138419732983785454)) (.seq (.w4 197667952320253782 99864691976119494 356285900436344126 100278022473714566) (.seq (.w4 91692451556428342 64390353801775734 65374562718910242 90287481890873278) (.w4 374443536193883058 3732792623310750 135751175296460870 96796345904866294))))))) (.seq (.seq (.seq (.seq (.seq (.w4 359203885106010141 356280488780170670 47930294297274270 217511349473840238) (.w4 100276540931507658 374435255640074126 135610454994914186 135744174710524850)) (.seq (.w4 51167711735547146 35401394738760718 103804787883448350 83952289135143314) (.w4 64671626886186806 323910501549410090 93952141262655246 2471690530426642))) (.seq (.seq (.w4 263819055499120990 32582075239569430 113510700723670082 356279904763841506) (.w4 64811595581819782 135610454994919358 135744174710524850 356851328834803342)) (.seq (.w4 96803277898056874 111115762556933485 118572895494546190 96760311146810646) (.w4 103804770375247942 285910185486780314 93952141262654346 356851328834801426)))) (.seq (.seq (.seq (.w4 215544343576282282 25265456517292330 280425713179788446 219626195825368867) (.w4 44549447443618710 265360553666479294 91976769845659082 285910185486781054)) (.seq (.w4 135610454981675930 280422814988567246 374435302753110922 106338062673841030) (.w4 93952141252699166 19496713095974674 21892262406455362 212586158956534))) (.seq (.seq (.w4 54396703549751298 113506375813111158 178667545087249530 110417508284175858) (.w4 25263648523362082 83953079674142826 285910185486780982 323910084768631690)) (.seq (.w4 93952141262655246 374443536193883922 116002989706389406 94649205874173722) (.seq (.w4 228312695207175142 13018932927075054 166426652182773766 362047190952116842) (.w4 100557358578469722 111255787098934062 93241483302872194 107878929188720706)))))) (.seq (.seq (.seq (.seq (.w4 94508030288406414 285910185486780942 105344765352807306 325325594571647398) (.w4 94650099421612606 166461406935720934 53269468122911393 169386391298839082)) (.seq (.w4 142782526428746210 229620683561969546 47922392558010762 24560351873533522) (.w4 231164414864294195 230460439778234242 161778071562161058 13863392172115466))) (.seq (.seq (.w4 333064227884138803 259910128579972878 142642613491140173 20482068881051598) (.w4 143065311259067698 39765373699297706 217375929155125914 134897305856711470)) (.seq (.w4 156994083682031999 104781862641013554 10770534718183806 11330645610006098) (.seq (.w4 91975116420612098 105344765352807306 325317949307560934 24562830220659262) (.w4 64953114993691434 41905010478352178 117734543387205733 41872561766730554))))) (.seq (.seq (.seq (.w4 90851965357067378 105770633039646074 326865786767870994 166424650685032218) (.w4 356281772912083642 94508210647140862 69033715931220494 64390323733202886)) (.seq (.w4 80855999989614370 64670991231551302 143626985852045098 374443536193882630) (.w4 92263351532857246 323347267988169718 118679355714505326 94648428487452442))) (.seq (.seq (.w4 93952141496880078 80888985287986962 107878804809649473 75656236610456070) (.w4 108722980684239430 178112742661492750 77901105421420934 96196051183799026)) (.seq (.w4 64671626886711110 143626985852045098 323911472246885062 161920294068653838) (.seq (.w4 269167191727997182 42293412962698838 181772063315394566 115757578498287690) (.w4 86063871237622858 107315876252027482 178140788891520222 0))))))))
def a21 : List (Nat × Nat) := [(2213,2312126606370276538506857590440972058568464267757882062396872014783455050963556919875561332548775105933033518),(712,343037860085765763629601970974465735376927),(1531,326692342468179309731559954282019985547281),(1992,2676263669499324883032276040698293284772225041),(26,4158389196753946625142618738655290),(303,42041034333101789194435803203324346414),(1846,699654944322125615090513583064343866769439),(574,344399820848289533355688271019021474979856),(538,628878205885245296377714897870875452096528),(1265,19166226898866589095590608699951525207586205433461146757618893793343333119849150463723952187039779054363160600592)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 24559449799857093 103804787883445090 64953359585052662 105345199313454898) (.w4 323911472246885062 111223236653943406 75789983180463422 356850774545730882)) (.seq (.w4 90707297728145810 103943360436832054 135610454981677038 77233513663086) (.w4 216954889309719358 32582075338528054 106893440369230218 178669460672029282))) (.seq (.seq (.w4 95213732044540294 374435255640074126 94508030269917350 64671626886186806) (.w4 104501964089263914 323347340974426630 135603437222694674 54545275108362755)) (.seq (.w4 215218998937058 263822019228925954 44128472062564374 110693567214977950) (.w4 93241212496319034 107315876119123334 356850774518598878 98588799227464582)))) (.seq (.seq (.seq (.w4 103943360436832054 323347340974427034 135603437222694674 260016514813037059) (.w4 91833970762648362 21076102550981510 158400741125725449 352829437847942)) (.seq (.w4 230605081370496906 137153598170012054 54399976333839262 103804770392016210) (.w4 90567380595976594 103943360436832054 97041713088105370 93952158470841318))) (.seq (.seq (.w4 356843318466776846 287884603539358295 7781393077436470 130819496284325058) (.w4 178251964090879034 101263691688249206 356279754321896358 90567380601604998)) (.seq (.w4 90856272989850522 147565445006953582 8525508026898110 94508438301510490) (.seq (.w4 90291824066365238 135751175296453258 321131902343259126 147996882931096841) (.w4 137154504339293078 102246427513398182 83953079674145402 97041713088105086)))))) (.seq (.seq (.seq (.seq (.w4 193869306936101466 90856272996796406 323347276642586722 64811595606855442) (.w4 93946411979841470 13405888957458334 219769682214453266 158401669006530663)) (.seq (.w4 260013207671482758 289149441191250782 20343981496833122 22593080810083122) (.w4 13159674579983582 289149437093806090 91834301585495138 21043473714319862))) (.seq (.seq (.w4 184999430601115146 147566488803672458 173745439558273838 86063871396746942) (.w4 121529593776769626 71708918187232270 64811595606854198 285910202667174574)) (.seq (.w4 104501968251587466 323347340974426630 135603437222694674 80859122679220738) (.seq (.w4 374443536043802730 49614990968203166 21752628661789278 132796687892579922) (.w4 100563487405054358 38915653070299742 104641081323257946 218105066490666))))) (.seq (.seq (.seq (.w4 219346121098593878 42293103511802606 360367785714451094 94508391056870234) (.w4 285910185486780942 323910084768631690 135751175304187662 79027481083348398)) (.seq (.w4 356280106455206218 2749269847418782 56933307141662602 359901026925216362) (.w4 231866809711663242 216946922381705218 170507639832119626 100700905181351018))) (.seq (.seq (.w4 94937660227129914 112100181963245966 374435255640067038 64811595606853970) (.w4 285910202667174574 104501968251587466 135751175296453554 51162215305651190)) (.seq (.w4 93241902902126478 263392771585545714 178114366170796130 64953157703903118) (.seq (.w4 323347551595988786 135610454981676818 356851328834800238 178140943347942570) (.w4 71287083411377189 219764742750536082 356277701290955306 56763468158536790))))))) (.seq (.seq (.seq (.seq (.seq (.w4 134762224770680114 221036688897543934 289152305914513038 51161313563312682) (.w4 59604063683412666 247244570775555015 109434201213047421 71287083604838302)) (.seq (.w4 289152563708494746 111123119996475798 32445713293485982 354312238353157350) (.w4 276338490041764902 206396549746330494 362894850092370602 21745129560019446))) (.seq (.seq (.w4 103793938470469874 100699234236958710 173884398910514482 74802724624468618) (.w4 92396963665741654 278734111363763286 103945507944598518 323347336930069802)) (.seq (.w4 91975137737510674 93247311321827126 135610455229926702 32443535825668718) (.w4 164175891651569654 336855610119097382 130680365229874446 58908803184924810)))) (.seq (.seq (.seq (.w4 101271697444897430 74804794768427570 115196707513240662 94930393240249650) (.w4 118574956828887642 80859122441587990 91974137022719886 64811595606854162)) (.seq (.w4 90286287889964990 323347594405684214 375141975122840174 3730825821497746) (.w4 359937924118382843 231873063184039938 32582075257526294 113508243977602478))) (.seq (.seq (.w4 110418539124165754 93246946277662450 107034328170698118 356279419503316102) (.w4 98589378766113670 65516172075403062 65093079166814018 104501968251592638)) (.seq (.w4 105346148536617478 375139917794583526 3730825821497746 159952199437682939) (.seq (.w4 25265456517292330 262974264571954334 306318511978414798 327007018329640070) (.w4 113648367517895306 3732011049099406 64953359597250446 65374562735949618)))))) (.seq (.seq (.seq (.seq (.w4 285910194076977702 104501968251587466 105346148536617478 375139917794583526) (.w4 94119477717707154 204813700731835365 204884068427303562 118574956832433945)) (.seq (.w4 64953359591741118 135610455163864882 94335554095227878 93241483076372790) (.w4 97041313660209874 204847011447377218 94086264461657862 94508030282892458))) (.seq (.seq (.w4 104506310390253366 105346148536617478 375139917794583526 359480013085419922) (.w4 31595989198511418 276029433879399378 359384015067747098 240978510709719194)) (.seq (.w4 297596942019657730 361495205195514266 310125799474404190 108301184532293494) (.seq (.w4 263252880161578178 120973799144229506 356278015111005450 64953114778602374) (.w4 104500757203453746 105346148536617478 113227451965318118 276032247382878610))))) (.seq (.seq (.seq (.w4 364721203549640706 34551485280100854 336546536689435174 114604836199927422) (.w4 356280080677677166 158404635876894622 21745129564869134 305904044481773570)) (.seq (.w4 120964840001178678 105486920171195198 19360142847710518 335029119439274966) (.w4 356280256833462002 94508030255500166 64811595586538002 90286287889964990))) (.seq (.seq (.w4 374435543166684082 323910286623188894 135744174710525710 120966759934893355) (.w4 364760081390707686 91835615980227081 114633504093178118 234260678274124902)) (.seq (.w4 103804770493736962 90567380590332414 113231325951757210 86628934462285950) (.seq (.w4 143624601939937966 143484878089687886 94508438301510490 90291824066365238) (.w4 355436222750984842 218205494 0 0))))))))
def a22 : List (Nat × Nat) := [(1314,699643477722535041450511816217792094642190),(1561,18777495628443267583727896989620453381),(594,40376770596673475938183881918576208329409881915420),(19,1739018589951920462717618824635715655312458150084888392374397914284048),(1756,1825570386424717208839316010401799),(1136,39879436301783232592654870313678659601),(1868,2676263669167017884089673923736190944987553809),(1273,10304097980428391736806922083852412),(1455,42539494831521133347751005655382163514),(298,61964827727585235612205114),(1870,174245675325570163170871258390597034303517),(2525,2497962527010919786967573184625196205454663739),(2173,341704095751009651441132716037),(2587,4460475745342353579457456143493580456221614127),(1866,2843624077588144445661376817851237561453207568),(2591,39881038839951301601943391534821802056),(1664,6626471908030264831362984529033804108428715659571995156069446179367641093)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 203166012894413993 135610455246317470 234296876322989030 1908741633676605) (.w4 111686280173126778 196543010163594822 114632992886035582 356280080657875646)) (.seq (.w4 90003593105968006 103936969535457106 100841865805892506 94228213412076842) (.w4 164180117848917798 65374562737916318 93241543282331634 121107505811497974))) (.seq (.seq (.w4 203166012715378550 374435719290627046 64811595606861726 76528876317515710) (.w4 149540215078717001 298720153245648170 50033914690087302 100838592962954322)) (.seq (.w4 2328006538789274 40321348663973398 297591753488662530 103796777532856834) (.w4 90286287889959550 173884398931348402 356288082208824618 86628934298307946)))) (.seq (.seq (.seq (.w4 93240563928337138 94931574398323394 42013771999939954 323355269575158182) (.w4 64390276490661650 94270359852746530 242281001684246181 59607289482518826)) (.seq (.w4 100838592962954322 162658320780820890 198932510675637905 162622169979625462) (.w4 100700763218451734 105486915951725106 90708118102805110 103943360436832054))) (.seq (.seq (.w4 93241800902511514 323348517999020738 121112625299656466 355443657278688402) (.w4 93945905061243302 42021013316118930 175719492410444407 94227276937232934)) (.seq (.w4 94930393225300786 356287798824208986 76775068066581118 90291824066365238) (.seq (.w4 323347594405684214 375141975122840174 374435719203326838 216391693706700702) (.w4 190215539532693506 286341829734898498 231447208472152922 103372108259723826)))))) (.seq (.seq (.seq (.seq (.w4 45953858806160346 328840943441085406 364731128975657602 97886091021323630) (.w4 90566732065737270 285910185486780550 323910084768631690 135751175304187662)) (.seq (.w4 90849302276541302 93953163715480582 116742599404067939 82402012116093286) (.w4 24147592587578422 103233037294046050 118995829511356966 183877090214651806))) (.seq (.seq (.w4 194007561955640018 258745887386043254 38921309463977294 82412075141366378) (.w4 250873908199229518 105486920210254654 19360142847710518 103515951094762762)) (.seq (.w4 278740820049595330 94930393142594282 63124459459250778 90853850876543878) (.w4 71708918187232262 90707469554092598 64811595606853766 90286287889964990)))) (.seq (.seq (.seq (.w4 323347594405684214 375141975122840174 118997001744747382 355435780611451282) (.w4 288305140880415843 92256312158657498 103804787664299038 70723394750851474)) (.seq (.w4 323353104782788406 323910084768632594 94335077314924302 180074207072296906) (.w4 96900760847977686 359799084886592138 106616449331172610 356280407183533942))) (.seq (.seq (.w4 90707353589975942 64811595606853766 90286287889964990 323347594405684214) (.w4 375141975122840174 42013290964920722 91834056678868847 146440752039009594)) (.seq (.w4 119278313776548414 91975116510404750 64811595599382490 90286287889964990) (.seq (.w4 375138642228093942 42013290964920722 30052292055830595 61297324616388962) (.w4 21744098729329770 223286903665917958 131241747431499002 323910518559805054))))))) (.seq (.seq (.seq (.seq (.seq (.w4 135751175304187662 356107844982868946 230501645778882238 101683267173813269) (.w4 241022413026002027 140919654069114550 12878689419334198 106478739891355650)) (.seq (.w4 110806418583782366 18651129574397698 356281313444174570 18940082176330862) (.w4 60834358141453394 125612071708459774 126175013160947222 126737945935023614))) (.seq (.seq (.w4 127160141220744686 127441607607782882 127582336517344730 128009492479020494) (.w4 128426744257383882 128708206349454786 128989672736492982 129415737787616682)) (.seq (.w4 186973500759674278 198936397716721210 124483547669269910 61294936536845714) (.w4 139970443703815794 215373412634242 229338688982819794 129975011146272374)))) (.seq (.seq (.seq (.w4 284646142315007690 103797799971652202 285910185486781150 104501968251587466) (.w4 135751175304186374 92257201073097682 93952158676749422 121671280386051854)) (.seq (.w4 211687256461170 135182470210066226 287885647189970562 139119009403438790) (.w4 76922892292004822 24845164005886354 108863821033186442 101683267017967506))) (.seq (.seq (.w4 94367606443943782 95211301083613994 111960050305016962 68471534801069254) (.w4 64811595599383166 79589010377476770 64670991231551302 90287477765375786)) (.seq (.w4 103235090505730994 263250857128037330 103938773653064602 356287841757760110) (.seq (.w4 223319206322800427 13164854393110873 233838594635401118 101683267111161730) (.w4 56934557000472982 106893436069807186 53416535234022410 44409676270211954)))))) (.seq (.seq (.seq (.seq (.w4 57213798368608266 261149235240961622 9644553386532322 287885647189970562) (.w4 139681959379535558 326866126072781002 95211503126383226 108582247278250558)) (.seq (.w4 94508210647140138 90291824066365238 106472052737903538 104505618882429918) (.w4 93945445436826614 64574195825052550 137433471111859421 64811595599520798))) (.seq (.seq (.w4 90287241577045950 208190124885222390 110661665288159490 139719896890679026) (.w4 132373368242248345 42717363845566074 110268180937609115 89439350377086994)) (.seq (.w4 16961906112135774 102812238089749186 166003460459268198 201609585344054222) (.seq (.w4 58907424436458950 190206717683630954 121537522412096298 319828332696373090) (.w4 139682921425731842 103804770456380614 90708075129014782 103936595862948514))))) (.seq (.seq (.seq (.w4 42021567383931802 95211790743177070 94508438545960858 90291824066365238) (.w4 93952141290841078 352198877233647378 137432126752361490 203158707024372710)) (.seq (.w4 42021030512372134 23683277661472622 143202273471168526 134903593687784710) (.w4 106469295361820106 144469833231469406 121536749097650810 64953235032184118))) (.seq (.seq (.w4 90286288059434802 323347594405684214 94930752732761874 250868780222319226) (.w4 19360142802093514 137433281990558678 70723472065767310 285910185486780550)) (.seq (.w4 323910084768631690 93952141262655246 356851328834801426 137467384047143798) (.seq (.w4 333061414438634089 131277034885680786 112666683819625621 86205145493472954) (.w4 163748585403255678 65691226598607990 0 0))))))))
def a23 : List (Nat × Nat) := [(1155,25912930416400724414680675842617224347828562498981545784778756),(475,61964827727585235612598336),(1040,321260619897715239673728496409992770355216),(1637,4192877678701845088159285779116722006578479108),(282,299334263045434466928523437871866885760781971840294940),(1453,3163238424740372687140222072393189128641198652601290424324),(2521,754964080852239943254566486620562538934332099684126340488761887031300),(1586,57827178407246049823842377801329254405),(992,628878205885245296376386817895648635240476),(2272,1260136398395951854123313766748426193600749573),(998,187093769013604845162155149712953202450249262530150431),(322,1471291511804486804791261725739545398821699593384772321311),(370,39216424842058842817013324805284266056),(976,321260619897665717840178797746646988087312),(932,4198966385084112794775874015690757),(466,704342726726439081822550545992621563217505817825679495822711925773348754424431358040153825657906296801615180336080665337710042660876)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 68190639617541961 154321759109316618 289152095601498614 47928891065701982) (.w4 68471534813119082 64248628470942430 135751175304186778 135610454983517214)) (.seq (.w4 131240098146494190 113514819643310978 285910185486780942 93953163466443286) (.w4 4714758546237326 287884603488796934 71599254077582 102254523496466610))) (.seq (.seq (.w4 144471444962478714 250867375553186722 325317519990656066 107034323869967558) (.w4 91975116314971970 76775063775152766 103943360436832054 135610454981675930)) (.seq (.w4 135744174710524850 356851328834803342 146474583301884790 151788918119670541) (.w4 356850774679817326 64952440726293382 104500757203453746 323347594405684214)))) (.seq (.seq (.seq (.w4 110101537225247342 116889839274492306 103372645434591210 229338675998955478) (.w4 161786682839074158 3167257111106618 336717535483723778 250865322497344038)) (.seq (.w4 191054677441710910 315748264089036082 138418783789714750 136308430160071298) (.w4 103804770508147638 70723472054749174 285910185486780946 135610454981675914))) (.seq (.seq (.w4 135744174710524850 103241837946939814 287847818108273834 58062866345164802) (.w4 31739548571075550 194428842578445279 44130963081861930 90715419580629386)) (.seq (.w4 106335897738872630 105343073086014342 323910518589432806 103796764649525006) (.seq (.w4 287848896414558110 358254743590207490 356843163765507302 358293333719845838) (.w4 150529612371008397 38915653019182914 90399444104842190 195135008082700406)))))) (.seq (.seq (.seq (.seq (.w4 356280080678325222 77900946532935582 91833854792632846 135751175296322114) (.w4 64953157734435334 323910175131895602 54225073522282254 135041732557348126)) (.seq (.w4 195139148499199834 101412151465412066 108448072685266886 86626804011174746) (.w4 93241483081093966 75792684530863082 64953359585053310 65374562737915698))) (.seq (.seq (.w4 90287481927704510 66922236963130318 375137057395246046 135751175304194450) (.w4 103938773653064602 356287841757760110 336573997848499247 243968438541557914)) (.seq (.w4 19360980480501762 103937802711663574 105346148536617882 31739548598346726) (.w4 194436357765039534 44124400500415274 250868835833938314 64953119048272438)))) (.seq (.seq (.seq (.w4 103233703196428082 34834089618115534 104501727900928946 103797069621699574) (.w4 356851328572925954 84657105025738638 95917080220343338 6966744151427954)) (.seq (.w4 105905340103722282 114877356150030738 81286944170379622 34274588601027802) (.w4 142924384782322558 169099423019243886 163610459119881378 21745602008777074))) (.seq (.seq (.w4 225391089748738290 131101009943143674 51159045616111238 93243892566132814) (.w4 116048283412400882 64811595578806490 323347594311835582 103797069592727314)) (.seq (.w4 375137057321199618 323918219671185810 353993200709865230 166567977973383570) (.seq (.w4 214698167392865442 356850774622278038 354064436002097986 353891696599700185) (.w4 19774538653699974 187537679093278542 16537318490441374 1337102782365938))))))) (.seq (.seq (.seq (.seq (.seq (.w4 51159045631322014 8057426387478414 8657097154691414 59327437674322162) (.w4 133212093753005570 224976861752004302 100421358446379410 102528018391960738)) (.seq (.w4 356278513091159966 154424603173128270 217370663525221902 12884101206710590) (.w4 52996449843085874 100700904887353346 173886997593131838 74806607291157082))) (.seq (.seq (.w4 91974038225617290 31739548563737214 105343073108952494 323910497084967834) (.w4 64811595599515406 136589905136525246 181766686145187670 42012182667405314)) (.seq (.w4 356287842009819558 136625059404391398 24842535439633381 356843176969309026) (.w4 245236750697269407 333064051753035658 216946922051667122 108448072494811294)))) (.seq (.seq (.seq (.w4 86629754653711322 108722984753894222 138138069049872170 360360651942989614) (.w4 91974326001271774 98589378765195902 65516236499912502 143485041477879618)) (.seq (.w4 135610454994915314 135744174710524850 103241837946939814 51159359094459342) (.w4 143659833827463234 287885831730046929 177821818782033146 58059864080713374))) (.seq (.seq (.w4 356850774533810238 64811595599514502 90286287889964990 323347594405684214) (.w4 286297008560999022 113654028207590234 110416215435052658 70723472054757278)) (.seq (.w4 64811595586538002 90287241577045950 103233814725600246 269203845082154215) (.seq (.w4 183175907907013657 23152092101020798 112381979071808358 164595419756694398) (.w4 60167086644469218 22306911232393410 101263696060154486 134762546757043798)))))) (.seq (.seq (.seq (.seq (.w4 39618893735595774 191061364633699178 243968442593252174 227364880624195618) (.w4 313780851310404086 112379633941555262 151789596830535514 92404269372344398)) (.seq (.w4 293229823395562726 106328141015224306 68471955955060802 98589494749104118) (.w4 103943360436832054 105346148536617882 375139917794583526 66921958093040018))) (.seq (.seq (.w4 100848948300124227 171918376606205086 44263402700608370 132373771838358122) (.w4 104500757033848594 192147103479702518 15556043082631978 162770887694289738)) (.seq (.w4 5983003312985630 113367416310795058 242420927348509723 211121301292638) (.seq (.w4 238761219912566294 109001186924109814 259037322485109526 325317519772551534) (.w4 64953338092522650 41588699021903666 323910518596766786 105346891361095438))))) (.seq (.seq (.seq (.w4 374436230352806886 110454634208234374 333061049366413929 199184514768506638) (.w4 189509661773208862 106328141015226390 41592809312422978 103804770508145358)) (.seq (.w4 105346148536617882 203158707024372710 42021030512372134 94656708137289582) (.w4 223283442025827442 323910518764152718 146439287279912106 66931565951265190))) (.seq (.seq (.w4 333055268381589826 110447886609091182 107878603036757005 24563323948149183) (.w4 105485636064316734 375982972851128150 64952440709385282 93952141430818610)) (.seq (.w4 63263414462779154 356851328834801730 352198877205596014 102388835749268498) (.seq (.w4 52146359858831306 64811595586538002 323348517999026110 42013290758998638) (.w4 139017923095365366 0 0 0))))))))
def a24 : List (Nat × Nat) := [(247,1427420576919693327542594285276485343760457759),(2512,212282542449009850694561264873868834985010654525418628427351818244),(1912,62480571870415791897359217388711116830),(1020,2676263667172851354523854286394523924673306641),(1221,11249835369535693420546996734234112076689401055800555548581893),(1346,4198966395360904814884386576375813),(1040,61964827727585235612729408),(2671,64306171157575634860073093255823622160),(784,4158389196753946625107427923722245),(987,21559435249268142576038549776829240656640052813840)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 356851328614869413 191054848202344302 91976190008561502 285910185486781054) (.w4 93952141290841078 146439287279914770 66931565951265190 68609957319970671)) (.seq (.w4 71287104985437822 103372645245329062 229338675998955478 189089755580007790) (.w4 3167944299841034 19353687737565186 115900961668269014 177824889684298370))) (.seq (.seq (.w4 375990446094223190 250874470873238338 356280321302793022 90707469532859270) (.w4 65234615494313782 104500757203453754 105346148536617478 103235090292089830)) (.seq (.w4 63263414462514346 356851328834801730 94656708066772846 323353328166571162) (.w4 9645170748788498 198941521500766770 71599562498038 25262819672129706)))) (.seq (.seq (.seq (.w4 63270449645947698 66925144665294582 356850774784017578 104500757285899142) (.w4 323347594405684214 159783683090877038 42152361687457442 207095229147974710)) (.seq (.w4 162907141032968530 259175809400505006 120262273397893006 111677462667007630) (.w4 90285871326235578 212728241997024138 118999484306885138 64952582212364710))) (.seq (.seq (.w4 356851328751699762 135751175304191990 135603437222693786 161637020636847131) (.w4 14853515275993418 152210082692272686 116742521941723542 106611621997644138)) (.seq (.w4 30762190037523482 31606975893536770 101263691643814874 91833970776018022) (.seq (.w4 74245517060675418 92256312067032926 108303435421393950 356280583278366062) (.w4 97885670131436422 73115893391362614 64390323708167990 104500757203453730)))))) (.seq (.seq (.seq (.seq (.w4 135751175304186374 93382422675003022 135603437222701478 109424309983022427) (.w4 117028218826328246 103513494375696394 99575387554128370 103372670914857682)) (.seq (.w4 350653806748699582 90848073879590814 94649248826199126 356286879913806398) (.w4 97885670131436422 64952582195972662 203157319928710962 130959903051163550))) (.seq (.seq (.w4 346149434043338418 104500757238320050 130545468779471862 55522289959633218) (.w4 93952437517354578 119241532573814542 194608075701032346 118441336049437949)) (.seq (.w4 97464050115875046 180923317744370086 97894349962285350 74242416078689934) (.w4 93382512622504766 105627082372352958 90426905119232326 92256187525040770)))) (.seq (.seq (.seq (.w4 323350871446717114 55531811950366482 118713985138628442 107737319799203122) (.w4 91974180056934090 375144500497549110 135603437222693382 166530861950117790)) (.seq (.w4 8663741465034786 14855765743566890 152211667556699174 117029477392912106) (.w4 35121350039772058 287887098947505794 39618893664552646 55524166824165578))) (.seq (.seq (.w4 111115345973544694 101264219975915354 93382512839952946 100560107408133050) (.w4 90567741383182858 66367950039747134 212728229102684694 90709454042106870)) (.seq (.w4 91974180056934090 375144500497549110 135603437222693382 118159994296018846) (.seq (.w4 73115932142937802 90291824066365238 203157431457883126 208189536697788318) (.w4 34699707772011394 259459784057068751 4858821362909734 106892894869067678))))))) (.seq (.seq (.seq (.seq (.seq (.w4 11330718584608542 333062144583073798 130397266666655414 103937403589175182) (.w4 101546240645467058 92256226177390426 91975137737516062 93388048810182454)) (.seq (.w4 130432605621789686 34701040148619049 105626553787679270 31600314306333902) (.w4 107878680080619422 90567741627377550 323347267958671890 91834301576711954))) (.seq (.seq (.w4 104500340628326974 285910185486780982 93952158693788254 86345959275466510) (.w4 7955200855180082 139824122950650130 187119314928209090 54402815456121026)) (.seq (.w4 97885669790646594 109142375670416258 4682853641030730 287884603521961602) (.w4 71599254077582 113789323987323934 102528009761785746 105344099867895694)))) (.seq (.seq (.seq (.w4 91834301576710982 93382130382218270 212726979306131066 103937403401735098) (.w4 94648733404564266 90567741421462502 90291824066365238 135603437222693438)) (.seq (.w4 21748831939626899 166285330373317067 1900108832249366 31600455956104314) (.w4 110736109184945226 78467469949864981 30613777569219298 110833926874928734))) (.seq (.seq (.w4 111818973380676306 46658847744792738 363036923525667146 38915575588134810) (.w4 70409554297450 34700701025378090 100559016444625446 212729461819640762)) (.seq (.w4 356279724234704958 97885012749395870 105345181951789582 323347267958016838) (.seq (.w4 91834301576711954 104500340628326974 285910185486780982 135603437222693470) (.w4 7918574394478202 106752488058193090 81701421589795374 31038257721972482)))))) (.seq (.seq (.seq (.seq (.w4 230602641850171402 254810391827259418 356277211661665802 8552441771141022) (.w4 130674833104245365 1900108832249366 34410574712243322 166003138203159538)) (.seq (.w4 356280080678322790 86486311281174430 28642460539454147 81844959170602754) (.w4 197387606682048258 331791912332235910 101683288481532890 217377032961724706))) (.seq (.seq (.w4 31033374429616446 139967729501929482 54402815556915078 102387753286698322) (.w4 144188436690837450 374151577109729286 356280471560981470 97885300499352454)) (.seq (.w4 91411341659540094 105345181927933758 103234046859875982 210336319144135298) (.w4 325317519769930558 64953157734435334 323910179426862898 118153100887788142)))) (.seq (.seq (.seq (.w4 334993927806586202 107878929188718430 152034965088314358 78461164897370738) (.w4 81557711809347914 110277664057786554 117733658692094826 197385257375171530)) (.seq (.w4 25685530130061578 100557526165028866 350648416541672638 90848073879590814) (.w4 107881214127967346 90004791673956238 98588841912896014 105343970746501794))) (.seq (.seq (.w4 323347267958016838 91834301576711954 104500340628326974 285910185486780982) (.w4 135603437222693470 375139445370719866 103232861223947127 130960236994071898)) (.seq (.w4 19353318086221930 115901030469141178 74245517262529862 108582612335527774) (.seq (.w4 90716201466399606 103943360436832054 375138625048355814 120264322088117238) (.w4 303227896327015710 106610561027842475 117906428008271858 0))))))))
def a25 : List (Nat × Nat) := [(2083,34397932780127220179718690754756345886),(2665,7564065884714994581568),(1382,563549474745301591173482393940502138798096),(1479,57827178407246049823842377801195012101),(1843,21103786585558323672729688760859836430),(926,2821323332389187859725678247405329707253760005),(1138,702371385268367775658515052898983820230660),(286,384633435259026084318811031147749883356048053384724496),(766,34397932780137496824002710493582589968),(839,507615868744288170448270131216),(2154,72544220078890298227818526),(837,6626374165881106824523909056298255438026175000455662923564975492574724113)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 103804770481540385 303222524383923082 374436230566447942 210334931893954462) (.w4 135603437222700062 285910185486780982 28786924995717542 237496210361618394)) (.seq (.w4 207238444944271106 117446484324191478 166003365965138022 77900946531746494) (.seq (.w4 102390927364262622 76782962420812186 130675696413901310 31601370784145398) (.w4 91834301712629834 94367606322956862 94508301123129346 111678364636482054)))) (.seq (.seq (.w4 325321123510691742 285910185486780982 104501727900928946 27553501634044918) (.seq (.w4 22310957091592785 2604607922183202 133212900167483822 27519665920088098) (.w4 345305232328171510 111676161232535982 103937803020602678 101263799195866766))) (.seq (.w4 91975137739344434 144188436690831966 303222524380522890 356851328834800454) (.seq (.w4 64811595603053490 135610454981681086 325318847130438274 351316920710662766) (.w4 160654340584048810 149111843525692438 242426403432897802 5982530864219730))))) (.seq (.seq (.seq (.w4 111826807231548210 57357923517835166 211121301297526 238761219912566294) (.w4 5981345448009718 97470685840346218 92256410850495354 94375148293791690)) (.seq (.w4 90285982948593666 104080619012819586 117868417538140554 118153504592041614) (.seq (.w4 135751175300653482 103805324519345050 325321123494307726 91976086928696310) (.w4 375144500497549110 28642460542608459 207238449230849794 25404957144847930)))) (.seq (.seq (.w4 110972559716193770 108861394308900054 351850293563274 227791207762559418) (.seq (.w4 217377033176291646 54399873460670994 90002287411922258 65234615502047966) (.w4 91834301515237178 102254523488078398 105346410315851466 76775188347423358))) (.seq (.w4 100849828674081558 111259184439952078 101551351465447410 103937824290055142) (.seq (.w4 356850774531320210 93952158647392090 64811595600695054 31605541546696638) (.w4 351353521341368123 108863829606466018 159810830393480962 57357160307562078)))))) (.seq (.seq (.seq (.seq (.w4 225954705458267490 211125560348410 54537458268445202 48774325293088834) (.w4 111262959667052546 31596337216164630 97885669879392142 92259623499533194)) (.seq (.w4 102254523498043226 144188436681270986 303222524380522890 356851328834800454) (.seq (.w4 323910084759325618 135751175294226190 64952693868143646 203193346114389810) (.w4 112065857911196981 118997929522173330 98589778463102606 303222524383923082)))) (.seq (.seq (.w4 374436230566447942 323917257462589342 64953157763402350 98633243466598194) (.seq (.w4 24704495190740153 102397412999891810 29348965385145187 75649756614688794) (.w4 102389600277178114 170785110851291546 253397875728385334 114635329288342582))) (.seq (.w4 102532326253464034 245379798934030606 190206717688356854 373872700493726126) (.seq (.w4 103804770475773298 103936866458470910 91834301515238286 322503551688313754) (.w4 86485147306887842 144188436690837450 303222524380522890 105352900272261958))))) (.seq (.seq (.seq (.w4 85367339129965182 85645180583872742 103374440504174282 64811595606198994) (.w4 94655845872115646 106620095790785566 93946416274279154 30470445798688547)) (.seq (.w4 36241700905358826 264381176523850602 25264292672110666 85359926251685666) (.seq (.w4 97463693637126374 102390119905430486 101263502742462410 374157031706791938) (.w4 325325366675573378 91974935886636942 64952964435085950 90286288059434802)))) (.seq (.seq (.w4 135610454984559538 101551351465446194 93946416274287014 54362933627398546) (.seq (.w4 34701345354743810 197669339399523626 280422862360613918 91975116277745398) (.w4 285910185486780446 105344765352807306 119279159883795038 120965140736049870))) (.seq (.w4 101551351465446194 93946416274287014 111922758183496082 329402510423560178) (.seq (.w4 119276290657159874 356280557490474350 64811595600694150 323910518559809470) (.w4 375138874312429326 374434954786448358 62146662055782302 112823666)))))))
def a26 : List (Nat × Nat) := [(1277,14251068343713523215382549257852264751115605778443),(845,39881038839951299572747499130925416512),(2535,7564065884713652289600),(860,23204014854298572497315454267094945644385849958445)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 56 then (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x28045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f8480a0ff11ed63d847ad8d57163a2c4c5870afd150829f453c0a7714c8298c53108ef1112220c42786530b0014f029d851d08720ee00f98014 else (if page < 2 then 0x28845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a021403 else 0x29045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a221443)) else (if page < 5 then (if page < 4 then 0x2988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a429465288a5094a0293e5278a4e949c29365264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a421483 else 0x2a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6) else (if page < 6 then 0x2a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a849508 else 0x2b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa49548))) else (if page < 10 then (if page < 8 then 0x2b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac51589 else (if page < 9 then 0x2c18582cb0516082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a0af395e62bca5790af115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c9 else 0x2ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d)) else (if page < 12 then (if page < 11 then 0x2d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb291651 else 0x2da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb491691) else (if page < 13 then 0x2e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62da85b4cb6916d1 else 0x2ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b899712)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x2f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ede5db8bb6976c2ed65da8bb497682ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54ba99752 else (if page < 16 then 0x2fb45f64bec17d72fac5f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f445e84bd0179f2f3c5e74bce179b2f345e64bcc1795 else 0x30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db)) else (if page < 19 then (if page < 18 then 0x30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9835306860c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c else 0x313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e) else (if page < 20 then 0x31be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e else 0x3240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f931ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e0))) else (if page < 24 then (if page < 22 then 0x32c8658ccb1196132c0657ccae995c32b66568cac995832ae6558caa195332a46544ca8194f329c6534ca6194b32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64acc9519293250649cc9319253248648cc911921 else (if page < 23 then 0x3348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb31965 else 0x33ce6798cf299e433c66788cf099e033bc6774cee19db33b46764cec19d733ac6754cea19d333a46744ce819cf339c6734ce619cb33946724ce419c7338c6714ce219c333826700cdf99be337a66f0cdd99ba337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a5)) else (if page < 26 then (if page < 25 then 0x345468a0d131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0a9a1434266848d089a10341e6838d069a0c34166828d049a08340e6818d029a0434066808d009a0033fe67f8cfe99fc33f667e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b8cf699ec33d667a8cf499e8 else 0x34d869acd351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d347868ecd1d1a39347068d8d1a9a34346668c8d189a30345e68b8d161a2b) else (if page < 27 then 0x355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353c6a74d4e1a9b35346a64d4c1a97352c6a54d4a1a9335246a44d481a8f351c6a34d461a8b35146a24d441a87350c6a14d421a8335026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7134e069bcd371a6d else 0x35e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd35986b2cd651ac935906b1cd631ac535886b0cd611ac135806afcd5f1abc35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then 0x366a6cd0d999b3236626cc0d979b2d36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8b9b16362a6c50d899b1236226c40d879b0e36186c2cd851b0936106c1cd831b0536086c0cd811b0136006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af1 else (if page < 30 then 0x36ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46368a6d10da19b4236826d00d9f9b3e367a6cf0d9d9b3a36726ce0d9b9b36 else 0x376a6ed0dd99bb237626ec0dd79bae375a6eb0dd59baa37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b76)) else (if page < 33 then (if page < 32 then 0x37ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda37b26f60deb9bd637aa6f50de99bd237a26f40de79bce379a6f30de59bca37926f20de39bc6378a6f10de19bc237826f00ddf9bbe377a6ef0ddd9bba37726ee0ddb9bb6 else 0x386a70d0e199c32386270c0e179c2e385a70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a38327060e0b9c16382a7050e099c1238227040e079c0e381a7030e059c0a38127020e039c06380a7010e019c0238027000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf6) else (if page < 34 then 0x38ec71d4e3a1c7338e471c4e381c6f38dc71b4e361c6b38d471a4e341c6738cc7194e319c6238c27180e2f9c5e38ba7170e2d9c5a38b27160e2b9c5638aa7150e299c5238a27140e279c4e389a7130e259c4a38927120e239c46388a7110e219c4238827100e1f9c3e387a70f0e1d9c3a387270e0e1b9c36 else 0x396e72d8e5a9cb4396672c8e589cb0395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98392e7258e4a9c9439267248e489c90391e7238e469c8c39167224e441c87390c7214e421c8339047204e401c7f38fc71f4e3e1c7b38f471e4e3c1c77))) else (if page < 38 then (if page < 36 then 0x39f073dce7b1cf539e873cce791cf139e073bce771ced39d873ace751ce939d0739ce731ce539c8738ce711ce139c0737ce6f1cdd39b8736ce6d1cd939b0735ce6b1cd539a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc439867308e609cc0397e72f8e5e9cbc397672e8e5c9cb8 else (if page < 37 then 0x3a7474e4e9c1d373a6c74d4e9a1d333a6474c4e981d2f3a5c74b4e961d2b3a5474a4e941d273a4c7494e921d233a427480e8f9d1e3a3a7470e8d9d1a3a327460e8b9d163a2a7450e899d123a227440e879d0e3a1a7430e859d0a3a127420e839d063a08740ce811d013a0073fce7f1cfd39f873ece7d1cf9 else 0x3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d503a9e7538ea69d4c3a967528ea49d483a8e7518ea29d443a867508ea09d3f3a7c74f4e9e1d3b)) else (if page < 40 then (if page < 39 then 0x3b7c76f4ede1dbb3b7276e0edb9db63b6a76d0ed99db13b6076bced71dad3b5876aced51da93b50769ced31da53b48768ced11da13b40767cecf1d9d3b367668ecc9d983b2e7658eca9d943b267648ec89d903b1e7638ec69d8c3b167628ec49d883b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c else 0x3bfe77f8efe9dfc3bf677e8efc9df83bee77d8efa9df43be677c8ef89df03bde77b8ef69dec3bd677a8ef49de83bce7798ef29de33bc47784ef01ddf3bbc7774eee1ddb3bb47764eec1dd73bac7754eea1dd33ba47744ee81dcf3b9c7734ee61dcb3b947724ee41dc73b8c7714ee21dc33b847704ee01dbf) else (if page < 41 then 0x3c8078fcf1f1e3d3c7878ecf1d1e393c7078dcf1b1e353c6878ccf191e313c6078bcf171e2d3c5878acf151e293c50789cf131e253c48788cf111e213c40787cf0f1e1d3c38786cf0d1e193c30785cf0b1e153c267848f089e103c1e7838f069e0c3c167828f049e083c0e7818f029e043c067808f009e00 else 0x3d0079fcf3f1e7d3cf879ecf3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e653cc8798cf311e613cc0797cf2f1e5d3cb8796cf2d1e593cb0795cf2b1e553ca8794cf291e513ca0793cf271e4d3c98792cf251e493c90791cf231e453c88790cf211e41)))) else (if page < 49 then (if page < 45 then (if page < 43 then 0x3d827b00f5f9ebe3d787aecf5d1eb93d707adcf5b1eb53d687accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea53d487a8cf511ea13d407a7cf4f1e9d3d387a6cf4d1e993d307a5cf4b1e953d287a4cf491e913d207a3cf471e8d3d187a2cf451e893d107a1cf431e853d087a0cf411e81 else (if page < 44 then 0x3e027c00f7f9efe3dfa7bf0f7d9efa3df27be0f7b9ef63dea7bd0f799ef23de27bc0f779eee3dda7bb0f759eea3dd27ba0f739ee63dca7b90f719ee23dc27b80f6f9ede3dba7b70f6d9eda3db27b60f6b9ed63daa7b50f699ed23da27b40f679ece3d9a7b30f659eca3d927b20f639ec63d8a7b10f619ec2 else 0x3e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c9f383e6e7cd8f9a9f343e667cc8f989f303e5e7cb8f969f2c3e567ca8f949f283e4e7c98f929f243e467c88f909f203e3e7c78f8e9f1c3e367c68f8c9f183e2e7c58f8a9f143e267c48f889f0f3e1c7c34f859f0a3e127c20f839f063e0a7c10f819f02)) else (if page < 47 then (if page < 46 then 0x3f0a7e10fc19f823f027e00fbf9f7e3efa7df0fbd9f7a3ef27de0fbb9f763eea7dd0fb99f723ee27dc0fb79f6e3eda7db0fb59f6a3ed27da0fb31f653ec87d8cfb11f613ec07d7cfaf1f5d3eb87d68fac9f583eae7d58faa9f543ea67d48fa89f503e9e7d38fa69f4c3e967d28fa49f483e8e7d18fa29f44 else 0x3f8c7f14fe21fc33f847f04fe01fbf3f7c7ef4fde1fbb3f747ee4fdc1fb73f6c7ed4fda1fb33f647ec4fd81faf3f5c7eb4fd61fab3f547ea4fd41fa73f4c7e94fd21fa33f447e84fd01f9f3f3c7e74fce1f9b3f347e64fcc1f973f2c7e54fca1f933f247e44fc81f8f3f1c7e34fc61f8b3f147e24fc39f86) else (if page < 48 then 0x40128021003a006400a8011001a00240028000fff9ffe3ffa7ff0ffd9ffa3ff27fe0ffb9ff63fe87fccff91ff13fe07fbcff71fec3fd67fa8ff49fe83fce7f98ff29fe43fc67f88ff09fe03fbc7f74fee1fdb3fb47f64fec1fd73fac7f54fea1fd33fa47f44fe81fcf3f9c7f34fe61fcb3f947f24fe41fc7 else 0x40968129024a048408e8119022a04440868109020a040407e80f901ea03c407680e901ca038406e80d901a2033406480c5018202f405c80b5016202b405480a50142027404c8095012202340448085010201f403c807500e201b4034806500c2017402c805500a201340248045008200f401a8031005a00a))) else (if page < 52 then (if page < 50 then 0x411a8231045a08a41128221043a0864108820d0412081410081f903ea07c40f681e903ca07840ee81d903aa07440e681c9038a07040de81b9036a06c40d681a9034a06840ce8199032a06440c68189030a06040be817902ea05c40b6816902ca05840ae815902aa05440a68149028a050409e8139026a04c else (if page < 51 then 0x419e8339066a0cc41968329064a0c8418e8319062a0c441868309060a0c0417e82f905ea0bc417682e905ca0b8416c82d505a20b3416482c505820af415c82b505620ab415482a505420a7414c829505220a34144828104fa09e413a827104da09a4132826104ba096412a8251049a09241228241047a08e else 0x421e8439086a10c42168429084a108420e8419082a10442068409080a10041fe83f907ea0fc41f683e907ca0f841ee83d907aa0f441e683c9078a0f041de83b9076a0ec41d683a9074a0e841ce8399072a0e441c68389070a0e041be837906ea0dc41b6836906ca0d841ae835906aa0d441a68349068a0d0)) else (if page < 54 then (if page < 53 then 0x42b485650ac215742ac85550aa215342a485450a8214f429c85310a5a148428e85190a22143428485050a0213f427c84f509e213b427484e509c2137426a84d1099a132426284c1097a12d425884a1093a1264248848d090a120423e847908ea11c4236846908ca118422e845908aa11442268449088a110 else 0x433486650cc2197432c86550ca2193432486450c8218f431c86350c6218b431486250c42187430c86150c22183430486050c0217f42fc85f50be217b42f485e50bc217742ec85d50ba217342e485c50b8216f42dc85b50b6216b42d485a50b4216742cc85950b2216342c485850b0215f42bc85750ae215b) else (if page < 55 then 0x43b487650ec21d743ac87550ea21d343a487450e821cf439c87350e621cb439487250e421c7438c87150e221c3438487050e021bf437c86f50de21bb437486e50dc21b7436c86d50da21b3436486c50d821af435c86b50d621ab435486a50d421a7434c86950d221a3434486850d0219f433c86750ce219b else 0x4442888110f221d4438886d10d2219442e885910a221344248845108220f441c8835106220a44128821103a206440a880d1012201440087fd0fea1fc43f687e90fca1f843ee87d90faa1f443e687c90f8a1f043de87b90f6a1ec43d687a50f421e743cc87950f221e343c487850f021df43bc87750ee21db)))))) else (if page < 84 then (if page < 70 then (if page < 63 then (if page < 59 then (if page < 57 then 0x44d0899d133226544c8898d131226144c0897d12f225d44b8896d12d225944b0895d12b225544a8894d129225144a0893d127224c44968929124a248448e891512222434482890111fa23d447888ed11d2239447088dd11b2235446888cd1192231446088bd117222d445888ad1142227444c88951122223 else (if page < 58 then 0x45568aa9154a2a8454e8a99152a2a445468a89150a2a0453e8a7914ea29c45368a6914ca298452e8a5914aa29445268a49148a290451e8a35146228b45128a21143a286450a8a11141a28245028a0113fa27e44fa89f113da27a44f289e113b227544e889cd139227144e089bd137226d44d889ad1352269 else 0x45dc8bb517622eb45d48ba517422e745cc8b9517222e345c48b8517022df45bc8b7516e22db45b48b6516c22d745aa8b51169a2d245a28b41167a2ce459a8b31165a2ca45928b21163a2c6458a8b11161a2c245828b0115fa2bd45788aed15d22b945708add15b22b545668ac9158a2b0455e8ab9156a2ac)) else (if page < 61 then (if page < 60 then 0x46688cc9198a330465e8cb5196232b46548ca51942327464c8c95192232346448c8518fa31e463a8c7118da31a46328c6118b231446268c49188a310461e8c39186a30c46168c29184a308460e8c19182a30446068c09180a30045fe8bf917ea2fc45f68be917ca2f845ee8bd517a22f345e48bc517822ef else 0x46ea8dd11b9a37246e28dc11b7a36e46da8db11b5a36a46d28da11b3a36646ca8d8d1b1236146c08d7d1af235d46b88d6d1ad235946b08d5d1ab235546a88d4d1a9235146a08d3d1a7234d46988d2d1a5234946908d1d1a3234546888d0d1a1234146808cfd19f233d46788ced19d233946708cdd19b2335) else (if page < 62 then 0x47748ee51dc23b6476a8ed11d9a3b247628ec11d7a3ae475a8eb11d5a3aa47528ea11d3a3a6474a8e911d1a3a247428e811cfa39d47388e6d1cd239947308e5d1cb239447268e491c8a390471e8e391c6a38c47168e291c4a388470e8e191c2a38447068e091c0a38046fe8df91bea37c46f68de91bc2376 else 0x47f88fe91fca3f847ee8fd91faa3f447e68fc91f8a3f047de8fb91f6a3ec47d68fa91f4a3e847ce8f991f2a3e447c68f891f0a3e047be8f791eea3dc47b68f691eca3d847ae8f591eaa3d447a68f491e8a3d0479e8f391e6a3cc47968f291e4a3c8478e8f191e2a3c447848f051e023bf477c8ef51de23bb))) else (if page < 66 then (if page < 64 then 0x487c90f521e243b487490e521c2437486c90d521a2433486490c5218242f485c90b5216242b485490a52142427484c9095212242348449085210241f483c907520e241b4834906520c2417482c9051209a41248229041207a40e481a9031205a40a48129021203a406480a9011201a402480290011ffa3fe else (if page < 65 then 0x4902920123fa47e48fa91f123da47a48f291e123ba47648ea91d1239a47248e291c1237a46e48da91b1235a46a48d291a1233a46648ca9191231a46248c0917d22f245c48b6916922ca45848ae915922aa45448a49145228244f489c9135226244b489491252242447488c9115222244348849105220243f else 0x4988930d26124c1498092fd25f24bd497892ed25d24b9497092dd25b24b5496892cd25924b1496092bd25724ad495892ad25524a94950929d25324a549469285250249e493a927124da49a4932926124ba496492a9251249a49249229241247a48e491a9231245a48a49129221243a486490a9211241a482)) else (if page < 68 then (if page < 67 then 0x4a0e9419282a5044a069409280a50049fe93f927ea4fc49f693e927c24f749ec93d5279a4f249e293c1277a4ee49da93b1275a4ea49d293a1273a4e649ca9391271a4e249c2938126fa4de49ba937126da4da49b2936126b24d549a8934d26924d149a0933d26724cd4998932d26524c94990931d26324c5 else 0x4a9695292a425474a8c95152a225424a82950129fa53e4a7a94f129da53a4a7294e129ba5364a6a94d1299a5314a6094bd297252d4a5894ad29525294a50949d29325254a48948d29125214a40947d28f251d4a38946d28d25194a30945d28b25154a28944d28925114a20943d287250d4a169429284a508) else (if page < 69 then 0x4b4e96992d2a5a44b4696892d0a5a04b3c96752ce259b4b32965d2cb25944b2496452c7a5894b10961d2c2a5844b0696092c0a5804af695e12ba25734ae095bd2b6a56c4ad695a92b4a5684ace95952b225634ac4957d2af255d4ab8956d2ad25594ab0955d2ab25554aa8954d2a925514aa0953d2a6a54c else 0x4bfa97ed2fd25f94bf097d92faa5f44be697c92f8a5f04bde97b92f6a5ec4bd497a52f425e74bcc97952f225e34bc497852f025df4bbc97752ee25db4bb497652eba5d64baa974d2e925cf4b9c97352e625c94b90971d2e325c54b8497052e025be4b7a96f12dd25b94b6c96d12d925b14b5c96b52d625a9)))) else (if page < 77 then (if page < 73 then (if page < 71 then 0x4ca49945328264f4c9c9935326264b4c94992532426474c88990d31f263d4c7898ed31d26374c6c98d531a26334c6498c5318262f4c5a98b1315a62a4c5298a1313a6264c4a9891310a6204c3e987930ea6194c30985d30aa6144c229841307260b4c129821303a6064c0a9811301a6024c0298012ffa5fe else (if page < 72 then 0x4d329a6134ba6964d2a9a51349a6914d209a39346a68c4d169a29344a6884d0e9a1534226834d049a05340267f4cfc99f133d26794cf099dd33b26754ce899cd33926714ce099bd337266d4cd899ad33526694cd0999d33326654cc8998d33126614cc0997d32f265d4cb8996d32d26584cac995532a2653 else 0x4db89b6d36d26d94db09b5d36b26d54da89b4d36926d14da09b3d36726cd4d989b2d364a6c84d8c9b1536226c34d849b0536026bf4d7c9af535da6ba4d729ae135ba6b64d6a9ad1359a6b24d629ac1357a6ae4d5a9ab1355a6aa4d529aa1353a6a64d4a9a91351a6a24d429a8134fa69e4d3a9a7134da69a)) else (if page < 75 then (if page < 74 then 0x4e429c8138fa71e4e3a9c7138da71a4e329c6138ba7164e2a9c51389a7124e229c41387a70e4e1a9c29384a7084e0c9c1538227034e049c0538026ff4dfc9bf537da6fa4df29be137ba6f64dea9bd1379a6f24de09bbd37726ed4dd89bad37526e94dd09b9d37326e54dc89b8d37126e14dc09b7d36f26dd else 0x4ec49d853b0275f4ebc9d753ae275b4eb49d653ac27574eac9d553aa27534ea49d453a8274f4e9c9d353a6274b4e949d253a427474e8c9d153a227434e849d053a0273f4e7c9cf539e273b4e749ce539c27374e6c9cd539a27334e649cc5398272f4e5c9cb5396272a4e529ca1393a7264e4a9c91391a722) else (if page < 76 then 0x4f569ea93d4a7a74f4c9e953d227a34f449e853d0279f4f3c9e753ce279b4f349e653cc27974f2c9e553ca27914f209e3d3c7278c4f169e293c4a7884f0e9e193c2a7844f069e053c0277f4efc9df53bd27784eee9dd93ba27734ee49dc53b8276f4edc9db53b6276b4ed49da53b427674ecc9d953b22763 else 0x4fde9fb93f6a7ec4fd69fa93f4a7e84fce9f993f2a7e44fc69f893f0a7e04fbe9f793eda7da4fb29f613eba7d64faa9f513e9a7d24fa29f413e7a7ce4f9a9f313e5a7ca4f909f1d3e327c54f889f0d3e127c14f809efd3df27bd4f789eed3dd27b94f709edd3db27b54f689ec93d8a7b04f5e9eb93d6a7ac))) else (if page < 80 then (if page < 78 then 0x5062a0c1417a82d5058a0ad4152829504ea099412a8245046a089410a820503ea07940ea81c5036a06940ca818502ea05940aa8145026a049408a810501ea039406a80c5016a029404a808500ea019402a8045006a009400a8004ffe9ff93fea7fc4ff69fe93fca7f84fee9fd93faa7f44fe69fc93f8a7f0 else (if page < 79 then 0x50e8a1cd439287150e0a1bd437286d50d8a1ad435286950d0a19d433286550c8a18d431286150c0a17d42f285d50b8a16d42d285950b0a15d42b285550a8a14d429285150a0a13d426a84c5096a129424a847508ca11542228435084a105420283f507ca0f541e283b5074a0e541c2837506ca0d541a2833 else 0x5174a2e545c28b6516aa2d1459a8b25162a2c1457a8ae515aa2b1455a8aa5152a2a1453a8a6514aa291451a8a25142a28144fa89e513aa27144da89a5130a25d44b28955128a24d44928915120a23d447288d5118a229444a888510aa20d44128815100a1fd43f287d50f8a1ed43d287950f0a1dd43b2875)) else (if page < 82 then (if page < 81 then 0x51fca3f547e28fb51f4a3e547c28f751eca3d547a28f351e4a3c547828ef51dca3b547628eb51d4a3a547428e651caa391471a8e251c2a38146fa8de51baa36d46d28d951b0a35d46aa8d451a6a349468a8d0519ea339466a8cc5196a329464a8c8518ea319462a8c45186a309460a8bf517ca2f545e28bb else 0x5284a5054a0293f527ca4f549e293b5274a4e549c2937526aa4d1499a9325262a4c1497a92e525aa4b1495a92a5252a4a149329255248a48d490a920523ea47948ea91c5236a46548c2917522ca45548a29135224a445488290f521ca435486290b5214a4254842907520ca41548229035204a40548028ff) else (if page < 83 then 0x5320a63d4c7298d5318a62d4c529895310a61d4c329855308a60d4c0a97e52faa5f14bda97a52f2a5e14bba97652eaa5c94b8296f52dca5b54b6296b52d4a5a54b3a96652caa5914b1a96252c0a57d4af295d52b8a56d4ad295952aea54d4a9295152a0a53d4a7294d5298a5294a4a948528ea5194a2a943 else 0x53b0a75d4eb29d553a6a7494e829cf539ca7354e629cb5394a7254e429c6538aa7114e1a9c25382a6fd4df29bd5378a6ed4dd29b95370a6dd4db29b45362a6c14d729ad5358a6ad4d529a95350a69d4d329a55348a68d4d129a15340a67d4cf299d5338a66d4cd29995330a65d4cb29955328a64d4c92991))))) else (if page < 98 then (if page < 91 then (if page < 87 then (if page < 85 then 0x5442a88150faa1e543aa87150d2a195430a85d50aaa145426a849508aa10541ea839506aa0c5416a829504aa07540ca8155022a035402a8014ffa9fe53faa7f14fda9fa53f2a7e14fba9f653eaa7d14f929f153e0a7b94f6a9ec53d2a7a14f3a9e653caa7914f1a9e253c2a7814efa9de53baa7714eda9d9 else (if page < 86 then 0x54c8a98d5312a6154c0a97d52f2a5d54b8a96d52d2a5954b0a95d52b2a5454a6a9455282a4f549ca9355262a4b5494a9255242a47548ca9155222a435484a9055202a3f547ca8f551e2a3b5474a8e551c2a37546ca8d551a2a335464a8c55182a2f545ca8b1515aa2a5452a8a1513aa26544aa891511aa22 else 0x5560aab55562aab5554aaa55542aa7554caa955522aa35544aa855502a9f553caa7554e2a9a5532aa6154baa96552aaa51548aa90551eaa39546aa8c5516aa29544aa87550caa155422a835504aa0153faa7e54faa9ed53d2a7954f0a9dd53b2a7554e6a9c9538aa7054dea9b9536aa6c54d2a9a15332a65)) else (if page < 89 then (if page < 88 then 0x55ecabd1579aaf255e2abc1577aaee55daabb1575aaea55d2aba1573aae555c8ab8d5712ae055beab7556e2adb55b4ab6556c2ad755acab5556a2ad355a4ab455682acf559cab355662acb5594ab255642ac7558cab155622ac35584ab0555faabe557aaaf155daaba5572aae155b2ab55568aacd5592ab1 else 0x5676ace959cab38566eacd959aab345666acc9598ab30565eacb9596ab2c5656aca9594ab28564eac99592ab245646ac89590ab20563eac7958eab1c5636ac6958cab18562eac5958aab145626ac49588ab10561eac39586ab0c5616ac255842b07560cac155822b035604abfd57f2afd55f8abe957caaf8) else (if page < 90 then 0x5714ae255c42b87570cae0d5c12b815700adfd5bf2b7b56f4ade55bc2b7756eaadd15b9ab7256e2adc15b7ab6d56d8ada95b4ab6856cead995b2ab6456c6ad855b02b5f56bcad755ae2b5a56b2ad615abab5656aaad4d5a92b51569ead395a6ab4c5696ad255a42b455688ad0d5a12b415680acfd59f2b3c else 0x579aaf315e5abc95790af1d5e32bc45786af095e0abc0577eaef95deabbc5776aee95dcabb8576eaed95daabb45766aec95d8abb0575eaeb95d6abac5756aea95d4aba8574eae995d2aba45746ae855d02b9f573cae755ce2b9b5734ae655cc2b97572cae555ca2b935724ae455c82b8f571cae355c62b8b))) else (if page < 94 then (if page < 92 then 0x5824b0456082c0f581cb0356062c0b5814b0256042c07580cb0156022c035804b0055ff2bfd57f8afe95fcabf857ecafd55fa2bf357e4afc15f7abee57daafb15f5abea57d2afa15f3abe657caaf915f1abe257c2af815efabde57baaf715edabda57b2af615ebabd657aaaf515e9abd257a2af415e7abce else (if page < 93 then 0x58aab151629ac5258a2b141627ac4e589ab131625ac4a5892b121623ac46588ab111621ac425882b10161fac3e587ab0f161dac3a5872b0e161bac36586ab0d1619ac325862b0bd6172c2d5858b0ad6152c295850b09d6132c255848b08d6112c215840b07d60f2c1d5838b06560c2c17582cb05560a2c13 else 0x592ab251649ac925922b241647ac8e591ab231645ac8a5912b221643ac86590ab211641ac825902b20163fac7e58fab1f163dac7a58f2b1e163bac7658eab1d1639ac7258e2b1c1637ac6e58dab1b1635ac6a58d2b1a1633ac6658cab191631ac6258c2b18162fac5e58bab17162dac5a58b2b16162bac56)) else (if page < 96 then (if page < 95 then 0x59b0b35d66b2cd559a8b34d6692cd0599eb339666accc5996b329664acc8598eb319662acc45986b309660acc0597eb2f565e2cbb5974b2e565c2cb7596cb2d5659acb25962b2c1657acae595ab2b1655acaa5952b2a1653aca6594ab291651aca25942b28164fac9e593ab27164dac9a5932b26164bac96 else 0x5a30b45d68b2d155a28b44d6892d115a20b43d6872d0d5a18b42d6852d095a10b41d6832d055a08b40d6812d015a00b3fd67f2cfd59f8b3ed67d2cf959f0b3dd67b2cf559e8b3cd6792cf159e0b3bd6772ced59d8b3ad6752ce959d0b39d6732ce559c8b38d6712ce159c0b37d66f2cdd59b8b36d66d2cd9) else (if page < 97 then 0x5ab0b55d6ab2d555aa8b54d6a92d515aa0b53d6a72d4d5a98b52d6a52d495a90b51d6a32d455a88b50d6a12d415a80b4fd69f2d3d5a78b4ed69d2d395a70b4dd69b2d355a68b4cd6992d315a60b4bd6972d2d5a58b4ad6952d295a50b49d6932d255a48b48d6912d215a40b47d68f2d1d5a38b46d68d2d19 else 0x5b3eb6796cead9c5b36b6656cb2d955b28b64d6c92d915b20b63d6c62d8b5b14b6256c42d875b0cb60d6c12d815b00b5fd6bf2d7d5af8b5ed6bd2d795af0b5dd6bb2d755ae8b5cd6b92d715ae0b5bd6b72d6d5ad8b5ad6b52d695ad0b59d6b32d655ac8b58d6b12d615ac0b57d6af2d5d5ab8b56d6ad2d59)))) else (if page < 105 then (if page < 101 then (if page < 99 then 0x5bc4b7856f02ddf5bbcb7756ee2ddb5bb4b7656ec2dd75bacb7556ea2dd35ba4b7456e82dcf5b9cb7356e62dca5b92b7216e3adc65b8ab7116e1adc25b82b7016dfadbe5b7ab6f16ddadba5b72b6e16dbadb65b68b6cd6d92db15b60b6bd6d72dad5b58b6ad6d52da95b50b69d6d32da55b48b68d6d12da0 else (if page < 100 then 0x5c46b889710ae205c3eb87970eae1c5c36b86970cae185c2eb85970aae145c26b849708ae105c1eb839706ae0c5c16b8257042e075c0cb8157022e035c04b8057002dff5bfcb7f56fe2dfb5bf4b7e56fc2df75becb7d56fa2df35be4b7c56f82def5bdcb7b56f62deb5bd4b7a56f42de75bccb7956f22de3 else 0x5cd4b9a57342e675cccb9957322e635cc4b9857302e5f5cbcb97572e2e5b5cb4b96172bae565caab94d7292e515ca0b93d726ae4c5c96b929724ae485c8eb915721ae425c82b90171fae3e5c7ab8f171cae385c6eb8d971aae345c66b8c9718ae305c5eb8b9716ae2c5c56b8a9714ae285c4eb899712ae24)) else (if page < 103 then (if page < 102 then 0x5d60babd7572ead5d58baad7552ea95d50ba9d7532ea45d46ba89750aea05d3cba7574e2e9b5d34ba6574c2e975d2cba5574a2e935d24ba457482e8f5d1cba357462e8b5d14ba257442e875d0cba157422e835d04ba057402e7f5cfcb9ed73d2e795cf0b9dd73b2e755ce4b9c57382e6f5cdcb9b57362e6b else 0x5de4bbc57782eef5ddcbbb57762eeb5dd4bba57742ee65dcabb91771aee25dc2bb8176faede5dbabb7176daeda5db2bb6176baed65daabb51769aed25da2bb41767aece5d9abb31765aeca5d92bb21763aec65d8abb11761aec25d82bb0175faebe5d7abaf175d2eb95d70badd75b2eb55d68bacd7592eb1) else (if page < 104 then 0x5e96bd297a4af485e8ebd157a0af3f5e7cbcf179d2f385e6cbcd1799af315e60bcbd796af2b5e52bca1793af265e4abc91791af225e40bc7d78f2f1d5e38bc6d78d2f195e30bc5d78b2f155e28bc4d7892f105e1ebc39786af0c5e14bc217832f055e08bc09780af005dfebbf977eaefa5df2bbdd77a2ef3 else 0x5f1abe317c5af8a5f12be217c3af865f0abe117c1af825f02be017bfaf7e5efabdf17bd2f795ef0bddd7bb2f755ee8bdcd7b92f715ee0bdbd7b72f6d5ed8bdad7b52f695ed0bd9d7b32f655ec8bd8d7b12f615ec0bd7d7af2f5d5eb8bd6d7ad2f595eb0bd5d7ab2f555ea8bd4d7a92f515ea0bd397a6af4c))) else (if page < 109 then (if page < 107 then (if page < 106 then 0x5fa8bf4d7e7afce5f9abf2d7e52fc95f90bf1d7e32fc55f88bf0d7e0afc05f7ebef97deafbc5f76bee97dcafb85f6ebed97daafb45f66bec97d8afb05f5ebeb97d6afac5f56bea97d4afa85f4ebe997d2afa45f46be897d0afa05f3ebe797ceaf9b5f34be657cc2f975f2cbe557ca2f935f22be417c7af8e else 0x7086e109c20b93f6936e101a4a393d7278d279c1fb93b693ad285a50383d6c1ed245c1e34767076dcc9c1cb8386e62dcc1b97b44d68a4d449c1a33a2687ed14d90db21a6e58e0c5c18343b6cccea61bef38076fc6c229cec39e46ff2e9b18f2ba8a756edc4d8d8b46663c2eae5d56b6225fb6bf5d7eb2fd5) else (if page < 108 then 0x70f2dcf1cb535b870f0d6cdb9db87772c4d62dc3b357f70ead5bdaba395e70e2e575c38355c70dad581cadb86c70d4e1a5c34395a70cce195c31b86270c0e17dc2f395872aee559caab54270b2e161aa6b54070ace155a8fb52072a2d3fda81b50870a4d401c27b84e6a22dcd9a8b384d7098e125ca23844 else 0x7128e059c0437f46fe4e005cc637e47120e62dcc538927312dd39bb639886f90e61dbe037896fa4e239be8388d730cdbcdc4539857308dcf9b0b38886c38d88dc43b8867302e215cbeb8847104e5f1c40b97a7100e5e5cbab5ff72e8e1fdc3f397170fae5c1c3e396f72dce5b5b9eb5ae70f4d6d5ada396b)) else (if page < 111 then (if page < 110 then 0x738ce709ce3b9ab738ae6bdc94b9277236e44dc8739a7720ae3f5ce438f571e0e3bdc76b8eb71d4e3a5c7438e371c4e37dc6f38dd71b6e369c6cb8d571a8e34dc6938cd7198e32dc6538bc7176e2d9c59b8a3713ae271c4cb8987038e64dc0db8937322df61c0eb8066faae255bf2b80a6fa6e065c0bb891 else 0x752ad8d585db43168aad989b8cb57a68eadc498b2b61d6c7edad9b6538b973e8d289a7eb0f86658cfe9921376d68acc50dd2331927418e449d4e35ef644cda75c7937766980c1a9c1434847510cbd98c135056ffce961ce1b9eb7564d7d9aeb36b76ae0cdb9d4837216ca6e6b5c9339e7737ee6cdccc39c4) else (if page < 112 then 0x67cac6cd8c1b9216842d9cdd0d35ee62b6da99a623a6074b8e2f9bc7b5f06a74de35a58b71d60a8ca4db2d35636eeec5c1c04b63c6612e399c05ba1d74a2e7f996e31136a20d361955b4e86162dee196a359260b0d405c12b52672cee29da0ab74d6e0eddc9afa36926ef6c241844b71563f6cb499bab399 else 0x673ae8a19c7353e7156ccfd8afb4b367beddd1b0435a77554e191d583583687adee5d08b138)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<12353 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-12353)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg101 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg102 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg103 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg104 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg105 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg106 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg107 : ∀ i : Fin 64, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg108 : ∀ i : Fin 64, wantedMask (6912+i.val)=outRhs (6912+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg109 : ∀ i : Fin 64, wantedMask (6976+i.val)=outRhs (6976+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg110 : ∀ i : Fin 64, wantedMask (7040+i.val)=outRhs (7040+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg111 : ∀ i : Fin 64, wantedMask (7104+i.val)=outRhs (7104+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg112 : ∀ i : Fin 20, wantedMask (7168+i.val)=outRhs (7168+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<7188) : wantedMask i=outRhs i := by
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
        · by_cases he105_109 : i<6976
          · by_cases he105_107 : i<6848
            · by_cases he105_106 : i<6784
              · have h := outPg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · have h := outPg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
            · by_cases he107_108 : i<6912
              · have h := outPg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · have h := outPg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
          · by_cases he109_111 : i<7104
            · by_cases he109_110 : i<7040
              · have h := outPg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · have h := outPg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
            · by_cases he111_112 : i<7168
              · have h := outPg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · have h := outPg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2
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
