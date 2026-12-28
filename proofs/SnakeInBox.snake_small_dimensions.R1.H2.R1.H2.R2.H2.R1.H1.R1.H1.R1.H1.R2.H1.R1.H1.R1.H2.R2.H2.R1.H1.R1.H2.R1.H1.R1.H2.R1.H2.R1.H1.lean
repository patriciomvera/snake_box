import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x35c0d2033c0ce03340c803180b202a009a0254094024c0920244090023c08d022c08a0224088021c08601e806f01a4067018c05f017005b0154054014404f013404b01280490120044010c042010404000fc03e00f403c00ec02f00b402c00ac0280094024006c01a00640180058014 else 0x5ac16a05981640578157054414f053814d053014a05241460514144050c142050414004fc13e04f413c04ec13a04e413804dc13604d413404cc13204c413004bc12d04b012a04a4122045810d043010b04281090420105041010003bc0ee03a80e8039c0e603880e103800de03640d8) else (if page < 3 then 0x8c4230086c218085821108081ff07ec1fa07e41f507d01f207c41f007bc1ee07b41ec07ac1ea07a41e507901e307881e107801de07641ca07241c8071c1c607081c106fc1bd06e01b106a81a606941a4068c1a2067c19a0664198065c19506501930648191062c17805dc17405b816c else (if page < 4 then 0xafc2be0af02bb0adc2b60ad42b40ac42ac0aac2aa0aa42a80a9c2a60a902a30a882a10a8029f0a7829d0a602970a582950a502930a482870a182830a0428009e427709bc26b09982650990262098425f096c25a0964258095c253093c24e0920243090823e08ec23908e023708d0232 else 0xe183760dd436d0da83670d943630d843600d7c35e0d483510d4034f0d3834d0d0033e0cf43360cd03330cc83310cc032f0cb83280c983250c903180c5c3160c543140c4c3060c083010c002fd0bc82e20b842e00b742d70b582d50b502d30b482d10b402ce0b302ca0b202c70b142c0))) else (if page < 7 then (if page < 6 then 0x10e443810d843510d043310c843010bc42d10b042b108041e106c418105c416103440c102c40a10244080fec3f90fd83f50f943da0f603d70f583d30f483d00f3c3cc0f243c20f043c00ef83bd0ef03b90ed83b50ed03b30eb43ac0eac3aa0ea439e0e743990e5838b0e283890e20387 else 0x13904e313884db135c4d4133c4cc132c4c413044c012fc4be12ec4ba12e44b612d44b312c84b012b049c12684981258492124048e1220485120c47e11f447c11ec47a11e447811d447411cc464118c461117c451114044f113844d113044b1128448111c444110c44210f443c10ec43a) else (if page < 8 then 0x15d456d15ac56a15a4568159c561157c55e1574550153454c1518541150053f14f853d14f053b14e853914e053714b052a149051b14685161454514144c511144050f143450c142c50a1424508141c5061414504140c4ff13f84f813d84f213b84ed13b04eb13a84e913a04e713984e5 else (if page < 9 then 0x18c463018bc62e18a862918a0627189460d180860017fc5fe17f45fc17ec5fa17e45f817dc5f617d05f317c85ee17b45ec17a85e9177c5de17645d817545d217445d0173c5ce17285c8170c5c217045bb16d45b416c85b116b05a916a0591164058e1614583160458015fc57915e0577 else 0x1ca87291ca07261c947211c8071f1c687151c507111c2c70a1c186f01bbc6ee1bb46ea1ba46e81b986e51b906cc1b006bc1aec6ba1ad46b41acc6b21ac46ab1aa06961a546941a106831a0067c1998660197065a19646561954654194c652194464d193064b1928649190c63e18cc632)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x1f547d41f4c7d21f407ce1f307cb1f287c91f207c71f187c51f107c31f087c01ef87bc1eec7ba1ee47971e587941e4c7901e3c78e1e287891e207841e0c7821e0077f1df877c1de47781ddc7741d987611d8075f1d587551d4474c1d2c74a1d207431d0073c1ce07351cd07321cc472e else 0x21cc87221c486f2188860216085721588532148851213c848211c84620e483720d883520d082b20a4828209c82620948242088821208081f2070813204480f203880920087fd1ff07fa1fe47f81fdc7f61fd47f41fcc7f21fc47f01fbc7ee1fb47ec1fac7ea1f947e11f647d81f5c7d6) else (if page < 13 then 0x254094f253494024f893d24e492f24b892d24b092b24a891e247491c246c91a246491824589152450913244890323c48ef23b48ec23ac8ea23a08db23688d923608d623548d4234c8d223388cd23308cb22f08bb22d88ad22b08ab22a88a922a08992260893222088722108832208881 else (if page < 14 then 0x2824a072818a05280c9f927bc9ed27b09e8279c9e4278c9e0277c9de27649d727589d527509d227449d027389cd27249b926d89b526ac9aa269499f267899d266c99a26609962654994264c97e25f497c25ec97925d496f25b896d25a4968259c966258c962257495b25689592560957 else 0x2a04a8029fca7e29f4a7b29e8a7929e0a7729d8a7429cca7229c4a7029bca6e29b0a6b29a8a6929a0a672990a632988a612980a5f2978a5d2970a5b2968a592960a48291ca462914a44290ca422904a3f28f4a3c28e4a3328bca2e28a4a28288ca212880a182844a0f2838a0d2830a0a))) else (if page < 17 then (if page < 16 then 0x2fd4bf32fc4be12f7cbdd2f4cbb72ed8bb52eccbb22ec4bb02ebcbae2eb4bac2ea8ba92ea0ba72e98ba52e90ba32e74b9b2e64b972e54b932e34b892e0cb822e04b7b2de4b752dccb712d9cb612d64b532d3cb472d08a962a3ca8e2a34a8c2a2ca8a2a24a882a1ca862a14a842a0ca82 else 0x344cd0033fccfa33e4cf833dccf633d4cf233c4cf033bccee3390cdc336ccda3364cab327cc973254c933244c8d322cc85320cc8131fcc7d31ecc7931dcc7531ccc6f31b4c6b31a4c673194c633184c5f3174c5b3164c4530fcc3d30e4c353088c073014c033004bff2ff4bfb2fe4bf7) else (if page < 18 then 0x3774ddc376cdda3760dd73758dd53750dd33744dd0373cdce3734dcc372cdc93720dc73718dc536f0dbb36d8dae36b4dac36acda8369cda6365cd933644d8f3614d7835d8d7435c0d6f35b8d6935a0d673598d653590d613580d5f3578d5d3548d453510d433508d263470d163454d14 else (if page < 19 then 0x3ce4f383cd8f353cc8f313cc0f2f3cb8f2d3c8cf173c58f153c50f033bf4efc3be8ef93bd8ef43bccef23bc4edc3b6ceda3b4cec73adceb53ab4eab3aa4ea53a84e9f3a74e9b3a64e973a54e933a44e8f3a34e69395ce3838d8e3438c0e2e38b0e2a38a0e263890e223838e04378cddf else 0x3f64fd43f4cfd23f44fd03f3cfcd3f30fcb3f28fc93f20fbe3eb8fa73e94fa13e7cf9d3e70f863e10f823e00f7f3df8f7d3decf7a3de4f783ddcf763dd0f733dc8f713dc0f6f3db8f6c3dacf6a3da4f683d94f633d88f613d7cf5d3d70f5b3d60f573d58f533d48f513d18f443cfcf3e))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x41a506841990654185060417d05e417505b4169059416105741590534149051414104f413904d412d04a412504841190454111043410904040fd03e40f503c40ed03940e103740d9009401d00540050003ffcffe3fe8ff93fe0ff73fd8ff53fd0ff33fc8ff13fc0fef3fb8fdf3f6cfda else 0x457d15c456114f4535143450513b44cd13144991244465117443510b442910643f90fd43c90f043990e543890dc43610d6433d0cc43150c242f50b942e10b342c50ad42ad0a942a10a642950a242850a0424908e4231088421d083420507f41f907d41e907941d507441bd06d41ad06a) else (if page < 23 then 0x4919242490524048e523848dd221487d21d484520f483920d482120047f91fc47e91f047b91ec47ad1e147811df47751db47611d347451cf47391c747151c347091b946dd1b546cd1a946a11a746951a3468119c46651974659193462d189462117e45f517c45e517545b916c45ad161 else (if page < 24 then 0x4cb132a4c953234c8931f4c7931d4c713164c513124c413094c193054c0d2ff4be52f44bc92ef4b952e34b852d54b512d24b412cb4b112c24b052bf4ae52b24ac52b04abd2a74a8d2a24a852974a592954a4d28d4a1d2864a1528349f127749d527249a926449892614961251494124f else 0x5025408501d4065015404500d40150013fe4ff53fc4fe93f94fe13f74fd93f54fd13f34fc93f14fc13ef4fb93ed4ed53b14ead3a44e753974e4d3914e293884e0937f4df937d4ded3774dd13724dbd36a4d913634d8935c4d593544d4d34e4d253474d0d3424cfd3384cd93354ccd330))) else (if page < 27 then (if page < 26 then 0x5199463518145d517145b5169459515d450513544c512d44a5125448511d4465115444510d442510544050f143650d543450cd43250c543050bd42e50b542c50ad42a50a5428509d42650954225085420507541c5065418505d4165055414504d4125045410503d40e503540c502d40a else 0x53054c052fd4be52ed4b952dd4b652d14b252c54b052bd4ae52b54ac52ad4aa52a14a752954a4528d4a0527d49e527549c526d49a5265498525d49652554935249491523d48e523148a52214875219482520547a51e547851dd47651d547451cd47251c547051bd46e51b546c51a1467) else (if page < 28 then 0x5485520547951d547151b54695195461517544d512543d50d5431509542150754195055411503540950153fd4fe53f54fa53e54f753d94f453cd4f253c54f053bd4ee53b54ec53ad4ea53a54e8539d4e653954e4538d4e253854e053714db53694d353454cf53354c753194c5530d4c2 else (if page < 29 then 0x56e55b256c55b056b95a756995a3568959f567959956615965651593564958b561d586560957e55f557755d957555c557055b5565558555c5569558555955455455505539545550d54154f553b54e553854dd53654d553454c953154c152f54b952d54b152a54a552754995255491523 else 0x59bd66e59b566a59a16665991663598965c596164b5925648591d644590564058f563c58ed63a58e563658c56285899624588561d58716165855613584960d583160a5825608581160357fd5fb57e95f957d95f457c15ee578d5e2577d5de57715db57695d557395cd57315c857095bb)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x5cd57305cb57285c9d7265c957245c857205c7d71d5c5d7155c4d7125c4570d5c297015c016fb5be96f75bd96ef5bb56ea5ba56e85b916e15b7d6de5b756d85b596d55b516d35b496cc5b256c05afd6bd5ae56b65ad56ad5a9169b5a596955a4d68e5a296895a0967e59ed67459cd671 else 0x5f897e15f817df5f617d75f597d25f457cc5f157c05ef57b85ec97b15ea97a95e957a45e8d7a15e8179c5e6d7985e597945e4d7905e3978b5e257885e1d7855e117835df577c5dd97755dd17715dbd76c5da17605d7d7575d4d7515d3d74c5d2d7475d0d7415cf973d5cf173b5ce9739) else (if page < 33 then 0x62b58a662958a4628d8a26279897625588e6235882620587f61f187b61dd87361c986f61a98666191861617585b6159855613d84d612584760e182f60a5828609d822608181660518126045810603980d602d809601d80660057fe5ff17fa5fe57f55fd17f25fc57ef5fa97e95f9d7e4 else (if page < 34 then 0x66fd9bb66d59b366c59aa669d9a4668d9a2668199e66659966655994664998e663198b661d984660597b65e197765c196f659995f6575951653994564e593464c5926649191e644d90e640990164018f963c98ef63b58eb63a98e563898df63698d9633d8cd632d8c9630d8be62d58b0 else 0x698da616971a576955a54694da526939a4c691da4468fda3868dda366899a246889a1f6875a1a6865a136841a0f6839a0d6831a0a680da0267fd9fb67e19f667d59f367c99f167c19ed67b19eb67a59e767959e367899e167819df67719db67699d967519d167419ce67359ca67199c5))) else (if page < 38 then (if page < 36 then 0x6c3db096c19b046c09b016c01aff6bf1af86bc9af16bbdaee6bb1ae46b7dadc6b6dada6b5dad46b4dacf6b35acc6b25ac76b19ac46b0dac26af1aba6ae1aa66a95aa36a85a9b6a61a976a49a916a41a8e6a35a8a6a25a886a19a846a05a7769cda7269c5a6f69b9a6d69a5a686999a65 else (if page < 37 then 0x6f5dbd56f45bcf6f35bca6f0dbc06ef1bba6ee5bb46ec9bab6ea5ba76e91ba26e71b9b6e61b956e41b8f6e39b8b6e25b856e0db826e01b7e6df5b7b6dd9b726db1b696d99b656d8db606d79b5a6d45b4e6d25b476d11b436d05b3f6ce9b386cd9b306c89b1d6c71b186c55b146c45b10 else 0x7231c897215c7f71f5c7c71d5c7471cdc6c719dc657185c60717dc5b7169c527145c4e712dc4a7125c467115c447109c4170fdc3a70e5c3870ddc3670d5c3370c5c29707dc1b7065c18705dc157051c107031c087019c05700dbfe6fe1bf46fbdbee6fb1beb6f99be56f81bdf6f79bda)) else (if page < 39 then 0x7531d4b7529d497521d4674fdd3374c5d2e7499d257481d1f7479d1c746dd1a7465d187455d14744dd127445d10743dd097421d077411d037409d0173fdcfe73edcfa73c9cf173a1ce7738dce17375cdb7365cd87349cca7311cc372f9cb972ddcb172bdcae72a5ca27269c997245c8e else (if page < 40 then 0x7779ddd7765dd77759dd47741dc77719dc57711dc37701dbe76f5dbc76eddb876dddb676d1db376b9dad7699da1767dd9c766dd9a7659d927645d90763dd897621d877619d85760dd8275f5d7c75edd7975e1d7075bdd6e75b5d667591d627581d5f7579d5c7559d557551d527539d4d else 0x7999dff77e9df977e1df777d5df377c9df177c1dec77a9de977a1de7778dde17781ddf))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2580 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 20, refAt (2560+i.val)<7783 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2580) : refAt i<7783 := by
  by_cases he0_20 : i<1280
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
          · by_cases he18_19 : i<1216
            · have h := inPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := inPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
  · by_cases he20_30 : i<1920
    · by_cases he20_25 : i<1600
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := inPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := inPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases he22_23 : i<1472
          · have h := inPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · by_cases he23_24 : i<1536
            · have h := inPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := inPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
      · by_cases he25_27 : i<1728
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
    · by_cases he30_35 : i<2240
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := inPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := inPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 2729, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2580) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 2729, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 224553519792859213 351636632807217326 251009650757019706 141515876225978298) (.w4 363078605986015218 351636632690957885 272443573299521594 277755361204578021)) (.seq (.w4 100425748099310458 272401710450675682 240457354110503650 132230577863596322) (.w4 121389058069047366 129841399055977770 44266259014820774 225676885696122826))) (.seq (.seq (.w4 351633024953683906 272443573505822578 142222140472895353 359802276092386270) (.w4 32581765920237287 213492117480938 23295569776020394 361488351503125666)) (.seq (.w4 264098198343189018 272401723332693986 137300408695456478 44262101161938770) (.w4 131666786071019902 252420384304998154 139130077751218122 69738043375691854)))) (.seq (.seq (.seq (.w4 362338462859601986 141940644118335414 320540342786828274 240738829087221758) (.w4 252561083162765370 360255760417492918 130395402596845617 227927830903852222)) (.seq (.w4 252704891440402162 225676885697436674 227970526975173542 10775392255017277) (.w4 229758160958981074 222864678525278446 251009650775496994 359799703485222842))) (.seq (.seq (.w4 88041600689283991 99440753182312350 351070809523430294 191758815988486114) (.w4 241023679906912418 235954063832193722 90004825936436190 121393782563088226)) (.seq (.w4 141659989686159294 362338462859598094 28752589104943026 100842467134734834) (.seq (.w4 32584794036571010 211121295524678 18938505842852534 264098198313174050) (.w4 277756426369702222 354737912839212818 85790487954131454 69738627491237162)))))) (.seq (.seq (.seq (.seq (.w4 224697199248091202 351636632807217398 252283005494172354 141659942236265482) (.w4 132227189031639310 359806467978111046 130394440786028539 74109134836141998)) (.seq (.w4 100142194124327830 351636632926883750 251009650757016262 90012604097302458) (.w4 244788524726954042 355717066374450742 131662912132157410 141663339647543050))) (.seq (.seq (.w4 27489842950117646 17249316683055106 77058080703054790 85508274433369674) (.w4 69175544351623334 130403601939899442 37517327783366566 130681610785462658)) (.seq (.w4 191761629174372598 252701068919511202 132230384590199778 141381864530061382) (.w4 137289860252510070 351633033543614866 251009650881529062 363036596997918650)))) (.seq (.seq (.seq (.w4 362797040824029110 140948747093878817 141381877464377406 137997297200736118) (.w4 13722285232423322 363036597123089638 142222140765441974 141940644118338526)) (.seq (.w4 60448779885062130 58909146575471426 137011894269313878 360123028546332730) (.w4 121389745437613757 56376353097845958 101546266245402542 361909382745099086))) (.seq (.seq (.w4 235672112103230190 142226289502919354 78465515716287454 321093041520190518) (.w4 139123338923937722 359806120294285718 24419725931088623 29907251020497714)) (.seq (.w4 140955460302344110 54264319035549682 133211032896081834 361909550214488198) (.seq (.w4 280841660181060994 140948742816728086 222864596918147458 246227144552028710) (.w4 142216582756372166 78468036870085598 15133491226939250 140807966959281930))))))) (.seq (.seq (.seq (.seq (.seq (.w4 328316356176973626 38914811087225949 141230986860758034 81983536259469274) (.w4 105069011252617050 69457466044386674 142928774479808374 292948485878124234)) (.seq (.w4 132366715528088246 78471103436498034 15555738166955838 137149118347542958) (.w4 235531542221622942 362332810785659434 133493839389724602 143063718103820366))) (.seq (.seq (.w4 63826002617804786 30057961617687358 360081225629370046 222864824464903774) (.w4 56372878342432826 225676885696122826 143070735815610306 115063609788049394)) (.seq (.w4 359802735746426946 252561083162765370 93664520381566151 75227286678472606) (.w4 358290125684805550 261986302823435441 277756417951993586 361914279114510094)))) (.seq (.seq (.seq (.w4 140812150190833770 89864590834601298 115055025010182642 358251329245489218) (.w4 137993560461741886 221878502406822678 240457354314059422 252279612583516858)) (.seq (.w4 132373407001156146 36810513411540546 225676885554046978 359799755152756674) (.w4 114353115805427655 256502548949705786 121389702328164446 130682203601438654))) (.seq (.seq (.w4 240457354193212746 251012511228304058 350939924601052166 252274952544004038) (.w4 141940644118338574 63826393672034290 58485001372763226 319969679937703850)) (.seq (.w4 34834184172407478 360081225629372334 326304048022621790 78471859390186182) (.seq (.w4 360359462401418294 252705217954781734 141940644118338562 133077094545952466) (.w4 360396527970619362 299703155187714109 325783081385534506 66505552143517505)))))) (.seq (.seq (.seq (.seq (.w4 29343772764865958 30049251528344382 229758131011260378 246227144669993150) (.w4 225676885696122826 359799755152756674 69175823757116247 88039775403976066)) (.seq (.w4 121389702328426330 30058519812049618 241020394228748206 252561121709071026) (.w4 48906653137052582 89164859079725026 137299360715581498 139119421832102286))) (.seq (.seq (.w4 98456604418451458 359799720665092026 12598026026257219 25685526108898386) (.w4 85225631228694138 141940644118333498 13585378853195474 359806120294289266)) (.seq (.w4 294776973696999691 68612383987540686 142782491968610570 128989857328074718) (.seq (.w4 240738665973747510 12322194937682630 251009650679416174 137293751575318458) (.w4 363043082317922702 128004234274383858 277749258184366894 121389702514417498))))) (.seq (.seq (.seq (.w4 30058519812049618 89167139698051906 241161024472944286 225676885799800598) (.w4 98449934295175106 14007569844604754 363043082523971442 60732586994280434)) (.seq (.w4 115057078001272646 24419992407975286 211121265640870 56365752792842614) (.w4 325741218212816698 360362584520459630 222864824478010094 246227144669996810))) (.seq (.seq (.w4 225676885696122826 359805188286386114 350798482917722863 139123218549771406) (.w4 351636602546225582 69738399868856398 362331668220028994 141940644118340518)) (.seq (.w4 68894493767739378 131663371660758178 235954098190493450 362332583052385286) (.seq (.w4 344148285511508902 102010552413915986 359799686178612613 361910743366608954) (.w4 297315771812220690 141940644118341690 337094642 0))))))))
def a0 : List (Nat × Nat) := [(2489,38386346598625878806257678),(2579,13690732563),(817,77380624306646005435858963),(699,1144026468088283155),(2560,918837134763384849),(2314,9408744803931981086739),(724,77077322940592120369651731),(2401,60755422225063549021290515),(2571,5530933297595685517964375741523803173676015630)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 318253691462690893 361914927670430450 351636632692394686 362332583152392898) (.w4 141940644118334290 127164147327936498 337287155710370846 132223632761234110)) (.seq (.w4 140959085050144134 12318741783055186 137158623233638786 97464415205795842) (.w4 98449792599918526 240457354314059462 141659942236268602 321103658683013390))) (.seq (.seq (.w4 291548407057065970 362612267016850770 351777713814572626 140948742816736978) (.w4 142226289600568002 141940644118338526 141375172921074598 120024972398234350)) (.seq (.w4 38915846173689677 775248098559850 53559588684496898 344596773441308214) (.w4 129412482214987462 224835149309349458 226387307620407546 141659942236265302)))) (.seq (.seq (.seq (.w4 321096653591353614 98450187532436490 308252108495726578 38923121851564902) (.w4 71560652326670 33850078495188554 142927395599615862 222864678525278594)) (.seq (.w4 362336001946884458 251009650775496994 133493839389724602 363043331428123658) (.w4 125330110381264654 321525063635241186 109567521510336334 68611735433971958))) (.seq (.seq (.w4 114493436502673318 117730334549812186 118573951984929246 59754129855024506) (.w4 15133525701889362 243972621522895034 221878502498963074 135889404761018014)) (.seq (.w4 235954098190493754 225676885697436638 98455672410542018 114739900250132450) (.seq (.w4 134764419423997302 65517512170217302 66789410833633186 492604890752382) (.w4 140949606083788802 294072238248494578 61020217755115374 128987731424379982)))))) (.seq (.seq (.seq (.seq (.w4 224975736560226102 362339394869205182 251009650775496994 321096911367376826) (.w4 98450187532436490 59781909976655858 33151252682974205 140808435101017870)) (.seq (.w4 140952105776122354 142222746365794690 141940644118338526 98450187532436490) (.w4 59746725604567026 261986337421296651 74100557573195702 221878502406822678))) (.seq (.seq (.w4 251157028381462174 337706691147700786 140807863542416806 227651346364694894) (.w4 48916969653085998 73821058338980226 120264326364864330 69739129923242470)) (.seq (.w4 119982692460734530 131666721651101666 226387307539408650 246227943431412750) (.w4 225676885696122826 141380606358917058 110658513087826670 83107984696741410)))) (.seq (.seq (.seq (.w4 78605291107978322 325316806817686894 114493462529385534 361354034865573678) (.w4 15133525701889166 229620657705255318 351636632804332874 252420345674403606)) (.seq (.w4 363036682897264570 362332325350018866 73651425598055334 356562401871596018) (.w4 252704891440408526 128425228352560130 141662081334971730 345162673905801486))) (.seq (.seq (.w4 297283702616559442 264625256377421074 117731206147276906 22036418820247518) (.w4 11056867170124094 224975736560226130 246227144660031678 69739130123128778)) (.seq (.w4 362332325350025282 141940644118340518 98450187432961618 361741532415862770) (.seq (.w4 135745192644251258 111538756940401738 321522611462932666 68612800589143318) (.w4 113789753397675942 130682203386219662 131666691550943614 252698307357517578))))))) (.seq (.seq (.seq (.seq (.seq (.w4 251012511229352930 119982628049853446 225676885761402938 141371913328463810) (.w4 360510155625401070 21603206630509711 33707206408087626 73961847368912502)) (.seq (.w4 361353992143702066 140949700877683854 222864678525278594 252701069124374174) (.w4 251009650775497730 136870211886852174 362332325350017090 141940644118340518))) (.seq (.seq (.w4 74425480496752626 74383394073677145 362612267016857170 135891844086697538) (.w4 141659989583407162 120024873411090702 97041842167686189 137997439017095098)) (.seq (.w4 351643693635666358 58054958364338162 17532324959683398 30621383932445718) (.w4 101544393594938939 89865179455360942 122098668285272250 68893863256984942)))) (.seq (.seq (.seq (.w4 118149707870315906 353044351404150346 133078004872053446 240738665973750466) (.w4 226387307539405510 252561121816419342 137149187186560722 139119477666677190)) (.seq (.w4 119979192134599070 251009650598684426 36807184889614266 359799755152756646) (.w4 140818596798172447 349666651655179850 140950314832302002 246227144669993502))) (.seq (.seq (.w4 137149165601492690 139119477666677190 48635533540655518 251009650657923042) (.w4 359799720665092026 50174364283211039 50318009576525386 141230072032331034)) (.seq (.w4 135745377095458666 327569195247669170 281969832170031578 118153160974075918) (.seq (.w4 235390435246152066 246227144669993510 15833472139726586 15414966205222714) (.w4 351643693537496946 142218893575914854 141940644118338526 58054958159734770)))))) (.seq (.seq (.seq (.seq (.w4 29907594618274630 224975732182811122 313458974655057830 45954842344228954) (.w4 291541377261309854 93805184676203918 349531862417344422 140808619784998878)) (.seq (.w4 240738829087221494 252701069134335766 133497215258794978 15977890389364474) (.w4 14570575634304850 351636276130156350 251009650598677790 36807184889614266))) (.seq (.seq (.w4 359799755152756646 248190576048901883 18939953551967150 349666651655180194) (.w4 56366487345893298 362335843022606246 141659942236265302 15977890506152206)) (.seq (.w4 14570575634304850 143070388227083602 33566716805883890 123077843533893546) (.w4 29907556074589598 141238408243652142 133351890636840810 326021082893324210)))) (.seq (.seq (.seq (.w4 122234286140236894 281969832170031578 134900922088359950 229758315619618078) (.w4 235390250564524270 362336023421458982 252561126111385890 141659942236265302)) (.seq (.w4 137149187193116942 139119477666677190 119979192134599070 48670967020857098) (.w4 105064703413920645 277754600987494142 229761416652983926 240457354109196478))) (.seq (.seq (.w4 142216578690518806 34835644382125022 350792551315473734 362339373402885762) (.w4 15977890388315986 120966137072000002 235950460417410982 225676885696251238)) (.seq (.w4 119979153481600962 244718288289212494 337422103445571637 42864849555752122) (.seq (.w4 23997290100496842 276479983432565850 226380268169009538 142216578579635030) (.w4 24981387382299614 142920575178965982 41133810 0))))))))
def a1 : List (Nat × Nat) := [(836,149916247504722967320174737),(852,13690994707),(345,17047322643),(1738,1071968874051010579),(313,223991905883036958325010615875534243513054500061294033905235318758514847710545421508210071692161803509776)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 350933224450491621 252701859085225810 133077064207239230 225676885696256562) (.w4 30610848375967682 119423225753833374 351636276130287418 48628717222438990)) (.seq (.w4 92925842958133306 141240040401210906 235387467335664654 78461633069783594) (.w4 82545652933529426 133077064207239786 141659946444069426 14570575752141070))) (.seq (.seq (.w4 359806120294288722 109855902853926463 141940644118334158 102109108707725138) (.w4 363036012685758322 337314059461928714 28789253893587769 224691710175282002)) (.seq (.w4 15837041339078906 142923216572056262 69463882698919838 130676242175829362) (.w4 15414966517173822 252701859084439410 362332995455487930 351636276130287418)))) (.seq (.seq (.seq (.w4 92931860207315022 132795791099891238 139126199381200542 119979192134599070) (.w4 48635782648768266 141231184411662891 118439072807852586 120967786418210742)) (.seq (.w4 320109519727561322 78471859585747798 240457354108276422 252279612481415226) (.w4 141940644118338098 15414966205222714 363036012685758322 350965595832395530))) (.seq (.seq (.w4 99572544238981033 87611704364967498 74241299356780478 132225604295133170) (.w4 252705217954650654 15977890389367810 14570575634304850 141371913334492498)) (.seq (.w4 363042936159536214 141659942236265302 359799720665749774 283939795174532854) (.seq (.w4 18930848151183162 22027210135634630 89579413616787950 142920369007830658) (.w4 131666906328275330 251009650775496994 133493839389724602 14566800359096774)))))) (.seq (.seq (.seq (.seq (.w4 36250634339025346 363043331623292850 130397258022289859 56225299087950438) (.w4 294082056816230402 24981932845369406 318992239874344870 141371913021755182)) (.seq (.w4 224832125738755830 235246729935395066 252701069134338758 251009650775497730) (.w4 137153014086963130 139119477666677190 351643693635666334 142251900393826290))) (.seq (.seq (.w4 72553304468163021 142219533503629798 137152893747266918 119979196316058014) (.w4 141940644118341710 359802576827393802 76358481004832826 68894185345059730)) (.seq (.w4 97048860082636702 323206633525807810 139123218582539042 142497147208139198) (.w4 351636632718608902 347277429990828090 359799707702204974 128003701754531526)))) (.seq (.seq (.seq (.w4 273109791612406198 243972471269034718 241160874143714946 141940953547483194) (.w4 114323777837541362 134625194021291934 11188817165356666 346144928499302594)) (.seq (.w4 362332681922091246 247497471229237818 141940953355983726 25122107974418550) (.w4 139122067701043106 137159413506572670 351499871472953330 114351311739095750))) (.seq (.seq (.w4 142922336397757622 13450229235393402 130682203392246194 362335434965329674) (.w4 235816259805452858 319590631894486978 137298836621037521 238341266653645970)) (.seq (.w4 82545884944342666 69175660347722930 97187527207618470 78471511456942790) (.seq (.w4 130678771678258146 236235233958366878 235816259672546286 90287159803717690) (.w4 323249806595787490 113937788165098841 114493500975156098 240460729953487770))))))) (.seq (.seq (.seq (.seq (.seq (.w4 141659830561217210 362335860311919638 359805188080078786 80723779641183579) (.w4 241164417395265154 141940953547480046 142894097826392050 142781727762620514)) (.seq (.w4 336294966592216102 116463963250429094 130262907145620662 73789691986094) (.w4 13873202079141694 139120169041330326 98034288559465442 131664105886131066))) (.seq (.seq (.w4 135889391772575498 247072213736427226 347273074805906294 141515876353251886) (.w4 130262347746093042 72630054889390 320680930722514846 139127891472491930)) (.seq (.w4 129130994353504646 236238605302828650 235816259703082714 130538081676234690) (.w4 321207885933382142 16688299775430262 68609527789715774 320674729079276522)))) (.seq (.seq (.seq (.w4 72693973223679386 236238605302828698 235816259703082714 90285845535461314) (.w4 347878867057977402 141093689374999297 224550719356078750 113902149699180794)) (.seq (.w4 261986341517855870 104360049577494462 221878502406822678 251575469865242270) (.w4 362335860311919638 320716531972640706 28781389808468793 140667877689204366))) (.seq (.seq (.w4 141233232931785370 224975732144409274 235809984951422622 100040150064238530) (.w4 17242384634946893 140671476988576450 95493304370794410 103803589379558030)) (.seq (.w4 286193979983989530 13722311288098622 319555082452010042 235253442884341378) (.seq (.w4 247497471229237798 235809984854301554 362331419076136898 317970923698851766) (.w4 50324039766970098 346154686665002618 142501068632031586 137011907141504610)))))) (.seq (.seq (.seq (.seq (.w4 133778192111832734 130537342841068354 362339291758660094 247491084786665462) (.w4 235816259695087546 308541537748848578 340376989390806058 339538895228962726)) (.seq (.w4 321102365870072642 251575469865242270 98026407392644118 235816259908609706) (.w4 359799600262614966 111826071815557058 351636632719402418 235816259805452998))) (.seq (.seq (.w4 339567366809128898 68894189656286017 129549289803163058 361204952185250706) (.w4 319548678617507498 351636632681777662 141940953547483194 137960679590662070)) (.seq (.w4 142919385753003690 351636576883380178 347273835220638402 141940953355983682) (.seq (.w4 120234752559615922 284925718896117670 235246699890286162 235816259795753510) (.w4 359799686394220482 65515209991167571 339959574343516722 52848449505533334))))) (.seq (.seq (.seq (.w4 633342359438766 33144694298574862 229338538563017090 225961530349394302) (.w4 139122453985300410 141940953547482022 32310233794676422 99290626732787398)) (.seq (.w4 224550960040054474 37370121957480694 347691967139745714 235809984757172742) (.w4 273147260738015170 348395981113984341 228916386229322706 245520631026751870))) (.seq (.seq (.w4 71839780900786 141940953355986586 273067822303219538 137291329134725614) (.w4 137993517515473014 90292850840643338 273147260741292002 100701965766168493)) (.seq (.w4 132929721091951094 139119503430058214 351636632806824178 141659826370193466) (.seq (.w4 359799707702204974 30233161722822898 89727886318308709 120967541397071190) (.w4 316168870083366126 112041358 0 0))))))))
def a2 : List (Nat × Nat) := [(1008,1671187),(2296,6899798442224082116625),(2406,93094409386788950431465491),(2278,246857541091347),(2412,19997139873444110893075),(641,842242953601998867),(2270,77680605191191729195343889),(444,460560847407031798928284737548),(1940,76772545362060701727875089),(214,1277631498731375932428481953811),(854,230711208461184042162485150957525361402798557346694851169346267243413893750561905042154996957393883201555)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137293395177049433 30188352326402222 25126003320228618 131389073380681390) (.w4 351636632896740946 135889391772572354 247072213736427226 347273074908273526)) (.seq (.w4 347691967135688762 319548799004905402 141515910459625274 353606604427995122) (.w4 104501139301927810 240738812110900894 108864770357792534 141944814619272846))) (.seq (.seq (.w4 65763258597445558 351639480401724814 339214059578134498 59463626838704926) (.w4 27096130479915658 325034249668461510 349241050412158890 78606055639027318)) (.seq (.w4 238342778494986162 80716293317266954 224832125733902722 240454017004542202) (.w4 245804919202585286 27515319610711022 14429838455406594 141371384740646718)))) (.seq (.seq (.seq (.w4 112389941954544330 245523903891836894 133775284311101370 351633080788258786) (.w4 126702642392016882 323073300574309818 31881346950172458 275220583084786526)) (.seq (.w4 100700819113312754 222864678525278594 70942157117718 112383198764017306) (.w4 347280380737818590 235809984852597442 140671451210256294 103136375013706230))) (.seq (.seq (.w4 94654359743827885 140670265771626178 68894189675022838 142922507962617222) (.w4 137300048111665866 15270496504975186 137158434379858330 362336019229773470)) (.seq (.w4 141519037435154138 90293709496713750 141940953355980770 294889975608577958) (.seq (.w4 74246753965247478 255653627207819486 267754946398061150 51159690025575870) (.w4 33143693579584182 62558863814763938 222864605515419474 135892776105482622)))))) (.seq (.seq (.seq (.seq (.w4 130535160864774422 141371384846944766 140818489424153870 130685356068773830) (.w4 245523903786719774 359799471566426042 8059131527243834 16117605782195906)) (.seq (.w4 142920828660157194 286199468784690862 224553519885258346 241023679906909826) (.w4 347273835102542366 8522162386049858 90293709496713690 130538352143699898))) (.seq (.seq (.w4 359799707907459582 137993526362800371 131664217795534786 108867635089712906) (.w4 362339644074305166 107560535783837634 68612813614681190 74241286643582886)) (.seq (.w4 291119469988094174 34410734961364850 221878502406822678 236232021322829470) (.w4 347273074908270298 117590155438135854 142752802033182778 103657349977148062)))) (.seq (.seq (.seq (.w4 99431467468792598 345451188268502138 129130234310365010 8516527482933214) (.w4 48204125510109694 141381417769697598 229620198149261830 133778338140720798)) (.seq (.w4 347273074805906242 140952926399830574 346533637333258166 309840820025626166) (.w4 68894494807500678 14711313236173706 191758815988482430 240742204930201762))) (.seq (.seq (.w4 251572583550097978 362332290990410774 347279551589715654 356041641382976046) (.w4 37648117862836261 94650322589787546 103797962940026686 90011315464634746)) (.seq (.w4 245527412683382866 320673431804252090 321096022424096378 347273379944140446) (.seq (.w4 141522602054326830 340060021903665138 137150802269636650 138003946013658302) (.w4 320673809959029542 108871178341262246 118857127625428902 235816259908602374))))))) (.seq (.seq (.seq (.seq (.seq (.w4 332741672712081346 68893266246051474 291118241400169354 15270436373598066) (.w4 251575469865242270 347280810020768790 133078275456047662 323204082371699595)) (.seq (.w4 339503871086372618 355716190201253390 320111628780638010 362339394869201702) (.w4 90294078995632066 121115400151927591 323910832060304626 351636632913251206))) (.seq (.seq (.w4 247350282799618738 118856131307573178 321096911376819854 141522602054329242) (.w4 232858250394839026 32722142810932110 18930242303361030 6126377864593606)) (.seq (.w4 101270409078049262 14707194364235582 224835149309477246 245805576320129274) (.w4 130397597387791214 131669719429359298 235816259681855242 359799707907460678)))) (.seq (.seq (.seq (.w4 342766523629014978 33284435335513482 37225643375142306 286191901192294306) (.w4 130681615151861374 133778170528602358 141374984040553282 321096022424096378)) (.seq (.w4 347273379944140446 141522602054326830 80265340023547890 98872060683951062) (.w4 17100526402339278 33285414576521218 142923087722775438 101271272316276270))) (.seq (.seq (.w4 130534787417968282 247071526522394862 349103319280062394 112101333038337158) (.w4 75087764656554522 73538831685716214 69739336154679222 114351303329254594)) (.seq (.w4 100425984153036654 321103637177372582 351636632729487878 347277429892520506) (.seq (.w4 191765808100219438 12986945169463458 342767168660504594 142919974164047266) (.w4 291117713311466530 68894288466743098 348265753302863030 130401016348479314)))))) (.seq (.seq (.seq (.seq (.w4 224697199232231106 133781713780152566 140951916876995394 118857127625428786) (.w4 235816259908602374 359798453571227586 103804689084490651 68612710399806826)) (.seq (.w4 137292166616524178 14992728085045330 351636632611914118 247350282799618738) (.w4 141515468095295418 235816259908603186 120366195738742722 121112604144376410))) (.seq (.seq (.w4 68893120180193526 103937824261213078 221878502406822678 236232021322829470) (.w4 235816259672546286 359799707702208570 262275100972321675 240453187976760686)) (.seq (.w4 247357193304349370 141515876235415482 316874347454638066 121952935936599110) (.w4 68613818472794406 104782244814849974 338686404501373546 22449190638921150)))) (.seq (.seq (.seq (.w4 33144677088034818 224975736378426254 136871530637627038 141099960095936434) (.w4 110694202954025722 111819394193492154 130681967142574710 68894387356244974)) (.seq (.w4 118857054585556206 128568027306731150 229624192467413050 116463306141502703) (.w4 362332290990410634 101264954565797518 103980799738187634 67907622706423117))) (.seq (.seq (.w4 132929459134992298 351636632694629174 141659830664895354 14992754049617478) (.w4 141940953547483194 67952002718437302 51158740639622589 141940953355977342)) (.seq (.w4 322606193926678514 26811468694750950 493429496153498 224550968391697022) (.seq (.w4 235809984833460470 359799703307227074 92679409308178671 98870987120904074) (.w4 348678624405556922 133777990134465494 141374984040553282 324773546))))))))
def a3 : List (Nat × Nat) := [(853,1346956142702659051645573791763),(641,139649654194195),(713,102816014663699),(2278,95663954591763),(106,1148471235588628499),(738,42372915329632822471373378517146517523),(2477,472486233915952789840154879160677565549168234662866365036170351727344664413716499)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 235816259676743349 140671365280632770 14992753822075382 103980799943839670) (.w4 68612710586852985 142922508192910090 137292879581088650 14426071468674930)) (.seq (.w4 236235221073464990 108868124628818806 18932819403411250 362329121313334954) (.w4 141515876235421326 74063583544676274 291126114284801590 235816259908603762))) (.seq (.seq (.w4 348019604542263234 130403185302376349 13028592467772918 338684780760073646) (.w4 27515190469263474 338966371715842674 221882981968183298 131666713056581874)) (.seq (.w4 245804919107168010 348255492709748666 141518741082417210 137997438934648822) (.w4 137293734219943578 68900648154933234 99434701571819746 37229427318787194)))) (.seq (.seq (.seq (.w4 71716369636855614 137993586348984830 128566760370405802 351636632729487878) (.w4 347273074908270298 140952926399830574 313637801809913842 141091168266299162)) (.seq (.w4 142788745743499266 137011881371963358 6548616217693854 36806299930660670) (.w4 139121401807441830 347280810233758102 15133491345824302 15597657003337482))) (.seq (.seq (.w4 355986278778693 135602075463917002 310116977907934654 71839829656914) (.w4 136587783618102238 314909053259681758 110974277787393302 114351311739881374)) (.seq (.w4 15559685220011198 130682203587415726 191761835336866154 133778191910901922) (.seq (.w4 108868124628818754 6548276915021882 347270188585520266 15133491318037038) (.w4 36807184978487050 359799690474229730 141092371059087735 142788805873045410)))))) (.seq (.seq (.seq (.seq (.w4 137011881371963358 347273835220638402 141940953355983682 351633076493287610) (.w4 141375108546757654 75649532420138994 268323767599171870 136589540046873330)) (.seq (.w4 261992444635974730 90709007160117562 68612199293717982 68893120181242794) (.w4 114774928701852850 229342361126636726 130682203396965398 131666691550943614))) (.seq (.seq (.w4 236232021219941058 140959652082555886 112942034242703058 235816259584462706) (.w4 351633076493290610 141944737389283846 132225153177780411 130262945810680042)) (.seq (.w4 70499747045730 124345885579609026 110979504723004490 68893094421662486) (.w4 130401016156458162 348968268450959326 112945255352700482 14285316906618706)))) (.seq (.seq (.seq (.w4 229617200356068990 351636632804332874 245804919107164730 347273074908270522) (.w4 140952926399830574 359805188032368338 352195566812692911 129412482214995566)) (.seq (.w4 90287400317292114 15133465710366626 235816259703082714 235531366099521154) (.w4 6590457796700218 132927470726221725 137159739896958622 13590051779972926))) (.seq (.seq (.w4 141940953547482890 71559551756274 133773033850995794 133493839399161786) (.w4 140951349843657414 348826778143926258 29910790185094254 251575469873758394)) (.seq (.w4 137157416349404182 235246699794992858 11052259007601190 15138164151881534) (.seq (.w4 90283513373854858 235816259870205706 255614917753245634 5419138604925074) (.w4 33147614845675202 348396230425120734 291118941388083122 222583121747447666))))))) (.seq (.seq (.seq (.seq (.seq (.w4 245523903894851230 137157416349401798 347274075525939630 235252510875523630) (.w4 36807185016887846 359799690474229730 80932349313447 16404110059054778)) (.seq (.w4 112952844675907770 131664166202714134 108868124716902154 137157416349405094) (.w4 347274075525939630 235531365922183726 137996528407095354 141944737389281702))) (.seq (.seq (.w4 70026605003974671 141093624987585018 131664277935686502 251572583539746570) (.w4 362335860311919638 137153014005303286 136587653707966450 112522033690512458)) (.seq (.w4 110979504943079978 114351311739096054 129411485968960694 48204528984074222) (.w4 67212714286055426 229620198243241774 251575469744395594 140952960456393414)))) (.seq (.seq (.seq (.w4 339811118881508466 131670930518118206 137157416349411082 130679080947089838) (.w4 108867635089712038 362339644074305166 346532932707618754 68613002621819942)) (.seq (.w4 79026202342001846 98596250721526554 67206512338472530 243979446225669950) (.w4 131666691550940802 133778192008554250 108868124628818806 90294156392867470))) (.seq (.seq (.w4 137995295917280370 15133465576014246 95781495738443762 142788534971469726) (.w4 137297307659077506 130393439740559702 339959574514444046 51159891703038566)) (.seq (.w4 492604835299482 33144698566410866 18939953552228354 243972750682424254) (.seq (.w4 36803306452486134 222301634087161826 131666721644419322 245804919211239178) (.w4 286193979708607510 141656364410146618 321096567779436174 141944814619007518)))))) (.seq (.seq (.seq (.seq (.w4 14885744950185894 342635867523194461 307726656510034466 114490069247790070) (.w4 339814142413963890 137292840898854914 12314957708863526 253406731991318914)) (.seq (.w4 128426400865652346 24981357429591346 15133465710366626 130681615059854246) (.w4 351636632804989174 245520631021640222 235816259672543162 359799690522339386))) (.seq (.seq (.w4 101551724153113094 357688632491313898 39064288908747134 346147926386478786) (.w4 139119512029826778 286053242513457862 131667099613601874 15977890387535894)) (.seq (.w4 351639471585431378 362335860311919638 140951349843660738 317267854521214962) (.w4 117589180250137362 133775000940122078 362335860311919638 137995295631806322)))) (.seq (.seq (.seq (.w4 15977890506146230 359798144529406194 5145089521911799 492746588226990) (.w4 141371385054430126 222301874425628662 225961530332485814 286053242220253114)) (.seq (.w4 108864465198325842 137153014096406158 235534917947687366 359799690727594526) (.w4 106337327035943430 69456061580911354 75226680831576366 140678035402066782))) (.seq (.seq (.w4 338405384615961486 222299228802190486 361070756027761350 137152893747273810) (.w4 224687887652422046 351636632728963590 141659491351599646 359802585521523734)) (.seq (.w4 345693636016547898 291266031224425270 351633024839389042 108867806888663746) (.seq (.w4 362339644074305166 13482793671135170 339674173733539793 130675168235038302) (.w4 235531370319914762 12556978 0 0))))))))
def a4 : List (Nat × Nat) := [(1671,1425427),(95,22107899817520505077945475733676851370677705613331)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 362336023421452669 141659774923509466 132374588014271022 19502489799727646) (.w4 282538640710502190 42433914008962386 70383821457166 353191569946510254)) (.seq (.w4 135604931701310422 272548555177528094 69456654298062414 73122013741518014) (.w4 339398793424084010 130681769771077226 222864605510965494 351636632811542890))) (.seq (.seq (.w4 240457186702072514 133775129697262266 251572583548655894 89020097197837334) (.w4 13444641677711902 141940953547483194 360929257449695218 236232120050846518)) (.seq (.w4 132367939492325006 138000286707681762 74066186294854014 72834349927827358) (.w4 100979588256833094 89016871682647722 108867635089843978 362339644074305166)))) (.seq (.seq (.seq (.w4 348297278468460482 352204539005044397 141234431236834242 137011881371963314) (.w4 349103409441737562 139127895779256370 321102945713979798 224975736467954050)) (.seq (.w4 241023679906912446 240738812002769442 141659783400463046 235246347599023126) (.w4 362332995464930958 222903977590984630 15974149779296113 351643242684160190))) (.seq (.seq (.w4 141659774724679738 132374588014271022 14429940461443614 72835140012549998) (.w4 137995807034378142 101120295646731854 351636632719395298 241161033062357698)) (.seq (.w4 235246347599023126 362332995464930958 119180448673107938 345866563092156273) (.seq (.w4 241023679905998262 240738812002769442 245527146605124294 235247043480063930) (.w4 119138602806743010 345585147482318834 348259263604523422 235246751313629110)))))) (.seq (.seq (.seq (.seq (.w4 235809744237697858 351643595077128130 109856083015280395 69174595199764782) (.w4 359832680098505390 95070267277773713 246363471049722150 362366908485798090)) (.seq (.w4 310266683057443601 69174603780394206 249459304856102898 301111921555482682) (.w4 226522839611018018 51019184276809787 330382896955459326 246649979731776398))) (.seq (.seq (.w4 249466013708917594 136735659145897970 226522839611676958 342073388755429130) (.w4 109848107517151442 69737545123433694 69033861964171182 356842029989138363)) (.seq (.w4 246363471051426102 141659895037888714 226522839611023726 44552677406710303) (.seq (.w4 132511863790703502 249468255772153166 235246846027042754 226379310464175742) (.w4 141975854306886986 252414796414257301 234824899822820366 141975828490689038))))) (.seq (.seq (.seq (.w4 246371953628617649 141937951182363166 226522839494238574 288167208211091395) (.w4 95077640903170994 62984091258262298 299280221147696822 109704878615758766)) (.seq (.w4 232298179124200874 173891249340220922 246649979731776398 362337479369890650) (.w4 225676735418928906 191756281941399838 297417538084870438 95071353811701430))) (.seq (.seq (.w4 104499279518573706 174167622016635666 288168007003867046 301115374717703502) (.w4 351639527584241934 109849309883436347 63230636641298334 300414251362879102)) (.seq (.w4 97890433130761530 174308702981522938 174167622011786062 100284649658978230) (.seq (.w4 226383154389651246 288128460126487882 150807419514852686 225681751771254966) (.w4 77585177430398282 252696675117369246 234824899642858802 113508420266957334))))))) (.seq (.seq (.seq (.seq (.seq (.w4 141941511695305858 225675622869569126 359801245400599707 144753877849152346) (.w4 100284649667889010 104044521025901898 169098220506385318 95641386293595330)) (.seq (.w4 225675622852923058 254111012196387994 301112187915669294 235952255683955867) (.w4 301113227355036506 191904358355277130 150523346073230170 301111492088499354))) (.seq (.seq (.w4 112667272356894990 68611893279690690 252701863442581654 234824899642858802) (.w4 225676026687461910 68894343213976354 81842953396758490 249463054371463714)) (.seq (.w4 246364033656367090 105063070441511914 356842326342043926 300442413710512054) (.seq (.w4 353641226635089 358108096209163042 77626807480034646 68616447124376762) (.w4 109427531281008558 310541586914020398 300408281430566238 173748093963541482))))) (.seq (.seq (.seq (.w4 246227754446554666 174871678725725010 163331200457576634 351641803865656474) (.w4 322079836004191387 81844156075018534 249463054371461978 100284649754798066)) (.seq (.w4 235284809086474510 174588348381072541 235953677272024998 301116650619215130) (.w4 362370761071335694 110134916608756437 85924555564846534 246366142521086870))) (.seq (.seq (.w4 112671417000462538 226526176809524278 68611893418105102 252701863442581654) (.w4 234824899642858802 225680562172926486 97187066752633634 86346235193395118)) (.seq (.w4 336578022259756078 235954072466558082 169242187947643722 262127976713622390) (.seq (.w4 298542862419037338 132372423397281986 130541221094039550 67067265138631022) (.w4 351639527615827258 282813677267881651 132368587974710106 119135643274119026)))))) (.seq (.seq (.seq (.seq (.w4 54255755817589030 77337343720064519 262975708840790310 234968403096440642) (.w4 141937195178203662 260263132982745358 135463803417993226 141520338505892470)) (.seq (.w4 57635439602892806 235954072466556514 245518242962277978 25968113203747674) (.w4 144331630968505582 35259072459641714 243093159433937262 173890278855869758))) (.seq (.seq (.w4 191903083942450062 112671416932704274 301111840137485366 351639519025895718) (.w4 77337343720069663 262975708840790310 234968403096440642 100282347652323854)) (.seq (.w4 124063061749701151 141513655591438742 336577141625266174 173747630121492826) (.seq (.w4 175293899946920678 141940936178602858 100279521625181338 496693927906459) (.w4 229897210563987734 69035841953531822 249465992059749526 191760684378561074))))) (.seq (.seq (.seq (.w4 226523891878662994 246087016958199018 163612722708288366 301110916606136334) (.w4 191903177234032394 191760134450518874 173709577761790222 68754594698959682)) (.seq (.w4 134055784212268966 51165165006068738 45398729884634890 134476798493920478) (.w4 235954012325611450 246366825421673806 226242421215271766 175716142459066638))) (.seq (.seq (.w4 113512637841609274 351636598457049454 69035511235382427 362371469794682222) (.w4 85641139208135597 68893120180717654 104219299237923742 132505142159018650)) (.seq (.w4 169377573769257274 67063056304382294 246790712882824522 351633974242382734) (.seq (.w4 358954170345884579 306458816629115606 115767474187996614 129270379121149878) (.w4 133076484420080534 104819611178306338 0 0))))))))
def a5 : List (Nat × Nat) := [(2498,19),(2556,2372484204627582235271343198388513812588109055322154385438),(1006,159214719824370604712199319109246413784941106055505254895483355166),(1005,8929278093848485314706),(846,1471358865016779596081340154609572151260629263399176617988),(2134,12153848371834334472868624849976587737105973433887095775682590),(1008,116668942552185677552394286),(1671,594274392832034784686661304366),(806,57450358140870307369191978249267233768110296865201918268247343657998839062540),(2574,62266099906754467069026442),(744,14082128860206003044582753858982333589091823655220257159709891620514543770843766029263830226439340039)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 150805525434272673 79171990697350026 130545078111901006 77584739342948646) (.w4 252414920967784350 144189751169588238 104786222156290578 104821865993672974)) (.seq (.w4 97041150689355677 104499687571918034 167410229637352338 132505137732326090) (.w4 223005471850176326 233983227837485898 362336182339700938 174871678704617002))) (.seq (.seq (.w4 163331200457576634 100279521466321826 191863580004781690 176566236746029914) (.w4 113507982097060738 51165164892687998 356841286978043918 69739529429260678)) (.seq (.w4 249468255567945726 191760113020115506 226383759999179610 173465867357985054) (.w4 173604667740066622 28467356024250734 225255317395015306 51158968439216394)))) (.seq (.seq (.seq (.w4 45389216532070406 351639523321387398 33285960047694387 8937889250083122) (.w4 233420252096701578 76917029710928326 100700823398713438 81841355712827086)) (.seq (.w4 252697598790411802 246227745863048162 301115057117269742 69033849091722426) (.w4 75929964533188766 69457302789359526 115908211676350386 191903178266838974))) (.seq (.seq (.w4 47646552736734042 50596515422906122 176703005687743922 351639523321385514) (.w4 100701669537909651 82124282432655054 353894887758170390 135463013070219006)) (.seq (.w4 82686811416635294 69174603747626170 69033861964173038 246366829786243070) (.seq (.w4 191764017195850582 11794467893352742 273806705593222925 135461475399304902) (.w4 356844083039899378 115908040081088746 69174603747626170 69596803388345474)))))) (.seq (.seq (.seq (.seq (.w4 301115469434128298 252419886088918346 351637981381464614 319130503544474327) (.w4 42152250051724402 40602767538454546 213045469972258 53833148284995326)) (.seq (.w4 225676735182866290 226242421215796906 167514757568732006 132505142099511962) (.w4 69175505871375262 355191805640906 47218984603164966 135469185049628398))) (.seq (.seq (.w4 351212521864898462 246785146647940698 44546393745462606 172901379736540038) (.w4 301108215118238602 226520971187657246 329502004642912546 327714330528514618)) (.seq (.w4 276207364682744982 44550925044095834 173886486340772526 11755911914394142) (.w4 191761736549734670 232252400189380902 503471146471178 229896815426997470)))) (.seq (.seq (.seq (.w4 288167620362307514 246227754437645646 164175668365695826 113513973452053650) (.w4 226242399632821154 351639527584241954 232291358768791887 41308555523984594)) (.seq (.w4 192038676037697670 252420199640008854 145315878523706382 234824899649409042) (.w4 225679471043615246 66322901418449190 58908034178940934 135465186275558430))) (.seq (.seq (.w4 137011902889792290 351221202140604318 69457448831225054 134478108309260222) (.w4 288162114153809842 175715738801609650 235951748772466694 245521850808081386)) (.seq (.w4 95634865400162058 280702919995363126 358111798562063390 69737794269285778) (.seq (.w4 109426753775142814 48767096975065098 301117238908620526 251294449879289862) (.w4 245521850808212486 226944562450865834 246225585488597538 59604333282436874))))))) (.seq (.seq (.seq (.seq (.seq (.w4 133358148441153206 63967217993060082 296466016871583334 351210417223444298) (.w4 45389220933339438 115763600065759158 134477090442513622 150804352810559390)) (.seq (.w4 191902486923648682 245521850808076450 55528449135811418 174871670236579054) (.w4 175152208887485230 301108215118107522 130537218158434846 132512382255081226))) (.seq (.seq (.w4 357012720655462 232288665539518758 115767474188001798 129278101209942466) (.w4 173882526279996310 175997505719702406 191903083942581146 130120623622789638)) (.seq (.w4 226526176712009786 255836300644522254 73256222837377181 137440446208482310) (.w4 234686898139369474 249742656878877798 85225708516187067 95492479715444894)))) (.seq (.seq (.seq (.w4 356845066579021006 135463876277895910 226805388259827526 245522404785592514) (.w4 44404372278156122 150664753519596406 163331217666150406 113505143109786554)) (.seq (.w4 104824975549991842 229896252791129357 358955098081532362 69457487511234462) (.w4 249459322035701694 226381075593893198 246368466147416350 156997498180279126))) (.seq (.seq (.w4 301112110648856986 4154952541644554 11790228663501218 496715162917321) (.w4 229898224176277406 288162131394103230 235952255647950906 226242421164675350)) (.seq (.w4 138143034114251022 246227745771032866 249784588578003802 130537484351639834) (.seq (.w4 97888082491575966 173181523157131890 273806804417155263 299285108936344762) (.w4 295903483542831278 6968264741687954 329122671730294826 226239599437352574)))))) (.seq (.seq (.seq (.seq (.w4 150524063265002298 351633974246709518 150803133063799123 212865300373826) (.w4 300130221077766486 174590177961117178 274371914819767910 355863142679121674)) (.seq (.w4 114633207666641970 69174603747625886 249459304856094642 251857412790624622) (.w4 174307779674053618 44548725896712374 251012197623073570 95077709523429130))) (.seq (.seq (.w4 97892056488939710 250305804260671494 70588223758075302 86345715662264778) (.w4 301111840142200586 144190537045449718 133072606072214362 251012197623073570)) (.seq (.w4 246790712834985586 104360934521640270 95495489432554674 7256018705911998) (.seq (.w4 134481685994864654 105345194840759906 70863526642518726 82685376859146158) (.w4 81846376485685542 100283266629965134 251716675457977982 173184383705881902))))) (.seq (.seq (.seq (.w4 112946428035010562 44551075348812626 66218926613440266 34693652806574482) (.w4 129272711005668858 225677894904385334 61011622211066846 47641686410331098)) (.seq (.w4 299424165894000430 136588762610999298 352487457347801950 66360627172543582) (.w4 307581782948251406 174732500458741350 126740995406369310 241578005507804346))) (.seq (.seq (.w4 73299778162072278 52854801700423525 298857656629402526 55241089881801274) (.w4 134476905869542562 274375389597080238 262836448892619294 163190428637794014)) (.seq (.w4 69033849121477466 249459287675308974 251857395696209922 67352024715470602) (.seq (.w4 45111688787329030 342210219093330694 241583275493493854 129275756326756374) (.w4 222161652358910818 2199 0 0))))))))
def a6 : List (Nat × Nat) := [(1164,22655304983299692702726419703004402921636872175638),(740,4543690586391943275273607084351534),(456,18635562143449246153186014811042419908725520285703),(744,104501592688157518596052349385149420681165731837966590818673369100),(806,62267206765450882202320926),(1774,280421584337908160478755627087948232769564),(83,23204014862478476687546701013911579408479023251473),(1071,40924554951357582899723471016804579764818919407633),(2132,830048586563881638218306060512594587007193055650547244064785539741137559636508678),(1817,5715333530718675930869633813856464962407898700281496104865605966964596748),(647,23478202550556369430957105270413641155136247275526),(675,114852638899396574819344413),(520,7012922512024332492909352316089437858958445880600417705144674722439634950),(549,81239895836488302446706795588815860687210675634553487332050125821177477187984157867725029948616097402282895665576230487125491719)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 172193448798652449 114633207656685146 69033827604301726 251853822353677234) (.w4 144190536997345566 225677873410020186 77381165240622046 99292400538947057)) (.seq (.w4 274372894058548486 289295019309734530 135469184958530878 163194306952108718) (.w4 174588799394582530 77803377874375506 332073267081972633 169101196920031898))) (.seq (.seq (.w4 263400330670834406 229896072355840206 130541268332125426 173184383815590254) (.w4 251012197624123394 97647363752002802 126039532687790789 243131383670310206)) (.seq (.w4 125053631771909362 68893111632989714 77760441118826082 246644409157881434) (.w4 172616889673520462 251577449639255142 226239599437356018 144190536997344058)))) (.seq (.seq (.seq (.w4 174025351202804570 351633974246709518 60737591679813783 351634661423253026) (.w4 129692960937642147 77732018136748894 263962318428374878 174310283532371450)) (.seq (.w4 262837303347315954 251012197613768414 98174840546633482 132513791245127258) (.w4 298582108633506402 270291674337714514 75232526502135674 130537080687757594))) (.seq (.seq (.w4 163190450111188702 87753270840988506 69175114861054878 68613285915068330) (.w4 241724008675477402 69457302981775086 240316938901194674 69596816255949810)) (.seq (.w4 251012197596076978 321770243171359734 132645085228770238 34694692420519694) (.seq (.w4 294779997353870666 275926108872576602 94648256835164822 8940900026618654) (.w4 133919741328033826 163190450160736542 69174998926693210 94086741229635498)))))) (.seq (.seq (.seq (.seq (.w4 69457302981775086 240316938901194674 112943923970645950 69738962620060498) (.w4 251854135838181306 351640274940138282 174588799323113507 172616765205186338)) (.seq (.w4 286337753972023634 72277425604463666 69174569388148662 69033827604694962) (.w4 77337477027535794 174307972900783346 174027219525373954 130540907590914918))) (.seq (.seq (.w4 251012987858395502 14707426397330422 89307403822661750 169241938734680798) (.w4 175438043445797830 137011889962161022 355859998763064950 57496604890177114)) (.seq (.w4 175297314217330350 114633877854032418 249459304855701806 144333954544376610) (.w4 351637904001407990 25975513539716027 253116559904411318 247492214186249850)))) (.seq (.seq (.seq (.w4 287456322119605102 68618714807866230 69175114865772442 173747887817689002) (.w4 351640300634184670 129698896434465155 232297663783052422 287043863644144962)) (.seq (.w4 301112028959409114 225821729102434310 175296038764091670 282084075341421386) (.w4 241724743118032586 250868676938373842 175573961906266134 37092757063280610))) (.seq (.seq (.w4 273392391733449518 105204625034250626 126736313836439854 69315324055324598) (.w4 57493203235178394 245806705689041842 244397540014496582 175293843988881386)) (.seq (.w4 144330892232299374 300127678390932338 301111839932088438 262834945581321886) (.seq (.w4 300168609276563166 85678647088189717 300127523818639757 11787123513297282) (.w4 358955098081528721 69457487511234462 249459322035701694 246087012664022350))))))) (.seq (.seq (.seq (.seq (.seq (.w4 191764017101345670 50596515509016870 134481759181145522 109856499885215498) (.w4 69315341235981534 246366829786236858 144050113108056918 226244701775401498)) (.seq (.w4 351639527584241954 112671339644232019 83676049994227710 44972642584595234) (.w4 6834875663451454 226239496154849794 298479759635054690 191903083876782986))) (.seq (.seq (.w4 75340704830922770 359797895187598986 75931227522016794 112663857756310750) (.w4 69174603747100598 69596786147794942 251153661137061802 308962581725649458)) (.seq (.w4 69173809421946614 356849052260433926 327714330605061610 192043099650983062) (.w4 246227754259121706 144752941462133586 104783061105315850 130537201152362826)))) (.seq (.seq (.seq (.w4 3454977025319278 11762543392658762 212439014942474 53273252052935246) (.w4 291967008755230654 105204504610808930 68893120120685718 69315766679570334)) (.seq (.w4 44263634516117410 174310889307708250 174027219525373954 173885498498814822) (.w4 225679471211257866 130541199767836966 297000093033499802 45391819282251982))) (.seq (.seq (.w4 134478108458951002 226805972312854142 94936972076623626 310263758252083790) (.w4 130397326697237174 314337371679952586 91268271946531018 68892557573032650)) (.seq (.w4 48772628623067070 86345797135436842 141522499081801482 133070355477897562) (.seq (.w4 163329319407914622 175293831133205378 251153562244547822 223006043031280178) (.w4 246366829765269806 271104755953374058 69181772090117874 356839912570028358)))))) (.seq (.seq (.seq (.seq (.w4 307448059267450118 226805972360170626 129270850409834250 304634872867656574) (.w4 51020837779996998 109705153709672366 141522499081801482 226948367741558010)) (.seq (.w4 282114151804115246 11760769457786510 175152788689328670 173320770430898182) (.w4 246227745733677934 251434723693370202 174873822013758470 329082631151230986))) (.seq (.seq (.w4 246364171176968274 351641421638341482 104218663764664331 288586920794069946) (.w4 256045483716185242 307163534893584054 211318839256014 174586308201356622)) (.seq (.w4 241583275593506306 355862395207097038 3454972746209886 82693318231263562) (.seq (.w4 105203873212598190 69738008966662046 298439700477708218 133919741173502810) (.w4 251857395696209922 42542608098331426 352026297047266 232290108648526014))))) (.seq (.seq (.seq (.w4 38219370237072018 6967676105852766 75372980349108230 131100966914426362) (.w4 255792878476923742 135464013813059174 357975944452578330 100280161564042746)) (.seq (.w4 251577449639251654 3454977130306546 112947119440335718 329115976023348050) (.w4 69174998926691230 68752365518784426 249459313445899314 163190437342942542))) (.seq (.seq (.w4 144189643726195074 351640300733536526 77342974418129179 83671050318057654) (.w4 225677388135600954 133919741200243678 10907389583198359 129277826391411454)) (.seq (.w4 63965538585875298 241724008771815810 68612736282467290 130395779503196058) (.seq (.w4 137012014713346726 306880084201509730 66649266031757966 492660706445070) (.w4 52567064661524482 1321825011170 0 0))))))))
def a7 : List (Nat × Nat) := [(693,105324997957049329756298988069542282094138168567372222352639229959),(552,63473212974268865069950809387305639942),(2267,3089871726895863572795304404279931845336595629397431091246),(1920,64306536349911103320982996119019069627),(608,7527172397666952134684),(83,2832521345184476672826075587441620692112752657),(740,554659404695935349590592167982),(2132,510092051792345748079708209198),(2286,815630956959895905300496409111949068973411373158805686003051489132574),(2120,4137893843628893189028523182006279),(2552,39881018555057957861351588423595696145),(2004,12153848359861530338687191790226263725639778311625221721866270),(2050,2832521345517392173772790651112253345761574929),(1094,1557170383945505191015485707502256692422163822405409292305),(549,12756339785281487180946525734426099094020321265455284512497670),(703,1766035720564413475694285813676099501674362679173262988564887528218636),(307,85977559681421526764992519424256070911647991901546169400925314316733703213869500471304859162354355034214080411624664128018284555)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 53269751432545485 246509302425388194 51024355657718682 240312282876544262) (.w4 226242760413748186 174308359505385762 126740995391293770 105203379291490606)) (.seq (.w4 85639034458408862 133351550226507530 292812717797738774 99017643091896254) (.w4 109850310663800982 69457448828471598 249459304855832494 44552522849129806))) (.seq (.seq (.w4 144190876214955146 173182790310498846 301114743319499150 133919741256073550) (.w4 351641421719996802 94929997929419035 274934748721386262 135463777734955902)) (.seq (.w4 284789598616362614 169241938899180506 132505137732329418 114633323608869806) (.w4 300975444723697670 6826109699557278 2885120723060634 247073343351888818)))) (.seq (.seq (.seq (.w4 83671883766111098 173323557864674122 163331200457576850 251012996405465370) (.w4 301111839929344010 69738961322878730 296467653233551262 134478073990029830)) (.seq (.w4 86353132918054923 78324473254709986 191903177271773158 144753877951388506) (.w4 58056246820181322 330385366406341190 145173225476130674 82691901164561578))) (.seq (.seq (.w4 69174578019895334 135470722539261138 4715966693710282 246362667909454010) (.w4 145315878624893782 233842507568975882 191761736549731966 351633974090602790)) (.seq (.w4 89300498390616387 172060987919241882 133208868179740646 299420928532878030) (.seq (.w4 67063056273179962 63966951596299158 351845868576610 50737417264499898) (.w4 109711961080923562 141522499081801482 246788574031585290 288869551266667362)))))) (.seq (.seq (.seq (.seq (.w4 44545960153914290 235949579930509674 226383154459909090 301013034406712650) (.w4 131380840132977241 43703102853253443 319267100470480046 83392229646606566)) (.seq (.w4 291967008755221994 105204504610807578 72272198595578158 41306549806500090) (.w4 68611628024397958 55530983115917230 68752378623887690 246362324197509018))) (.seq (.seq (.w4 144190876366216022 174730902682407454 300972425412154170 225679466948531530) (.w4 235243070696134950 301013034301460094 114923049196653789 112669741890866954)) (.seq (.w4 105947847508560994 169241938698903193 275608097579401958 53977935805483646) (.w4 172341964454044926 133352929919436430 67071495945783122 57774768397161342)))) (.seq (.seq (.seq (.w4 114630695003299682 69174032499936158 135463180514433482 105909278911306494) (.w4 223005368770828594 251438052291450190 245521850806901298 83675946806877018)) (.seq (.w4 175012416203326702 175152208908587882 113513969298248578 11760769481775646) (.w4 130958532076218122 253118870407023406 251857395720331842 82686772764805450))) (.seq (.seq (.w4 68612895039358894 68752365518784410 53270597523510123 42856040771160226) (.w4 70375248174694 351639518831247838 129270417565982827 288304913218474850)) (.seq (.w4 319124310298270570 273387839031811670 174734781207349526 174024457871757854) (.seq (.w4 69174998937964942 68613285915068330 69739155767101338 295875554631288762) (.w4 333199982974280654 1337214483105630 273814170246381574 174310287993671294))))))) (.seq (.seq (.seq (.seq (.seq (.w4 262837303287547122 351636615628001822 52848698613474559 20056966892690598) (.w4 356138711967403726 76493270131642766 124766843682496138 114216840671333978)) (.seq (.w4 322507687890586698 53278259937090462 333203066793821730 174870330315440590) (.w4 78609543249468114 301115104218778722 174733273576443542 173180032941625346))) (.seq (.seq (.w4 44548240622292106 82686665392195834 105203379291491810 329114713219467166) (.w4 225677542717070638 257876432775355358 94508240901839822 299569113591255826)) (.seq (.w4 351845922178734 248479627093542306 301111840205642186 174308359467375918) (.w4 69174681067654046 251854135838181290 307061675455879746 219462135258445)))) (.seq (.seq (.seq (.w4 226237267079004162 248902147767117578 307023423541320614 133349902100930138) (.w4 51017350328158026 308433294805769118 53833951256323022 78466477900763946)) (.seq (.w4 114212605833973350 238628784854214166 289014871565212226 130544064233547006) (.w4 251716675299909998 174732500372757806 173180032941625886 44548240622292106))) (.seq (.seq (.w4 82686772726925562 69457302789621678 225676963004090290 333241919263677406) (.w4 7248498209006081 45251103268732938 78608903238386954 131385693262253154)) (.seq (.w4 308472121308285258 167277450722871865 321664671714186002 169098044375370498) (.seq (.w4 51021143000416266 172616172539675962 252984987826328414 129691990126304274) (.w4 343051113358233398 238627698174010582 289014871565212294 131387634583806526)))))) (.seq (.seq (.seq (.seq (.w4 226383154413902830 83673756296221542 158123878999462714 114632889806423282) (.w4 69033849131175166 109847699226823234 144193169714120630 246790871908817166)) (.seq (.w4 275750093796484350 312651734366758758 99157431343061978 333199978676818630) (.w4 68611993112480686 249459304855046062 83672837255799150 225677388135600954))) (.seq (.seq (.w4 121247817208404958 71145443990505922 331651935178525442 241583279669977950) (.w4 44973583956901890 306462896848962826 130541268332121186 174310283610366318)) (.seq (.w4 44548725952809290 245101223098124466 70976292325235554 80011416131538294) (.seq (.w4 169099118143670246 51017350272853202 107039688415844990 301111840142200586) (.w4 163192026437193366 251012197624123394 262833115921321586 16264526893780702))))) (.seq (.seq (.seq (.w4 171744269242270178 28644135504649878 91278000287319690 69738245224074458) (.w4 241724017215473590 289289246753754166 172196717477173878 274370875643043479)) (.seq (.w4 306315154170125974 100699973127704206 356138711883124430 114493672776075514) (.w4 68893111597074730 308428372784389730 251857412788265326 83672837183970290))) (.seq (.seq (.w4 44548725896713018 225677388046469146 191903053876370398 308465477008958718) (.w4 110694065545479633 52849609187723682 69456044524903130 80996883660079118)) (.seq (.w4 80013396087473418 111537721834674566 251009320054886126 351640141796678642) (.seq (.w4 70724494246314819 86210539988657274 251012987959577570 70758162487905906) (.w4 278344613478604517 0 0 0))))))))
def a8 : List (Nat × Nat) := [(83,345766765769589437600839305107619713368081),(2050,306290521922471453345570266542116451229703),(1094,601690343180837854639529466138823236870188),(592,191722073214727590543301286486638708984417878571368205924168712204),(752,2509131956752122901395844531102785357218439173),(2138,345766765810228536837498588544780202131473),(1242,526794492993649254149286130809425114578974),(2074,14514007960952492864664462432947079812343936753929856965763078),(702,502290671424781170857024037014328251088907),(2291,13577380161132188983376),(2367,190084275383955104960609193562750491438083244734791697),(504,11802287753553020720108931262671259887412403507107804886474764),(2176,713258427573512129437457319453585976688647),(1957,62667433144667066152839042396248385502908120527857065253552633649086409124958322603376662),(2191,190084275383955104960609131660609891400875832988803084),(208,3673275276098296183225540353218825704999756091888478031889954050218885419988165165063),(502,2698710070672772931340218889335684197916967051),(1977,5776236032315471215663751779827061981597286407)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 171770111042592485 112240425470727010 328554108329336470 70728939526883578) (.w4 133351843335970390 356138711883125546 75930394079727026 99150456356407206)) (.seq (.w4 3595757570298566 245242562021887606 333198230800500914 144190876214955146) (.w4 174730902682407454 225679466884961082 251568619187282286 262834941287144414))) (.seq (.seq (.w4 262873175131754206 175573961743345149 285071155200205694 244398261483806682) (.w4 287456322166791158 144331643923927882 225718478206079522 171916101245411749)) (.seq (.w4 144335483703074394 69033849091723666 268994754318370502 171913653168048762) (.w4 358679717678490526 78466421887274454 144331656855490194 69176291714077074)))) (.seq (.seq (.seq (.w4 68470881967474602 175572140649548322 51017350296966010 245804919108737482) (.w4 349806053263741814 287180009779567778 175577741457431574 343051113359674982)) (.seq (.w4 238909168822591094 225681266598159866 69456418068827186 69314967565174702) (.w4 287463932795357098 173742982837902114 158264595070784374 163331217666150406))) (.seq (.seq (.w4 300974779156602158 11797495905976654 45115653095889285 66357732261299306) (.w4 336297552091875150 34695598471191110 301112028959409862 134479989603241690)) (.seq (.w4 351639811034254426 51583014794732887 132513435826197190 51620793323295574) (.seq (.w4 8937442582528053 229901608874737798 211172846543406 334889021868541790) (.w4 174451347456591498 174588799560518822 111116063248295254 68470899125194258)))))) (.seq (.seq (.seq (.seq (.w4 172194617190057898 100701669618029354 81841355716234018 174307779674055022) (.w4 174727286387186514 112663754725333606 82544854274871694 236376503759342774)) (.seq (.w4 63552263098705674 20064152324211814 313211303988233106 33471069061719178) (.w4 66506849227048781 359744610043654 45248689550198542 312796083748274178))) (.seq (.seq (.w4 33432075035550242 174586900913521626 246227745790300702 172619844652566058) (.w4 236941780738483978 136730415192935590 273387826057257658 174730417313489262)) (.seq (.w4 69176343364309802 68470881994737578 11479363386383551 492591983953690) (.w4 313359033694487814 174586900913521626 313397933333352726 316309379849979345)))) (.seq (.seq (.seq (.w4 50737468998886182 7670525985751042 133211062987723462 129277603046303186) (.w4 14714298402410286 121675459415712322 68470899125194258 133778192064776106)) (.seq (.w4 246084817858269462 44408009829718870 351639811034256214 317859682754272447) (.w4 113928218752522830 126734123296694510 45389220953919066 115622862804289454))) (.seq (.seq (.w4 241301345336364750 249887105187383570 79453637484420018 133780172077469330) (.w4 246084817840574742 111257088548340974 82549733285366914 258607237346036806)) (.seq (.w4 329082807244888638 336338143980748882 336297548031659077 153901423693077338) (.seq (.w4 130541216801564730 110270740628409415 28218116668886670 77058368355771114) (.w4 262413613513252058 100278533663036190 223286830814138062 28922719111321902))))))) (.seq (.seq (.seq (.seq (.seq (.w4 67071495889946450 51017350328157254 98173921405544202 280706248552025198) (.w4 262413072457600710 635348112572666 51301247681495050 232288712801060266)) (.seq (.w4 307443412104317998 68616799311567154 249605625969841482 261569416326876938) (.w4 301111840255839302 163189814442007098 246227745790300162 173886482047764010))) (.seq (.seq (.w4 174553044714199598 124201626172458866 110980385221186246 81841368541104094) (.w4 174308359504857890 158120988480704238 132083731893951022 65939583007008006)) (.seq (.w4 261421703605192526 298162095093125830 67062471960239798 55525339497436002) (.w4 307445014227129174 494348637504970 353873152509194 226806891572036870)))) (.seq (.seq (.seq (.w4 246366829765268326 235810981285532190 123751415939406678 95634630292473790) (.w4 129272706994605118 172194114507808899 258927126527806254 297172367089672465)) (.seq (.w4 81841364245875606 292806399713156286 296613553179267254 172622958584598318) (.w4 163189814419333194 44408009829718870 106752780300522326 240595561844115662))) (.seq (.seq (.w4 237785390644403262 144192688893663806 494348635937338 353873103619338) (.w4 174307483383432454 191902486941473326 38183920667532122 248051822594949942)) (.seq (.w4 336687235512337874 98732603262699610 58485972136428574 34693712936370478) (.seq (.w4 274797846849588934 67071495686528694 163189943424193378 174167974093331286) (.w4 494194018026066 66499637981021450 174310395199291402 167269419203107666)))))) (.seq (.seq (.seq (.seq (.w4 126596043354908426 99293461359037338 95491560643038486 26111397714924178) (.w4 6122529690944226 130400423562649850 45387855033737290 307448059365366854)) (.seq (.w4 130541276922061366 133778196299325806 44410187488759810 153901423844332374) (.w4 130118939788646958 191902491218483394 270963726407244634 133357336537531354))) (.seq (.seq (.w4 67062858765508134 163190450093232994 351634162991567706 122797167527625447) (.w4 250163026714888338 78184998637740058 263111025910943166 69456078757496534)) (.seq (.w4 115198902156593062 100701166981024962 327013241616534306 46091795896143450) (.seq (.w4 51298825243527010 253968556641027498 135469236659231178 236237063408523958) (.w4 153901269036898878 246084817840575006 235810993992964950 226946121520715970))))) (.seq (.seq (.seq (.w4 79168906972669007 243133595665370770 174307779669336430 246366829765139282) (.w4 132082748368070410 57210418471043810 72393874800646 55528453482547014)) (.seq (.w4 301848005948277998 132082749168879193 20625968460138238 66639207179159314) (.w4 25966681875253086 259731256262856362 211121278616138 75225357940494518))) (.seq (.seq (.w4 65936396070618174 79172862627349078 158122551873309474 130113163098395482) (.w4 226805976837588850 191902491236438558 47363497078889306 174167969796129958)) (.seq (.w4 66218406965257994 9219364471774742 232288502564328234 314057193515188966) (.seq (.w4 163189814457345198 55528453430645594 226803777547998054 351640133174761778) (.w4 92819172032553695 86477218 0 0))))))))
def a9 : List (Nat × Nat) := [(83,42207857149608085644363470665733619729),(237,103676128431771138908481786714135234981125179834078346170889093124),(2389,5976898218213284880390),(547,1010234335991045430852390666376),(1994,1196452132436172776541059516085648822904030942750684918034431717163038),(785,12756542090408774171777774778935000414375041782720628273692689),(2080,189339549268162537095120537558871452569504461321994286),(1839,34896184058173485597772117774119982706592087343150),(2066,104501592804638405770101605478859087123282782200687432980525989905),(185,9801335894426114151717073171665117562480976959916357074480120727366647838),(2323,470634691629228658792107448409287117636619577067352713291122977070288532981030917),(149,86624868272907746721430311411853311011727180409723425957782464247663108898821),(2231,51476810418923915701688979191487201797949986109153060896630790305751815738132720731275281),(659,2660732548947923735908242046162355215413385062864930308140)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 117876586558459377 90146396479883658 264378548306644662 100277876463705394) (.w4 111960617041465030 34129641962506223 314620457274381074 65521175714665310)) (.seq (.w4 223427576892035942 51017350328160046 50735866754302734 314655400811497110) (.w4 349381066105494745 130958528714834338 354590878898098359 37089583214299730))) (.seq (.seq (.w4 46091796164841166 174734780923445266 226805276657913858 117871487565140778) (.w4 52540664698047238 21464066870019930 34411108342498798 232288502600504006)) (.seq (.w4 172625324925461230 69738210853980142 243131787274552682 111966359525857910) (.w4 90568390127586906 97183103434164526 258325770934356894 236237063408526414)))) (.seq (.seq (.seq (.w4 174307779669331674 174727286387055442 153901423844332374 223427894568229422) (.w4 246366829765269806 26081600475570250 163194500320396650 55528453430645594)) (.seq (.w4 26148914307994470 357167394790589 317434785893781094 243131027199564858) (.w4 144190382435803502 90610489324147546 288028690984010057 48766985010610438))) (.seq (.seq (.w4 256640077825640974 114633207675168318 135467716018899658 174586901164393190) (.w4 153901269036900718 246084817840575006 235810993992964950 90610489315891502)) (.seq (.w4 109426891447802485 87471022693877670 129270413263571366 132505137865493006) (.seq (.w4 233983227876941638 290844235570548346 191902370959399218 44412940503423474) (.w4 144190876366472746 173886499227111966 236235070702555414 312194308642242894)))))) (.seq (.seq (.seq (.seq (.w4 28359575930768102 197816514979503362 198797786307958270 275783537313907258) (.w4 200486649159029554 203020005451044442 205694095041566370 206960779718104802)) (.seq (.w4 209212635332810502 211182629459662666 212449245381465574 213575128109487570) (.w4 214841744031028670 216108364247405998 217515713362466202 218079260386204238))) (.seq (.seq (.w4 218637193859370150 49752731626051498 296610946137392042 218776440681075606) (.w4 45248788578637846 254812986057753866 211325445781789366 293371162175280498)) (.seq (.w4 134483562956917890 192887438730926694 255086700059887534 284089677702829410) (.seq (.w4 197111534922962322 215545332721325398 176137375608149858 176560167910183198) (.w4 247351987904124718 225961534648818510 226102233482205458 199926791412845638))))) (.seq (.seq (.seq (.w4 133778196299323950 158089486197391694 199887253043616578 11758776642898250) (.w4 173466447129646643 199953145430218290 39759322105061833 212109166707274)) (.seq (.w4 37086125686720350 295483611816726190 347137358128817890 134478756909490246) (.w4 82686583808659210 110419526934532958 114634131040438174 172615588339975878))) (.seq (.seq (.w4 69033849118205558 153899688584486814 111261353409057634 158121121745281046) (.w4 301115542314490802 304317652046122002 492591983953690 63649752142906630)) (.seq (.w4 332494341599723526 351639630714446354 335449309165554759 70379527669590) (.seq (.w4 230178088557152026 134478756999403870 335493719062814742 333057209725028017) (.w4 229902210173313474 305582644576715890 332602575808693626 306888579574335058))))))) (.seq (.seq (.seq (.seq (.seq (.w4 131946100699372446 75227076221673134 60166790309679902 215175748584302) (.w4 268184670977982466 130403520210213170 172616391368449322 174453112948074470)) (.seq (.w4 122233092147057506 129693093873781826 68611653857119834 68470912201590702) (.w4 106330567750256554 289013123436318446 236375821075811966 251857412790619866))) (.seq (.seq (.w4 174730288441138162 112947153856434718 351639811020753226 110982081854872875) (.w4 355857258368928978 82658577507486498 241296921416371642 321939004046249678)) (.seq (.w4 50737881307219322 63122702705165694 229901716156782890 172616391368442994) (.w4 134478065369032230 133915802756653422 174307779674053618 72976358487428234)))) (.seq (.seq (.seq (.w4 174586900955861390 191903092522292070 79167333949482762 63544901264444194) (.w4 285352286568775682 281371162309892862 494348865831102 228638291465930526)) (.seq (.w4 172616391368443474 82692145790125646 135463180533435402 246652273333574262) (.w4 133778192064779598 144190537068908254 72974941175485274 174586900955861390))) (.seq (.seq (.w4 321979385364812646 305897636203405841 215175760250718 226802549432459186) (.w4 290668340576590130 69175784910429746 133918933792394454 61014968188902386)) (.seq (.w4 111255405078979906 108726923432496878 112947153874129766 235810487203072330) (.seq (.w4 213130242132946 351640034498257426 81702705618132051 133349901983613174) (.w4 11339467428921350 270998823478821202 255093687747412230 135746575352923098)))))) (.seq (.seq (.seq (.seq (.w4 108440758341797454 226939404272601006 221597980999096622 236233202173813694) (.w4 153904120895311578 174307779674051430 304067477575634058 174170658464140242)) (.seq (.w4 153940817190785422 109574320314980981 117172379445823398 304068040258817134) (.w4 83676453451664338 158123853286674434 133778192003965294 11757681379974126))) (.seq (.seq (.w4 275073716802067755 32443996247098398 34691801647743886 162908330770237126) (.w4 265648892165689910 82687378530443226 238205811935217582 164075458260572962)) (.seq (.w4 223985724962439341 7248957801306918 32722975785158418 60587490884648974) (.seq (.w4 34692063666046642 177126811684767402 233559142731682726 232153601872697834) (.w4 251853822194815542 247072166491921274 351636718727404402 257343507804230455))))) (.seq (.seq (.seq (.w4 176806481226965358 346430337818759990 129271340970220818 274229107100684086) (.w4 284789920580831130 301115125667400794 108727395832764990 261880728398666530)) (.seq (.w4 96478067383798469 100278086916841098 105062919990644422 110271294679354570) (.w4 145034369180043910 271280809838841666 164033934314513542 57773089327484902))) (.seq (.seq (.w4 51017350296962842 234683208669927882 330388428875700758 225961538925173574) (.w4 226102280677032194 144891291081049410 81953163581919262 34694314306898722)) (.seq (.w4 243268277235287982 301112286862318282 112949335775976434 336296650312587798) (.seq (.w4 137403733993921358 14709724066949026 242561248017321654 132225900726517962) (.w4 332496906 0 0 0))))))))
def a10 : List (Nat × Nat) := [(507,517462844900520038462133708360138346839634647274179021217645975991657802296185544069591072798),(2420,1257824460501580217728605102253),(185,190088385812708606730191893043584369638927441718394885),(2218,10304097980428428630295069502955644),(1125,7600959373961924558878),(1420,2832521348674349228581173152599643008429965329),(284,6876360816107954568544169136455684),(785,2072029763824049063519821442269941367912320031986353979396),(2383,7013023626223403172861978110603353407819412661055919987028626106313097246),(1483,1544941092518124759254189087340037615216441650145881505796),(1095,2341915110740301922965292916149735221853218014438332022789),(2441,2698700543099049540361120868633415355519459470),(403,8397467279626804863709003379728414),(404,12656120717369623301110942346323163346766035690588389608226850),(2384,7012922512435859337840666260303648993101464924849775256477235144472903685),(2160,2832524073426155121937986598900825106525970574),(47,104500839515641288017906952927447334060504732505070028660517617669),(1812,1483618830074881217989041427723807982475275932241299669026),(1866,2832521348673700161761479753850152918844686353),(1166,5152296606181764780750822957457454),(1860,104501592804638407049261241891316134145664033679268233006461206545),(1165,319899822595041187236830908002042312310814),(2039,56997714072493914575869122195461000013898443576985239948290100355245799612433),(2536,292881351383417121628038845462734536433390401672614751188868483932639181779271707801565824840782189789192)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 107595367105767197 135463408223721930 83112850903730462 84375412184255398) (.w4 105063208781940738 114915674737018814 129270799957822646 144893460085415902)) (.seq (.w4 234968403096965154 112949825460969454 236375821075811966 108727391537794778) (.w4 247494331494503986 247072166492051734 286902115868581162 301112110648988014))) (.seq (.seq (.w4 245907832095185902 199925618895030602 245974304122804798 163048776425873361) (.w4 251576277220660038 236375821075813938 288975350367846734 244398141263257562)) (.seq (.w4 144612762349146962 21572434570584430 269592213102199334 61010755666780442) (.w4 144190536997209970 246368487640470362 298198284586124002 298156314321561425)))) (.seq (.seq (.seq (.w4 69033849090024994 82125592465447858 258607237316290442 301111840255844998) (.w4 174307779644427994 78605991249643850 236373024918932610 52398630221847098)) (.seq (.w4 65796788027202442 59603118864008182 318701964634424074 53136843898553946) (.w4 163190445717398702 55528453430645594 52148554499036006 52189154837464542))) (.seq (.seq (.w4 258890606569392221 144188054419999534 169069350866061642 318563348628186438) (.w4 75339987482775162 100701669448032386 335731776071605942 110698227368794702)) (.seq (.w4 75789652285918390 80574675311069094 52147184455722834 36100645441307986) (.seq (.w4 492591946729242 254665870348059902 307448059365366846 223146209338532406) (.w4 233696774993677274 134477068967682330 131382528026548838 174307779708259442)))))) (.seq (.seq (.seq (.seq (.w4 236373024918931786 246368483277609530 173882522087917098 351632973505172310) (.w4 81702181780496667 69179401238419914 294496542543254858 232255299194133110)) (.seq (.w4 494133893865750 298048841103638534 356144114932323113 174446227869862162) (.w4 317441017935759274 174728849760525370 158121121687605790 240596042995666958))) (.seq (.seq (.w4 68613015477751562 144192766203076746 90996305042446894 172194711533594462) (.w4 133352929919442314 232297307274938194 226941723351255666 191756938925513006)) (.seq (.w4 109708228922776510 254105647970197682 163187164577467354 144612594758783834) (.w4 246227745847974462 240596068707272234 235810062176947978 250691910266855790)))) (.seq (.seq (.seq (.w4 67348212118261118 237076368690448198 131385654732327186 144190889169194098) (.w4 94374404122450478 59042552653745958 65939582810525474 174730877030827846)) (.seq (.w4 132507095173927770 81559567328945178 121534472932100318 37086383485945998) (.w4 494610636538678 48767096688410634 226948582406035914 249885262532253898))) (.seq (.seq (.w4 294497362751462326 125612050366143094 99434611373974334 126315153694199386) (.w4 77619484450950530 135463017330051314 293093801760594614 112101419107428410)) (.seq (.w4 83673756278526494 236235087736672654 55528453430645562 235810994103456590) (.seq (.w4 25967714005977611 343477964419305162 22316467598067958 51027456324603598) (.w4 135468819977411638 131385654762740406 83673756278526494 173882861456920974))))))) (.seq (.seq (.seq (.seq (.seq (.w4 235810994003712306 267190716744499835 25967714006012714 266210119751371490) (.w4 258325770927941154 131387634524684922 55526258607460894 235810968212804454)) (.seq (.w4 55563049371113670 109426891447802485 80574675311069094 174588799324850402) (.w4 71285928179992106 44411776548542962 301111840080337754 174168742945164950))) (.seq (.seq (.w4 144612594758782978 235810946916620862 71039994790222 335454175328674282) (.w4 136586524902491646 346434181819208490 80857078099289634 69040106846490214)) (.seq (.w4 301116547434876682 163188538811813594 251852288932253698 236373024876858386) (.w4 78605132219488826 174730919762530702 334573519205898798 169098564092889014)))) (.seq (.seq (.seq (.w4 304348883787130802 6685032881260302 172618663430660014 72974563433193922) (.w4 174586901019168370 174729012859183470 174307779674051414 236373024918931786)) (.seq (.w4 134482356187109946 346254726444420046 71285640521649142 275923458856781850) (.w4 106332491889843826 83672837125644654 144611087381893518 174345760137878078))) (.seq (.seq (.w4 107878594419952625 106470085443913646 289012728288970778 251571578402575194) (.w4 158123853258756942 199921023274787182 235812871062097934 53411626103570766)) (.seq (.w4 343471526263587554 131382549294161830 163471963811683182 285109698240254862) (.seq (.w4 29771092225889049 287184678646780622 236938796682777382 129692750266700694) (.w4 335036060119011126 285072529683194686 114633207661012318 69174595174729978)))))) (.seq (.seq (.seq (.seq (.w4 69033853363226286 284086233412206594 175997217956892682 301111840065917850) (.w4 191762320682191986 236373024849729818 176601094709254714 44966419951067997)) (.seq (.w4 301116611874460170 247110576280902510 341219889554982509 176982796981044906) (.w4 247212938328349158 163756822148914038 130397258183807906 350232625239236582))) (.seq (.seq (.w4 107878594416549942 129271340942036054 69040106846490422 78606897558134686) (.w4 301115125693615054 244394069592837850 83816074359151426 176559433412054034)) (.seq (.w4 236373024918935090 351632973505174074 107595929514580251 71856969782462718) (.seq (.w4 353607072419814 133775116804097450 245804919086976662 275040659495918102) (.w4 82692772985899886 83812595332353210 245840374156430354 80682188004724757))))) (.seq (.seq (.seq (.w4 275925344347426318 144893674640968458 69176004150762186 287601474963315530) (.w4 108723964130172950 83814562586369010 144613870390550894 11758776715385406)) (.seq (.w4 288975350187629346 163048776320229338 244398141285667654 11758789600416142) (.w4 116715752702419310 264516820307218090 70375240172206 4856798686945838))) (.seq (.seq (.w4 351636748613649110 284651485401088335 285487857172255119 187960467229448502) (.w4 158126164048944626 39619357522206526 238198557946609666 135461531225362158)) (.seq (.w4 58899507819554570 226236412479869554 23574274778791950 306744238765447426) (.seq (.w4 359797895218007690 137011902949169806 273386211447350810 115900674209685018) (.w4 114634255607729482 69315324056373174 249467018616833978 319659858))))))))
def a11 : List (Nat × Nat) := [(990,4624914338777569219561247188828190),(1027,564568365582352127434492215342),(2117,7768479825307202148354001228922914),(1746,91056681765996699753318226428351479838),(2139,5152326303140631600911556087627793),(83,201586863946692346968341205392621431584439100644151642103614816273),(1123,242457277042899977663364146465732264179596483306577954),(2438,23633842867309338196919457402680732505754745552415512838005000822095777572643537134209517191501839852354778849197574365392060659205945835537)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 252279616775202329 83672540889686366 130541290019163266 343234280754184918) (.w4 244256686632408157 69883776032773450 237783642454035370 105810138068097650)) (.seq (.w4 222020300911219805 105771552133944650 343234023102850826 264520140316937461) (.w4 25544002354217622 95073753855133230 252136942168118574 494524704687726))) (.seq (.seq (.w4 65796800945258502 239331398580244174 271134411633659702 117026874545088254) (.w4 69174603747626170 321798373870733234 252279616775199666 112662913007690078)) (.seq (.w4 55665660448548922 239225669252487614 57633936364472081 47641686694626810) (.seq (.w4 183879165825324222 343195480185182862 49197181950797339 24137812886494982) (.w4 238207594533421062 134484052709022546 58306074377526418 301259552456639586))))) (.seq (.seq (.seq (.w4 55807982712853134 10736803009724554 34692063610077502 3457421011000814) (.w4 166709385545455910 130821064026689890 359799458558052490 356844083000971018)) (.seq (.w4 77620262060629530 68611653794204858 68470912010749870 321803880076085162) (.w4 252279621071085394 134481918160739342 238209256539621706 182512069240229502))) (.seq (.seq (.w4 327427151839691977 329256807903861126 226523891897015130 185145219105232078) (.w4 343196218872108150 69288503321890542 251438241270007734 68612736294884419)) (.seq (.w4 249466151032920746 184265645312907890 191761740805245886 343192310451868290) (.seq (.w4 232262514731721054 226377600825237274 280183886148475166 34702603724464085) (.w4 155872328364787398 71105390255898 329264749524746246 307442763451145050)))))) (.seq (.seq (.seq (.seq (.w4 226245422361585418 225397961850815118 351632762884661206 70710204080087) (.w4 336302276533354750 190354366035861094 187678210438141002 63657281505796054)) (.seq (.w4 65796702160750358 156857525019411418 233279510329365830 51131644981746146) (.w4 229901776114222706 246087012645280034 257343593613825282 76917029885779926))) (.seq (.seq (.w4 135470812750089078 115905596247445234 68611653836277918 69033827604694958) (.w4 249461198999457370 252421294797169594 300552618231536618 112662912911743582)) (.seq (.w4 282147463584360506 166709162247656777 191870855671521106 351641430305612154) (.seq (.w4 264520290841567059 496113873782710 135461458229405598 191903092588091782) (.w4 238205112001955058 283483637679460078 37375786842654206 191902495567321486))))) (.seq (.seq (.seq (.w4 67063112129908338 333623040773031014 358817864354604810 82544639374068422) (.w4 358852680242373894 77900701687548205 14711712873777242 124493258590855838)) (.seq (.w4 37371281558538646 66366476879594546 223146209413627910 39619357728253010) (.w4 107180305428840642 233698703376846602 25546274619592306 188097699883714094))) (.seq (.seq (.w4 287991725547659090 154179058865209610 212620270313430 57498185614434854) (.w4 191903470270219366 246790708681310210 288867665817575342 67063112094915126)) (.seq (.w4 230326276951877386 277604698142476046 246649498593992418 3307989238261514) (.seq (.w4 133213244962701858 181910357056887934 62421145601902870 67062193006908750) (.w4 282114035688605158 181905929122781703 34696934225941438 62989331327550218))))))) (.seq (.seq (.seq (.seq (.seq (.w4 63685481108546078 211121423975602 306880118497943334 60731827773710986) (.w4 187963795758974438 271134729254279826 114633207668877054 69174595174730442)) (.seq (.w4 250312513037208794 103235695970158450 134481939635576658 288867665651501386) (.w4 55662456400971982 81981698020379511 152640734735698086 179933164760007074))) (.seq (.seq (.w4 65798845322822694 67061415358039894 6126841891193026 191902370955991334) (.w4 130541538794341614 233274085632314994 63653291481176554 53841222602915846)) (.seq (.w4 190769770736715634 233417885583479134 134477820695484898 25546274455488842) (.seq (.w4 6827789009193847 223146209132878214 4856798589163714 25547837947845466) (.w4 63833613353461514 263397736617017542 3449522361275726 156576286424368370))))) (.seq (.seq (.seq (.w4 103238801201632486 25552669682110078 123922735511086858 115759971086306278) (.w4 351213896211302310 238202144072606658 79309012887473902 35115787962323963)) (.seq (.w4 168676441980307071 132505111961867002 152499997344694539 311811466754859978) (.w4 58481857406508870 137011902851650810 85219137244044826 105062654730373278))) (.seq (.seq (.w4 63967217893967774 115337913015533774 356839916757650646 229898821176722694) (.w4 307445800164598958 223146200748464434 4857163661383874 238205709021027162)) (.seq (.w4 233698037613268718 179940586416447506 256606758838280542 35260318007626122) (.seq (.w4 137015248564454362 97182734287314458 115758536299317174 45257992396147926) (.w4 265086075272496626 47645496225899014 190354365961148706 238205331009376602)))))) (.seq (.seq (.seq (.seq (.w4 288867133048557294 351641786726025422 226524506026842611 191863914860582174) (.w4 190493965301913894 179936029328611826 191863532752281950 183879165891779418)) (.seq (.w4 229894710893255155 191903603633488086 226523891709313122 25548615278596398) (.w4 45715230536830590 184584128957322573 343191515755517030 225251064470671086))) (.seq (.seq (.w4 24419515666602246 226242528402538510 42822532591851810 359101693833709334) (.w4 327462404939646458 308989364051707093 256357353106636970 162344637849085770)) (.seq (.w4 153484279130170458 226520138082622610 252272727538732670 246368487640472582) (.seq (.w4 351634317651673226 129699446176649483 307163586515373878 70581398740354) (.w4 301539464318746630 161078855198254422 4856798553379074 134481939477240666))))) (.seq (.seq (.seq (.w4 351640317914579670 255512868071969035 307167679503868938 329255562366746754) (.w4 3456424608989186 157419809411368178 153479121022554374 114634221503319818)) (.seq (.w4 69033861964040126 252279621071084466 25547958199586430 226522838470076170) (.w4 232256974150242946 356839916883477934 69742441417082122 226242421215271766))) (.seq (.seq (.w4 161360480495929274 251432206840959442 343192469417562610 352059685971722) (.w4 229894792497274174 246368500438995438 226523891709318478 282077791804264062)) (.seq (.w4 153338383533412822 246366828623004374 153338392123611430 343227653887430922) (.seq (.w4 238205812192252545 66077756230242571 264517863858046334 190771364187670010) (.w4 4359 0 0 0))))))))
def a12 : List (Nat × Nat) := [(1791,201592789910798426052903222438910999927537422506062885659427069969),(1296,42540204765375164959194062996911505504),(1184,66196289601303601669554310),(1990,280413774149753453097685388598506795679755),(2004,510073311043794748829715521553),(2324,25913420823205161597847139322413216177269913883774254435246084),(2037,10546960400236689375423381413774186016565253217883342761380829898953998366),(2549,56545235561776719457960541108525592218254675023813366292499631746037535834122),(443,1416267480233946155886490646869741623606263815),(1108,42014378598213410816909329),(1278,42041744266961261968330919598533730400),(415,7707939609857673055950746792927261),(66,2599428237123427492090937364777135644734957024445876002833),(822,8855365009063338205296),(1660,7600977402652810698824),(324,34231758998243897617860406270948139025),(733,236855471107240636142639054733809973321742),(2326,39879416049086304839939601766176399371),(1148,4442357796158497627163288515706910),(2438,1557195079395747288434300410531989282912617918553181634577),(1090,4564084440826039553354574695841926),(1089,7013023625400650888013022742607531375658554649490622563784792727489855505)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 233279510295024945 112664463437275146 191903092532118770 94789873604729126) (.w4 69739606802893734 178527980273737506 133349923489908334 277607721651601422)) (.seq (.w4 55663302447924490 185149518533826950 246368500438997490 191759511815001422) (.w4 226523891878659314 83813183792816478 351635013418814562 164601694770598151))) (.seq (.seq (.w4 351640287793452138 182332556877925287 83109556390136086 105062581670447350) (.w4 115199417453840294 344038281400356022 233418912076997470 191900326551558630)) (.seq (.w4 44404380628357386 134483842255618186 25547257976131222 285455486975544450) (.w4 281413294716557614 181907372018566182 287745635508355074 67072303217052646)))) (.seq (.seq (.seq (.w4 68896740881271890 153477725128561658 188244063954732590 153198487879488102) (.w4 300548344577331462 25547258023320178 41314300954126090 162348919877861466)) (.seq (.w4 137012078916082118 115905948340397982 69596799033085114 249464897073776554) (.w4 4857146481512946 130541530429201242 111537017299868274 226522839442326230))) (.seq (.seq (.w4 212864099133194 135461475653459294 255519800149348150 69738923838873442) (.w4 134476776869791662 44550323730057550 252420384244568442 105063014477833994)) (.seq (.w4 99151731760367842 334044562664531870 249459605617713670 159249409584337398) (.seq (.w4 238205111969845766 111537017296981742 158932764371265050 37369365980711310) (.w4 297449040395044350 134763461800169226 119285911420604214 115905948340396266)))))) (.seq (.seq (.seq (.seq (.w4 69738923839917386 249459304856094638 252279616776117742 55805616293749114) (.w4 159111248930473198 160234546229088726 238198978720764422 343191769194106606)) (.seq (.w4 184546712374026606 191899098212540426 162382790118412554 246364205507612937) (.w4 187679202655411178 162378434994181222 232290761562204061 494705118218174))) (.seq (.seq (.w4 229900543458614194 251435032926427994 157562531174357282 160515973964960258) (.w4 301118329756783110 343234280827591282 239507328918161685 318841516515328061)) (.seq (.w4 191896705704599302 239079069127482202 91833511228934281 125751735548709398) (.w4 237783294539802410 82687142247996018 68611894311978926 68752365518784410)))) (.seq (.seq (.seq (.w4 64817685033486546 43560032931619406 7529457775215274 352762532510105794) (.w4 132084759353820674 98175081948711598 239048213964851410 3458060884315586)) (.seq (.w4 232152330491076078 115908211676351350 252414796406655690 69033862134962742) (.w4 191906622998123138 246227754222421554 238207371065629522 191756187265076974))) (.seq (.seq (.w4 23121977166600486 358112034565980658 307163586291110134 4574176924992174) (.w4 307590007810490374 356844035916373606 68611653801807070 226239496177125306)) (.seq (.w4 189932153463970082 152816458960802426 229894895596012797 249463054527438142) (.seq (.w4 190066083302412534 191478118345413910 226523891709318474 25547958199586430) (.w4 17522522926982922 152359259856241714 265792120647778722 211108386505390))))))) (.seq (.seq (.seq (.seq (.seq (.w4 356844035917684982 68611653801807070 336299841318356922 44404380793381242) (.w4 155733704053686410 187538460791608558 130534800164459618 191519268380547698)) (.seq (.w4 232290761562204061 494705118218174 229900543458614194 251435032926427994) (.w4 166851205405808930 191197626917000466 133357296978601738 134767013591192662))) (.seq (.seq (.w4 71101076677198 232154714054927198 115908211676351350 69596799033084206) (.w4 362336276755580842 246361121594348878 238202182852746070 83250233737940718)) (.seq (.w4 226522839442327738 3176314243360522 273813010605211778 351639527584244230) (.w4 239326721357550215 71143940751955014 229899912314686210 249463054527440150)))) (.seq (.seq (.seq (.w4 105063002606471106 356843430148638638 190071056978087690 191760417955845398) (.w4 226523891878659314 131379225041508978 69922078389504318 284370980851356725)) (.seq (.w4 71105627754102 135469228059459590 69174603790886814 362336276664616890) (.w4 55811023675661806 251435041291568366 187538460791608558 131380985917936738))) (.seq (.seq (.w4 191192657588852034 301115125693621786 115908210654816010 103233071696119742) (.w4 4857146536958898 160375129181330262 191478298712412594 134485143579329238)) (.seq (.w4 318534595152124530 1900138668556590 7249297060725302 492583663239238) (.seq (.w4 44972707821454826 130541036374787338 4862957622728990 226524506026869994) (.w4 41211630743782102 330768358580232189 134760605544155938 53841518914900142)))))) (.seq (.seq (.seq (.seq (.w4 642473461228650 51018905173819402 226378803593944858 44262088493439826) (.w4 3173390325716302 351639527635096914 43982009174626159 134760214869508758)) (.seq (.w4 82693365748409514 115477220236134438 19918488840637654 130534095790346094) (.w4 4861295319130462 25550767115801934 249426256311420466 19914411831961166))) (.seq (.seq (.w4 50744418195806622 3176315146534970 131388974670878906 246226087981420398) (.w4 246366829595132042 41026680833906982 139024185176687762 359093327337822665)) (.seq (.w4 71921428399706 43418848785530886 293793619500535386 114634019409043390) (.seq (.w4 68476005841831838 130541633281394602 191761736416960862 191896916144233302) (.w4 55803193880419162 53269747387246559 280139841281527562 147286001501279570))))) (.seq (.seq (.seq (.w4 246368487622256606 41026680851333258 66226709190387466 329121705365407138) (.w4 270613736921831718 225255403402232473 1873927844731142 70431282239902)) (.seq (.w4 270567918018437982 359095711169979530 343189621670612846 4862957604243786) (.w4 226524506026869994 351641803790287574 77901973030864015 137855288346086286))) (.seq (.seq (.w4 270436990230532262 70577103641986 330807578850821334 146019089189505766) (.w4 138847524726575274 83672420411709970 191896916144231754 41306549521023702)) (.seq (.w4 246367886332077194 138883447830158350 73397123784575261 23293194645442731) (.seq (.w4 97013410570764342 81982531243937294 19637335747529442 308993268423397034) (.w4 2040996398695638 234968403181109250 138841541935833950 138872864989579594))))))))
def a13 : List (Nat × Nat) := [(745,42207167547669772652970340006349889553),(1153,2676395714345698687729700171406339939395960904),(1701,1025081153760358252063963070494),(1698,21103725693759741372144235645577052171),(2506,10684756056001330130314015107048265061725637329965064727442984235902664734),(1358,39881383643391651541068862345632759880),(1301,92159253955156930053188757627243547803579206128845974967895179281),(1185,8136104755467877213796348965886964624856202713776424847900689),(2438,23204014880173492682983493177562393855202078998545),(292,152666818652822282309374903493070974552009804551012369),(17,181105814195816241357953851881988983160449784821628958),(2451,557133772178317997364743323782),(1922,8136104731521903592346678043921570048911789608152186965049350),(2131,1557169635291146431740265905201247323395150840723834953742),(291,856077048255518138533460214311348638279627220581145789678401953710097),(1066,6110706389370366961057834456208012384914161694),(2350,1017854008114967022323039037086410288906614864048694639912350197579787),(986,9094657885836501604784527259105194170674281826401180773855052125376455378020551117444308537692006085188653244420)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 25549710365626217 41306549682767410 246367886332077194 129273083679057674) (.w4 2467641521284186 232156530901061246 249459304855702714 191762346403106894)) (.seq (.w4 23261327380519206 71509076279978 131380990444508190 109286012031406134) (.w4 80855892600097070 69033853374105526 138842014398356402 232154340696326234))) (.seq (.seq (.w4 130534800038102158 191757381561819486 191896916420133002 41070893414423386) (.w4 501010090894437 134759205551935538 82693365748409514 115477220236134438)) (.seq (.w4 280142104809639126 149821853178463810 2467138875757906 226238066169155198) (.w4 246227745806555426 246366829595132042 138742710341802278 145875740327093105)))) (.seq (.seq (.seq (.w4 149677379070526962 282681534263398134 114632924167868586 115619370768992166) (.w4 280142104495859614 149821853178463810 234968403101422930 83672420538590798)) (.seq (.w4 4862953277167902 226524506026869994 53551912602281738 76053173175626) (.w4 155031309414895194 226238066169151558 114636360218384674 69033849116494874))) (.seq (.seq (.w4 226522839537490866 317720563416934154 308709280708232690 185989626921551326) (.w4 47080871068861919 314204540975122066 46937986247624042 68188925868836106)) (.seq (.w4 37374232295440386 342067028928042010 82686609553165338 80855892632602842) (.seq (.w4 312367463206946742 41315002028984242 56376421711937626 185990279682401418) (.w4 191896817484632658 246227754222421226 300554095586909010 226383154257405466)))))) (.seq (.seq (.seq (.seq (.w4 41070893414421834 262971740149718613 82687004703139182 95633234378819622) (.w4 137714009692769894 324611053706088578 57499375314738694 252700012356501698)) (.seq (.w4 252561126111517666 234827669810250454 192036442450497674 337146730669775142) (.w4 69456052958333226 97885867441851078 37369834118909998 270014859657285326))) (.seq (.seq (.w4 273811872477544706 234968149737675042 2045038079318554 143668522261742250) (.w4 68901074464089453 115482696379467694 356847437505432790 40466411042445746)) (.seq (.w4 192036442694811650 226522839611674238 148972330216260310 133359059055713667) (.w4 69180964597860654 329959249827528706 3456179788389694 234968403091197902)))) (.seq (.seq (.seq (.w4 83677608851472454 252701073270446370 44544194836109874 82552825822089059) (.w4 97040617851521066 145736660726516430 327289098686631594 148977806385815034)) (.seq (.w4 41729273343283247 145741204964055406 2040996398695550 4574065304993794) (.w4 226522839522415954 234965246202675926 145773399838756814 23151426390926673))) (.seq (.seq (.w4 351845890990942 226383338910582178 245096034671854294 264765371241929534) (.w4 82263108619804482 282681534081339526 114632924167868586 135470722539259822)) (.seq (.w4 145741196351965902 234825045676328494 138560066959120918 226522839478767230) (.seq (.w4 336120536361140950 245102481397842498 51017350288841534 58582601454262730) (.w4 62981943805021982 301391197519414142 46339887352322334 183029402195922730))))))) (.seq (.seq (.seq (.seq (.seq (.w4 137011120138987274 180496780238849790 183030969803801894 132647151059406542) (.w4 80437305135012822 99152191286746978 171493407956602510 228212806043238862)) (.seq (.w4 277327195800272998 49752495594741054 10203985468654898 72320829423818) (.w4 97182734030012426 51018887961970938 243131100041775006 246787319839263782))) (.seq (.seq (.w4 191899884296412002 138563193495166994 226519541145865854 235954063807682846) (.w4 138601972675183318 190772558242974605 67067230973922462 54121636924821302)) (.seq (.w4 37366956637754374 268740014300008142 70392385569450 252279612252422358) (.w4 229192359167597574 55668761409034678 63826393536107826 67069485651396198)))) (.seq (.seq (.seq (.w4 228351348975932718 335315104041736534 191903045286564870 69316943426424434) (.w4 69738618895011246 109988458190014390 358954312079182898 233138772841664638)) (.seq (.w4 130534800027619170 83678910384906606 138592493851841866 259846396596528045) (.w4 7670444696338670 178113099213898146 171353048419338578 252698204077097682))) (.seq (.seq (.w4 152951235169557514 310539190181498013 300549079190406122 7716108674079006) (.w4 190351239105677997 301392391550861530 130116337105441866 51017350285559578)) (.seq (.w4 226381333343181258 191904917809333566 132087937595939110 296473348542338355) (.seq (.w4 190918832102379254 277049784117041490 156289086089269498 251152952207937150) (.w4 114633650175417346 77619012000221102 84516201158347126 306463408052050746)))))) (.seq (.seq (.seq (.seq (.w4 353271804134066 633587175982506 191903096813979058 109847729292254130) (.w4 166569730396989402 300549435557613322 156334896343619874 250726427851299969)) (.seq (.w4 80434036664900766 168958380641295470 132505111961867014 252560627881024526) (.w4 256813122148044922 46382410568238841 47083598520460234 277887126414336971))) (.seq (.seq (.w4 180224191521818426 180250266385323294 94372897917571777 132654327859841838) (.w4 99152015241976790 228351803998151030 226525025865109110 245383286566490234)) (.seq (.w4 42997254802571270 17383109227512398 29486052146218630 265083068716875790) (.seq (.w4 306461689880844574 130542483705241282 232288781456441546 190213624122252134) (.w4 34978700363933450 137010244927556118 96479660804737306 9784315696186662))))) (.seq (.seq (.seq (.w4 148410234998956406 132087941887103614 302661123912869642 180217426975989402) (.w4 130823147034059170 171350917943331054 182748768960840338 16259180967303506)) (.seq (.w4 256784002405702978 282677054551819578 29489273493981362 46797244266382982) (.w4 7107554562867790 492587711267506 51159629648166914 306462969784763810))) (.seq (.seq (.w4 244961078396525414 249461168985807674 85218664549255286 82685561551128922) (.w4 104640790141406394 69174569387887530 109708211612355642 166567136392449802)) (.seq (.w4 138560586505983270 251153746918710278 343197537537560190 191761736549730634) (.seq (.w4 138601972671912230 263961231801648741 129273028833248762 154740943882227510) (.w4 148449770080641374 0 0 0))))))))
def a14 : List (Nat × Nat) := [(291,12756542090408774294457736824621984927571708888561850190643217),(691,1066736634258729335600071002029246887249518248014425235463),(144,28913021375395585392654595064181571591),(481,704100042305740261372775813284252024846371479812021394118611996233613383949369354),(2283,67798822376220817898053773974809288850),(1086,28984593560110007913703603302182462085907231844577822286863530033434395899608711680871373996904554504),(54,7285712412640261414854632479030542615410186120776291057866012451790568202664761597959),(984,12756542090408774294468629017523341309502999628139366975782929),(1054,9916444815938437291318600898664845193756579264903005520252193780263478678572530471618527257853245053103042773453570337505291)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 114635711696670841 69033849116494874 226522839537228722 3170577242064114) (.w4 270013402426746634 180777305974702762 148411690900333406 83677608734163034)) (.seq (.w4 55666704075790626 362334296661885654 79729992694304382 109847716407216430) (.w4 146444969527805878 300232777361724746 309692849617962302 263394390614155698))) (.seq (.seq (.w4 154740943611830430 184724862201171582 69175973818995274 191759297029932970) (.w4 351640146110650662 71509316903523 130536565514376210 164737699205423454)) (.seq (.w4 312618951853677366 99157431362068126 190210690507805406 109005714011660898) (.w4 82685913767939122 69456418029373658 69033853600597934 300548890302421938)))) (.seq (.seq (.seq (.w4 226522839611672906 25545552949481538 148453596990473458 20336573559415125) (.w4 47225465652576454 130538742808641634 25548881567750434 191903096827348210)) (.seq (.w4 104041583384795430 313917860501195674 71148248657237126 132090205473671938) (.w4 58340875220485170 782566922722774 263399931122483202 55666704075787902))) (.seq (.seq (.w4 246649928200159958 180751232389552998 278734626532960142 112243793018690926) (.w4 80856652851513570 164738867436915018 344500918223703702 61291182663211397)) (.seq (.w4 246650903245423278 184832959059398410 264524667213784350 184577995566424414) (.seq (.w4 238627741101761823 46377114950640342 109145416276967702 100278082823063462) (.w4 131382416154891282 351637800921139378 44967047230325298 334323658082287898)))))) (.seq (.seq (.seq (.seq (.w4 340947004747225566 106049045510426038 99160072543210422 3595757570167518) (.w4 135461458465197686 45673324396219086 44547944286198626 146442383944778454)) (.seq (.w4 138561707487335550 226242421164672142 300554095586908454 41070893281388058) (.w4 43421584848126613 330673017610504482 77900310849456430 296182226781019662))) (.seq (.seq (.w4 130535358354489546 44403457346830474 138598408029668914 57492752199393053) (.w4 232434879117072774 148453597047757266 14707069686972585 77620837511274270)) (.seq (.w4 115336482747524278 232291358768827606 353224600391802 301540331932159842) (.w4 148130430732013510 246229407901876294 251434723463994202 351634317651673814)))) (.seq (.seq (.seq (.w4 232287832576397151 270857849905415530 9922725262853538 246229957536186426) (.w4 55803769218859146 281554022614804234 147989538612643698 337145280104565022)) (.seq (.w4 68893244747091126 80574675311855518 143484895422515454 329122882304802902) (.w4 148130718489452922 131388974710856210 246082051868921694 25551527325014870))) (.seq (.seq (.w4 138461235425773106 154008936350685501 171071981383256554 189363937736860630) (.w4 129695378939250510 113796088657153846 227362737560953066 42152207116338810)) (.seq (.w4 97182733960282134 233279510328838590 69172683839576442 135463180474721518) (.seq (.w4 141522499063060678 233839307868673358 25545209250647902 246222789515611774) (.w4 251155237057141594 189049856642456578 34129912690188882 321378708270162662))))))) (.seq (.seq (.seq (.seq (.seq (.w4 177967061671416142 331511335068144579 182187133284588702 154040206875628798) (.w4 177966563450232674 9364259370507374 83672480562348754 251434727974181902)) (.seq (.w4 189223273365707786 352193989909690 191902491223590314 135467346741893978) (.w4 79167780491990262 170936492357389090 76915762628594218 321376968873812606))) (.seq (.seq (.w4 132086155074671290 179793294594343570 155867217319634882 252561126112821386) (.w4 122625249469599846 66924835564751506 37375920014561078 134623059139297558)) (.seq (.w4 99151731726813422 130113528294740070 46795526308698314 131380002305673058) (.w4 246227157446632622 166007386034084146 75339858838885634 250726345998012042)))) (.seq (.seq (.seq (.w4 134617849375431162 98026295691773222 354312186778815266 131107053147460346) (.w4 78329038726698238 303930163333631638 16960295589192942 352584609366306)) (.seq (.w4 258752961230210474 191902379549333810 84515187714494066 84233987498117042) (.w4 114633207628499102 87753017373035210 69174569387887530 109708211612355642))) (.seq (.seq (.w4 188803659552591626 138419827520247042 235954072421866506 83677608851479522) (.w4 4862961917827922 332461357368942958 297454301820290534 293793619500535386)) (.seq (.w4 83668512322555622 329120223769992022 109004683211510342 342064572193508386) (.seq (.w4 249459313445899314 109328575192047966 180637307310120709 238348379015685426) (.w4 332499405207963050 164598104235647326 58055980353425470 232432491115250954)))))) (.seq (.seq (.seq (.seq (.w4 349812468857280978 86738920831388386 169803918126943946 32872264725496722) (.w4 228632025033670742 318559311335460582 71105354080014 37367678157652630)) (.seq (.w4 19923797344719886 131382974524228778 86486397184707618 87752291522513198) (.w4 312368966444976054 329116723264161714 44405879811677106 282117497427526358))) (.seq (.seq (.w4 164598117062348862 246361121671287914 301111840147577686 41027531533263198) (.w4 7115280248448778 20338123996069898 109325375426730442 7397842800549181)) (.seq (.w4 232429712272195602 25547837820443090 37798944334848159 24277665586942182) (.seq (.w4 51017440460873094 165724124388590146 297491397464759094 63403997352625937) (.w4 188097699782926142 79172669199945158 86208809267827926 134760253511469459))))) (.seq (.seq (.seq (.w4 281408789223115934 42293039086771674 24137233019895830 55662817015693970) (.w4 96167095756069686 297735896963550662 334503037560759586 14712546097434853)) (.seq (.w4 7389424916562994 22588369029104298 245098319864463986 100279594636221246) (.w4 86206923563537458 268884522821814678 83677514451720958 252279612269860058))) (.seq (.seq (.w4 187675139616479794 69175973868015370 109425491065113646 130120980024469466) (.w4 63376132946598754 181905156093710122 132082710544842762 20343595995694506)) (.seq (.w4 187824325286763938 86242636443357798 358110531376847829 181908682004695734) (.seq (.w4 37366956482432714 132090806566850254 24003943063945874 57633859054927878) (.w4 226666313009792610 67064044085516754 80319714 0))))))))
def a15 : List (Nat × Nat) := [(324,18819108528900432605492051212216258744709816901649),(2200,172882386126109158282617629588000585629703),(291,1557195079395602330866422952224363394478959360237201768465),(1924,6626370783133104242726364723558636080820077272894522675499186843025506315),(1615,12175328519691929477130),(774,105400324393638310599916964810498607292433630685588650438072271428970226999300),(1054,21924821709601378614200187709919829600479865847819),(2198,348740419603432340365689713877607399961248773157535882),(983,1557195079395602330866422952224363394478968367436456509457),(776,1940320019310515286325715262601148340382081031),(2087,2676326279294842874753968657775920360378736647),(1910,108561710094815043010926451020639023298082446122182516148132317139858935070727),(2113,6626468533922868663654683172598206950962349650917251755421311434550812679),(612,2759939760446923988999398613629978701121514969192604649243820314288400148348633691725852079924529223238888001548072354853143778344018466393357869060)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 155587683789375889 245383338107543814 187816731746966326 55668877391102678) (.w4 97181703294227670 74946060540644538 358954303451236510 351638213425565790)) (.seq (.w4 306880140085862663 188063100683226566 133211028778452478 86209543580095222) (.w4 66364814650572810 307589200356776798 165724124309561694 100282386299162378))) (.seq (.seq (.w4 177796806196139058 213878693234302 187956068959065070 134760103182927698) (.w4 296466987469047106 136589518751732962 170787929507957430 252279612400404810)) (.seq (.w4 97184980279958534 358954312041696442 100280208819425374 22138803222549554) (.w4 65944835582789398 53974684390461174 310543008555927410 69175974011409638)))) (.seq (.seq (.seq (.w4 300549405695347758 98167332953493830 249183555295186374 86352621949361386) (.w4 187819729548806346 188238089554566114 109706983239913226 256679166427998170)) (.seq (.w4 358109457804889501 304632029487632614 267475778012907386 77891389818202) (.w4 165724124440238846 251293986205013222 141515678682520582 109425491107580062))) (.seq (.seq (.w4 130115164566392210 109847729292254130 251432022204950490 351637362953492782) (.w4 330946224902020107 188097699782919130 155585574908400858 295308172119443158)) (.seq (.w4 212396913663486 134760253521200990 187958860925963422 252560412970261738) (.seq (.w4 83673185152599078 252420384117953754 141515678622615086 130115155975933114) (.w4 109847729292254130 251432022204950490 91560633816028254 154039635659524586)))))) (.seq (.seq (.seq (.seq (.w4 350088511794907110 100277850693765814 177797317139171734 305476196738599446) (.w4 220333990413362 302235510790881282 229058210461320702 356279896282042154)) (.seq (.w4 181906263954753942 236094337462637786 87754142705321518 109706983239911674) (.w4 221594514816436570 69456066007074994 147431691289168946 188238437398027242))) (.seq (.seq (.w4 311527572844025046 99151731733236202 53973546350349994 501804674256654) (.w4 72402428692066 267481696500915118 67068618043754182 226946903260075234)) (.seq (.w4 114632799769141510 109847720702446014 251429221732518958 188240709599167190) (.seq (.w4 187679172526543462 83669688939122782 41070635785331054 249460550444713905) (.w4 94795693476915162 94227474424990290 133351976473923454 116041583292383738))))) (.seq (.seq (.seq (.w4 19925244513682070 226244061924101898 55803193710674058 235109140684544994) (.w4 192037563563446166 140537113309551450 246366829732505562 98175299959494950)) (.seq (.w4 329541710341541466 159668031535653978 157143453863182426 357308029748845402) (.w4 318560793098526493 357266785044989074 19915065454170530 280147503511700970))) (.seq (.seq (.w4 329262966839772310 159671476019203970 300545685971341210 191761732082279962) (.w4 191896916420133002 140572297681640282 140530662392009141 343197537486574926)) (.seq (.w4 140568479423333518 3598927043559617 135465688748860546 25545552927860698) (.seq (.w4 161923284424134538 191759116557292010 301111840129358114 140562818797478238) (.w4 139825896841881561 160234546232234410 301109108450070994 330206585430024542))))))) (.seq (.seq (.seq (.seq (.seq (.w4 68893240452392302 115619370828761006 135460440612209302 25545114970300174) (.w4 149117229528188462 358955518993567894 4861295451901566 226524506026869994)) (.seq (.w4 43708418800330506 299851275607148342 3167944484526930 226524506154796182) (.w4 83255666080982794 37371324645708082 80856120236117042 19916465643389590))) (.seq (.seq (.w4 69322745955419626 249458458943621034 55662456487749690 164879626376122438) (.w4 191900120358392978 130541538794341610 226522839611547998 70576017614602)) (.seq (.w4 20346602261783762 141522498981533006 166426604780061398 184442274725041426) (.w4 226523896141382890 358917131799039614 188522369159339858 183597776778892530)))) (.seq (.seq (.seq (.w4 301118329652184298 61856008721244510 51025214351675178 232289271313931166) (.w4 23159556996276398 273804785779672622 213131347428014 351639519026553382)) (.seq (.w4 151929483960688815 41064343440792670 306879736310990553 253117624034502126) (.w4 82686772991041026 241724008625932206 68470881979407322 41062715806915550))) (.seq (.seq (.w4 178247394197048729 137009197037589542 250871949824560558 251007400047217582) (.w4 58055774131690078 299288695237052130 133349923453607410 251014147501662382)) (.seq (.w4 213131358045742 324617921262330406 6122121831063770 3170577111646402) (.seq (.w4 72123242578646 299324184460729958 299279409319707285 24145853024763938) (.w4 3166595635675330 273814170401702018 226242425402629198 249458557490764066)))))) (.seq (.seq (.seq (.seq (.w4 55672150156843634 134484022492733806 775835654924042 67063056049315166) (.w4 270290325827682970 44544194694424450 241578005507803438 68612736294918870)) (.seq (.w4 55668924635613082 341682311659718986 137012993751721445 259459470547289798) (.w4 341645271686644382 225259470707301278 306465014351600058 134475449870782174))) (.seq (.seq (.w4 250866679739256338 249459287675308974 343196025663199858 351641803790162526) (.w4 42573414757474619 42723549374521882 23292056492769474 226383154301050634)) (.seq (.w4 3166733115917014 10635053279061770 641374168744146 130535779292872710) (.seq (.w4 298901971873372446 52987846902481105 64529390442709410 130543141058977570) (.w4 250871906691515094 249459287675308974 237502171908348530 4575594232743470))))) (.seq (.seq (.seq (.w4 133349377993408602 131247802456441906 2040996398694454 259484884038254594) (.w4 231732192384067053 25543950812119606 55665780707624178 53276219811629386)) (.seq (.w4 174869733187692015 241583168068066818 68612736294918870 155346250763274138) (.w4 154464936198481745 16257226579054910 299004866523234402 7249748045143358))) (.seq (.seq (.w4 277604710813598758 246649464214062342 232007375517064270 251009294141825338) (.w4 25550762802092326 80857790942880110 238205811935217582 299324184655109110)) (.seq (.w4 129692514052410777 150387036778729918 57491450829799458 4574065009557698) (.seq (.w4 306464236990038018 44544194811989630 249459287675309486 351640274876308470) (.w4 274129807539742191 0 0 0))))))))
def a16 : List (Nat × Nat) := [(612,4259784015465988699946953425322462104284414028),(2368,12203079579249810398115712794251915702021239560586627543175266822483558405),(1823,57450220169979004811272433671255821322649244336437289144991076053733630926853),(2550,73148055772413797776572550),(2341,21376736294857091428398477141618037621010743926801),(2438,2832521345517392220818139142776480963221504017),(2091,57449861107261871849686324217716580268089444788718178416614526129033841852427),(291,159213866046571388828215847691870625578519288701959717097883222040),(1646,3096450948802950740048277362821773503643913198111643717985342020089386714890602946571),(2123,18531254960458957728273332329227900528780887960692892589211659),(1843,586444667123518169697891439667611183373510927615851739467180373278731),(2126,7012983179309857409446586290438006970874687773973337680848260950523101201),(2427,6736886365490965038089802053811612960438407046032524825628618118075236369),(1947,149673480567191650993676533148582446803451626572054539)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 133211062836076141 159956404319228322 298864129041172338 241583168035554006) (.w4 68612736294918870 4578763923720090 83817091269361754 41729273290494206)) (.seq (.w4 134476029504454746 159921336715904558 158830328251746162 277604710848071278) (.w4 254953487299970314 157143831831453294 226383154390442298 134476029761094358))) (.seq (.seq (.w4 250871949824694990 249459287675308974 343196025663199858 40998928132676190) (.w4 67346957694338098 49330501921472546 49752731511357610 3167836881354954)) (.seq (.w4 130541801012789378 44544194811989726 249464858453675758 351634313549912690) (.w4 66077756230239375 264517863858046334 55663036064138746 24560235765603951)))) (.seq (.seq (.seq (.w4 170363436179465426 99434065657270586 129275631857767454 245101824501552318) (.w4 233279510300918926 299285263557532102 25547940919445038 241584735782379886)) (.seq (.w4 68612736294918870 251857004876335002 299320701436632030 42573625159910041) (.w4 75225830395286506 79454560737629390 69033849091722018 105208928549935826))) (.seq (.seq (.w4 83675684648322974 294785489494839750 133351065964841102 19642751629595626) (.w4 77625896768836654 94086741208401822 160091446427060158 206397859794945167)) (.seq (.w4 205975673134061330 204849820436338482 203583221694666586 202316618657896318) (.seq (.w4 201050015621388194 199783412584617922 198657551331432418 197672427566733322) (.w4 196968783073843246 196405863184537678 195702205807007858 220753594699946118)))))) (.seq (.seq (.seq (.seq (.w4 273248493028311538 53833543337448426 81985305951668314 100277885213943682) (.w4 210619971602553838 69033849091725598 241578022688198034 68612736294918870)) (.seq (.w4 257345212860270490 251010196084957534 255374926662801546 294785489662875798) (.w4 100699968666405006 181763065660117994 248620364733421718 41032578064521218))) (.seq (.seq (.w4 194575528510297526 193869916922128314 1202176520167642 6122263459597934) (.w4 6827071730294730 70375308984358 217658881886851718 251572347376438910)) (.seq (.w4 25550762802093042 194296939694982386 77618831573846022 69738296744545682) (.w4 105208928548620218 237502124492916638 197107738044865682 238205979377598594)))) (.seq (.seq (.seq (.w4 192886622867362402 192184726372291938 42759743274687238 6122263280685281) (.w4 218903752150078 280427500886758602 130543140856989274 257345766731356446)) (.seq (.w4 255554825459929698 2040996385194037 253124170616864770 79454560992695502) (.w4 114634788148155438 241578005507803438 68612736294918870 251857004876335002))) (.seq (.seq (.w4 251010196084955742 122484598155575386 14709960335232062 280427805829436618) (.w4 44552535435839066 273980802246712466 78607223813376281 179378289207479394)) (.seq (.w4 231728344296522778 55381827351806518 254946099781900722 289576571397413158) (.seq (.w4 123217777800972590 105208928549935822 238205811934693278 165585508618935286) (.w4 251014443878779210 312614450933081626 130256576587958706 7248726072427162))))))) (.seq (.seq (.seq (.seq (.seq (.w4 55385409357938702 246651800945105286 257339801208560446 86486397316047162) (.w4 68470899125193150 237498615673194410 251857395607607922 301108636083496474)) (.seq (.w4 187084441045501170 295902315473602042 187147373801309794 179269845688062173) (.w4 37793485314394873 50742953647087090 1201978810106538 4574065013891298))) (.seq (.seq (.w4 226520971327513010 82684633789700386 351640227549611950 3449522350757063) (.w4 164458689656066322 23582370524502382 42151610092029122 57493022782324742)) (.seq (.w4 165441962050920226 187117287764072706 129271341102472210 112950207710170934) (.w4 25551514335381834 289011650082047218 300552588241342218 80855776625630190)))) (.seq (.seq (.seq (.w4 69174998894185658 69315332683663274 57321053600029618 341640255256069730) (.w4 55663036025478758 341686168564207986 248894254652524125 341647243306148170)) (.seq (.w4 44544194811858654 251010106050151982 42900480786635046 159952100535772661) (.w4 341958563796423042 79590067151901121 248901891172927070 283799703175111894))) (.seq (.seq (.w4 341641561013424382 157141186084939254 251009397264684230 44544194811861286) (.w4 238768431334360622 251719140614938646 126736575956984158 69033849088968710)) (.seq (.w4 187156406350846898 97320082842000773 187117279065997890 300552519521865482) (.seq (.w4 226383931803114478 187147373841547990 318559371709981541 264235370974085126) (.w4 100279903615124118 25550762802089678 141797282324874482 341686168333385858)))))) (.seq (.seq (.seq (.seq (.w4 270435641610806417 42891108939794018 132086507487174809 270014859657282598) (.w4 273811872477544706 226376312318920098 329362177687621566 296182493343458314)) (.seq (.w4 1337214498840070 131387183529394178 4575327752490622 241723549178986586) (.w4 145600845270647967 23433932247990814 77977301090962 25545123596017162))) (.seq (.seq (.w4 235109144797316338 341640349623586750 294740755435689298 145455044012608134) (.w4 279575735765110434 141800194479555242 71676858375371 231444425264012490)) (.seq (.w4 94090666969859230 72130924260167058 82966851836905914 3177019597457706) (.seq (.w4 226526159589408898 55663036025477410 139689209463642646 226379585152263663) (.w4 87645969574331094 329396115172302625 298441882102464726 329432635346452578))))) (.seq (.seq (.seq (.w4 80152518734579957 133352878445234458 278879822458589162 318559517493231622) (.w4 25550762712964414 234827669987329266 246649928160317314 82025502443641702)) (.seq (.w4 86767133437659585 309695869053377686 130252655206666218 241867426238368026) (.w4 53277095994399446 112952260519857930 237639511975070026 251572347376440518))) (.seq (.seq (.w4 226245986043370462 301109555274515158 129270881560728775 274088365427460014) (.w4 83671883807660978 233279510300921934 301113566708701562 251857395610755422)) (.seq (.w4 76883564525594138 278594499068365466 98868268226773026 130534160038961378) (.seq (.w4 226381303288242610 278626685420242162 155452426508374769 263390336279838822) (.w4 187259730381971666 129271341149394126 187429518897909558 0))))))))
def a17 : List (Nat × Nat) := [(1947,12756542088156690734207063769347369169125368759003845851594769),(2126,12756542090409961764538068183242973433155202805204454989873169),(1273,37819165062036104307625399376719900397234450317336),(2429,289610070947907575609538588313681700395415112073674782),(304,3163253397094297805048371867659161921608688552547180486670),(622,130216874299161295849618042239898301666200958009483271),(582,50212358691839620518737685588334892810310453937772879464358879001353847406599),(1329,12756542090408591484073108415623940134412550595891352654037009),(1331,748702056481801144290872390845703024089742578108961897046135441409044060435130173693051807965485384731540166216186534063860095262724)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 68611993138697421 69033827666036654 332358869680200318 83671883807660978) (.w4 257343383120188002 300548890243699910 251716684001254382 25550762802357786)) (.seq (.w4 299324184376975726 251851962426270981 187148937289341430 159950562937602881) (.w4 67067123502879106 131660047179255466 277331259093485146 7248725881070906))) (.seq (.seq (.w4 45396311818047182 103237963848812010 300548890090217510 25550762802093022) (.w4 246649928297284850 55668589573118822 47224442172057354 70375228514646)) (.seq (.w4 3456106502357190 246651263973789310 351639527584373606 81841239771743487) (.w4 341329313580647462 181626442718579830 137009991484251766 61292441099902706)))) (.seq (.seq (.seq (.w4 277604698142475874 353745049397698274 114493814511568462 273666148557850922) (.w4 87613220456832238 300547459846047770 226243194313972718 233836696283322658)) (.seq (.w4 226522843925520402 343197498675889710 79979797908103534 71145826315995326) (.w4 300268243951750898 70375446355682 130542058777542854 246649928297290018))) (.seq (.seq (.w4 153058931515005798 351633394233836798 257910409129789631 157705806870023850) (.w4 78746599730387274 69177146385303802 135461458441995518 25550758576327098)) (.seq (.w4 191904381010642162 153019238374119718 78746642754773282 133920909326095566) (.seq (.w4 343196047137250286 226526120934580242 181203306900261059 23155347785450534) (.w4 6825770355072470 130538029804756286 245098306709553878 191903096827353918)))))) (.seq (.seq (.seq (.seq (.w4 159669100805036326 299139183194838223 227221381516297254 20478037097907550) (.w4 6966507821270190 226239496358667102 288867665588060886 246790712989784886)) (.seq (.w4 20514187798320462 250871945529855473 69456078758022678 130263353833490690) (.w4 187396701039166022 237497773701139550 231872015244136158 159668907584850250))) (.seq (.seq (.w4 187434810365382234 94788792301063053 98166131320883494 65941043231524730) (.w4 49332559184856114 23997251507126930 233279389944975070 251010183190092266)) (.seq (.w4 273667819310973511 112241181423634658 3593541313169586 335315104041733750) (.w4 187392590662926530 112950199027961434 233279510300920138 300548890038442362)))) (.seq (.seq (.seq (.w4 251716658231971550 44552604170790426 246649936846461430 78925459623843150) (.w4 23434963040150789 133350142481469762 55381827471867918 306466075040882386)) (.seq (.w4 134477932225042822 25550762802093046 288867665764353266 191903092531206966) (.w4 160091120184400166 109249166806686686 263391835384776262 226380233604924670))) (.seq (.seq (.w4 191904380834349782 100699971852146982 75930394042501398 170646363094583206) (.w4 16259154900618894 7107761002194234 51018887864844290 251857412945809022)) (.seq (.w4 245101820169100274 78322639421248846 170687049226195266 6826277154006329) (.seq (.w4 278169945689362062 82122822103010094 260577562147096874 78325620133924618) (.w4 72974077834498370 257343383060941962 191903049582840002 130543153915306002))))))) (.seq (.seq (.seq (.seq (.seq (.w4 251857395720331614 226383163089034226 299314812997272278 342203802175345685) (.w4 67061982457430682 25551926580940598 241724008565900846 68612736282467290)) (.seq (.w4 128855612946352026 53837279936842502 324616680023721474 6131454510702810) (.w4 1337214498833070 273814170246381574 25550762802089598 146583752895038706))) (.seq (.seq (.w4 241580002606121090 105208520536562390 324656932303210398 185708637156746749) (.w4 231728455790167078 41729273313560154 241726542807893482 25551102127446738)) (.seq (.w4 146583752895038706 68470881979401774 66217719542677634 17530375044138594) (.w4 178671904537904178 269303479717005978 129971107144475866 251853718999736858)))) (.seq (.seq (.seq (.w4 251009783843717846 331975281706206766 219462304735561 331929574598443010) (.w4 251010969254692082 331975281636868226 37366402555520017 292533317222993718)) (.seq (.w4 53837279936842502 238765283209971202 57218609041316478 251716675302269278) (.w4 159390864223306454 126736197829461550 254953573049501614 251010342246879302))) (.seq (.seq (.w4 259416122716396534 3171685210587702 37368197771068579 246932743286236374) (.w4 40463301573283566 154891327593579178 133920892194326106 159390864223306454)) (.seq (.w4 69174681067652654 3166733306759082 164880880494648398 57255704598879198) (.seq (.w4 52433246424997213 135466895665332790 55663036025477410 46347944549089410) (.w4 47225667298068274 273811872721469698 263814202495017994 774788521199010)))))) (.seq (.seq (.seq (.seq (.w4 6966735454404614 83246407042531522 4574065061596830 226242425402629198) (.w4 164875326989211938 146585707100050582 57255704598879198 97886898266382489)) (.seq (.w4 24423475655417538 277604710848069838 334047444598850826 130541268332125146) (.w4 44544194811861278 351640141758665294 109285200325281067 46523882592864698))) (.seq (.seq (.w4 68612203583309402 249459304855046062 251716684001780062 164875326989211938) (.w4 251009783838610582 85925756800960046 71146869879940358 334047444598857426)) (.seq (.w4 251853839522794462 185426672673167646 246644675404435526 159387595922675022) (.seq (.w4 79982916054359006 170085362879892226 70375446356310 130542058777542854) (.w4 164875326989211938 246790712989521046 78322952953861454 44589330560782642))))) (.seq (.seq (.seq (.w4 289288933241856153 227793651662660194 80855046538592358 289575733919418814) (.w4 83248898105476586 57215645256978738 185426505095120430 25552987557532238)) (.seq (.w4 251572347376443758 226527461020081118 100283875646609694 129978704881590714) (.w4 309559920597207038 240316629608110810 66365819885225983 97885807510593979))) (.seq (.seq (.w4 37366956525687770 265228456586743502 59850243969459466 97884506135531202) (.w4 181060365815581474 288302293288419330 283804234343455646 186412479250638090)) (.seq (.w4 185285771870409298 333664131727955114 309414355565611429 135604600875455514) (.seq (.w4 47084298635248270 307582526226766282 66639207179158950 255932868789077854) (.w4 137011889962161326 274371867579587610 250873264125975134 310740990))))))))
def a18 : List (Nat × Nat) := [(1329,302207133641107224183646414744210799419422),(319,4137955740934232818268818569928721),(401,4138042404292990677027166001274897),(296,39355690697635897263867388488855891672392392625695739841961818761817017688075),(2057,1373279898781411067707932512221538180174501598526628552734),(2126,23204014859754390063684976050926837518144251346961),(511,6800134163371492421864386137455200458610041834680096182755620899495227681202780864552),(2158,5798539499772977761226868620971020312585027590),(406,335255324598079244109088852434833405917470816381427759),(378,157158441655853315623265634066408391399240442389590361691063042054),(2370,1387102916212623292411349294934930070229536265591487271652706528832255534781062183864337624773012976837680520270426229421441530426534386126625425159218489756849756238126420421440567515963572515313130714957963270)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 25408311721792169 300548890088374986 186412479336749342 185285771870406986) (.w4 72271167826627006 86485709961891002 85218694599608238 68470881989757870)) (.seq (.w4 109847733587609958 4581581265635254 146726611946643822 251014443883370790) (.w4 333664131813809142 181063973623243445 310295008296501790 178809403534548617))) (.seq (.seq (.w4 133349910565688346 354554746355257782 75227075963199674 23714801677830958) (.w4 151648670567958182 307163534738915358 1337214467768494 273814170246381574)) (.seq (.w4 251716684001775230 185991499527166246 83673472813044914 69174999053701558) (.w4 68470881953712042 69738296744545682 357870979616540602 279160863373861401)))) (.seq (.seq (.seq (.w4 70375403487426 23300118146392542 4580877037145726 232896089884000346) (.w4 53550826979532109 174872013676285682 151647068463628706 232851314853483546)) (.seq (.w4 131387183779620794 185991495301402238 72273568693818546 4576075117431086) (.w4 165021618083922010 250871949824691950 68470881979406942 251857395622681522))) (.seq (.seq (.w4 56085161826952970 301111960510730886 159528496582431910 226521465248748690) (.w4 251857395764761170 357870979802015258 270006905130779317 226383154482054634)) (.seq (.w4 178807513705522195 151652862377397954 307163534738915358 7107296876495022) (.seq (.w4 248753521406050318 283798702241940910 130543935613509050 185991499527425758) (.w4 82688310394557618 4576057937037470 83676809993584730 69175973926079626)))))) (.seq (.seq (.seq (.seq (.w4 351640274902517674 90848928827218855 274932468185109430 273806727078550854) (.w4 6825980786180102 273387198971183274 81844375120580242 249039055161066546)) (.seq (.w4 131379899479559818 185991499527163518 79729876718785714 254946056796703022) (.w4 135467119107709222 137015622402385126 109856048685718554 186273348019881910))) (.seq (.seq (.w4 274371691534421594 112944388043120662 69033849121477046 185288589400415154) (.w4 285593003492711390 60874489250645030 166852549808029698 186267519829091166)) (.seq (.w4 114212653071408154 342069747820203786 300555826606318822 186412479360343022) (.w4 185285771870406986 82685707614488826 69457302789621678 301107996154988466)))) (.seq (.seq (.seq (.w4 226521465248743514 251857395764761170 357870979802015258 151645092527807809) (.w4 130534555339524186 220612736972916043 220753418659764302 132792449799755822)) (.seq (.w4 47641222520182806 214420124272760838 212168255737370558 209634903635335034) (.w4 207242297611458354 205836009352664818 23720526825461454 165021399013988094))) (.seq (.seq (.w4 327291628560783470 131802111707617283 216243878890111642 202597818757748406) (.w4 200064466655581806 197953331313448486 207664170763752942 196266822261085650)) (.seq (.w4 181064755309514682 1909686523334290 357794400245166 248755067774900154) (.seq (.w4 283804234292861850 310261701111649670 130538030068209014 197108781817597662) (.w4 69033849091721222 4576092297825682 192886622871027802 243411351067497826))))))) (.seq (.seq (.seq (.seq (.seq (.w4 236515776824547622 71955740956714 211842836274790 134481578751631910) (.w4 83677162277119206 68615180046240906 249466370246903706 226243190019788874)) (.seq (.w4 273850699176940114 110695560302897033 283805943636231878 137011890092840110) (.w4 111543876494362278 66366081762789562 133921106821317294 186412479336749342))) (.seq (.seq (.w4 69174998923414714 226524767943985066 332355682812629586 112944388029487790) (.w4 68470882053984694 146726444719873010 351640292144389086 274230395700420199)) (.seq (.w4 324761063849133758 251009788158345878 270050786809810670 131801196907537593) (.w4 10344757319893658 633325142474962 60729826149991898 79454560917460142)))) (.seq (.seq (.seq (.w4 133349910565688346 231444511163358714 332358238223146598 285915541475498710) (.w4 357829155311786322 254946099745072394 251716675457458542 165020393991510310)) (.seq (.w4 185285771870406986 69174998883698590 299282746723338154 351643088168098782) (.w4 94929997929414747 154990173209955062 304768815761007194 51017350325799670))) (.seq (.seq (.w4 186271745976370882 129271341152147914 274371867690471222 285915498522024578) (.w4 168113126949855134 132505111961866982 185991499596369534 185284350208971346)) (.seq (.w4 72271167826627006 86485709961891002 85218694599608238 68470881979402818) (.seq (.w4 109847733587609958 146726444504516534 304809746865265630 357966018652478781) (.w4 134476227367731210 300548890250385866 69315332683667746 94962725616819046)))))) (.seq (.seq (.seq (.seq (.w4 7252608491265345 45396311818045094 135469975232518534 251577432459381386) (.w4 185991499527166962 159529389915705418 69174999053702290 246649928256391082)) (.seq (.w4 99151996952356618 263400889014489830 186274529196180794 343048939985248190) (.w4 359134648146558 134476227318326778 300548890250385866 165020381068466466))) (.seq (.seq (.w4 114633151787894686 69457302789621678 251854213147592626 43038147283196774) (.w4 229900023781072593 236513453095586914 42999436863808742 246651749180182838)) (.seq (.w4 69033849091719258 251577432618245042 226383154413902838 165019182773638310) (.w4 185285771870406986 351643088167313722 273390785334378587 69456473876007266)))) (.seq (.seq (.seq (.w4 109426749482665886 238346304771394606 251012988015681566 303088219836222106) (.w4 351634171581760426 83953857037509031 34129899800958126 276197602499956426)) (.seq (.w4 56795919693976538 83673472849615858 251010178895121546 95496242266839906) (.w4 265080842967820042 129271341040211114 114352222463790902 82403901882436166))) (.seq (.seq (.w4 238909173060536618 165019182773247458 191901219802122570 251010440968734746) (.w4 51017350325800686 250168699336238858 69456095918885218 241860713178007454)) (.seq (.w4 300553734910057166 9219347269459311 56790400660998902 68613019605862310) (.seq (.w4 238627698184752302 265086350244518522 151645092532784866 352193767347126) (.w4 232291328415696298 251857412787479046 10721566 0))))))))
def a19 : List (Nat × Nat) := [(2204,4315520902216599673905853448639263985423966219),(425,4616580963559898330809905108480205686202294302),(1654,5632411464471377649330652796433440352697707858971403209425539842172919819),(2308,7012922498445103012530562497030546958495752432244091140156127162933534726),(1918,10684718981960047614820606093689920480361277916675928835710549149608132622),(701,593492994232261659443418066378711856906292),(674,19435286384882701426556169702101195322023622198492670650884103),(22,23204014859754390063684983606713210109576593260561),(1912,91336451496464582790955687019819067161048278456408508459028643870),(2153,3958555156454174569757595067359340564525973508),(1883,1336496264813625799759274220989863998244842515162756087816),(81,22331041210552516360694603246391669698088452775342936644843650713954041176385943150408368134256027138369118555473611626214984772929984716804)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 146724507620540741 185284350208971346 245101811509954586 168117842769025894) (.w4 22975746090802142 81844375078240818 186095563301389902 136306063633485222)) (.seq (.w4 65239460222404422 84514607900073706 104358993031007662 82404327084197814) (.w4 49752731551601590 45247117538951862 241442538105144586 134477090580404614))) (.seq (.seq (.w4 83674112906435166 245101811533943222 135464963110148926 49796617655092794) (.w4 14716505974444245 135609037731860170 52715305734964114 212371108987814)) (.seq (.w4 71105615167682 19775492126081678 56789322624214854 82545726051651042) (.w4 260583811317958574 11474239259215238 251572347376438910 226383154413902838)))) (.seq (.seq (.seq (.w4 165019182773638310 72978042141870410 245383290861195702 132511258039358798) (.w4 25408247009972966 299288742499131758 269168534987450122 134476828571146818)) (.seq (.w4 251012988015682054 72979296401562614 226522843925650226 310826698664151014) (.w4 69175153514060954 298719452986547810 155024733638953730 25408311567647046))) (.seq (.seq (.w4 301111840041796298 251857412790624606 146724507620416498 185284350208971346) (.w4 3168820639503694 343196025707368886 170226057625764167 276197602499959294)) (.seq (.w4 181064235834999322 119698967120125490 69175153539746094 289293181065301038) (.seq (.w4 185992272644874590 72977423698039986 246790712995025334 351636645607839054) (.w4 135741885210728959 108158493130298394 285911473980377382 134059602556820226)))))) (.seq (.seq (.seq (.seq (.w4 24277433895165246 51017788353220822 306462969984910654 226243194360106622) (.w4 165020393954023714 72978042141870410 191903096831414710 271948128292247846)) (.seq (.w4 134054577509698894 7250478419085618 45396311818047182 134477932225042822) (.w4 246644675517681278 228074549925619466 229894895572950334 19782102080356354))) (.seq (.seq (.w4 82544270108328998 56085330313807782 130534125923929866 226243194314498398) (.w4 146724520467831074 185284350208971346 246650108565456922 3493984023549262)) (.seq (.w4 81841355685824605 69175681796737142 251857412768074810 300547077554604151) (.w4 311670562033933703 318564830492560162 265928679013679642 238346154448849890)))) (.seq (.seq (.seq (.w4 132082629012293750 7107760963525954 50735875289580210 306462969862489514) (.w4 251716675457453694 165019182773246242 72978042141870410 246790665744751418)) (.seq (.w4 155024733783659854 187084659995120054 277614146980613802 229898662432807258) (.w4 226383154304714046 135466745470589794 263502672429385274 7389240099275214))) (.seq (.seq (.w4 24561764767696990 82547955097864478 226384202215655534 78329764687185466) (.w4 245376160990564662 72979871920888630 83671883541452110 185990279682396754)) (.seq (.w4 226526120928416182 251577432618241662 343196047138036702 184017665819449639) (.seq (.w4 53271185957131378 83676779967349810 184297439831855530 213131386621114) (.w4 164596596644061734 100286319483004682 174873654465701763 137009991637339230))))))) (.seq (.seq (.seq (.seq (.seq (.w4 213131588339178 164598104131052070 126735807028727870 135044996908257006) (.w4 68612736282467290 355860251931772826 83670543573125422 251010934889583714)) (.seq (.w4 133637187213043466 212396872237110 4574567527816954 299285190540205134) (.w4 133922580163134502 55667279577549130 69033849091724406 336299914405288882))) (.seq (.seq (.w4 351636718730809926 275919245558718203 251010913394165618 89298518487633411) (.w4 332497433931490390 311385659389320270 75228802481979574 180642010249109130)) (.seq (.w4 53273208858805298 6967242302228318 133915704038719494 112944387934852202) (.w4 69174998990918058 69738008982259626 134479693400967098 250868694239746766)))) (.seq (.seq (.seq (.w4 68470881979406942 251857395622288306 49330483686516490 633342366386026) (.w4 256107750979601086 177259062032934005 96339928317362202 130543467321297386)) (.seq (.w4 24101324012721166 35264729043633942 919975570114046 151231847967300242) (.w4 270294741071497306 37793528380066002 249324275438650406 230043205314354090))) (.seq (.seq (.w4 85223470751750542 279016050187374082 250871945529855742 183877615418805998) (.w4 183596909125241162 87750603697751598 86485709994396362 68470881984252846)) (.seq (.w4 131387183643960662 69033849082023550 251857395622288306 86064535990806282) (.seq (.w4 306883275405070122 283801283519775782 66366992397829610 183882915187459686) (.w4 25549478448009798 246891366721066086 493816068777210 281406362514554882)))))) (.seq (.seq (.seq (.seq (.w4 94374915411646882 178390176092719638 37366956411524110 70375468238610) (.w4 283806411714004582 86067964232664770 252981255454792098 129271340991585298)) (.seq (.w4 134201568518934326 289014575221512834 251572347376443130 83673459962747890) (.w4 55667279577549962 68615132676822134 69176046898710426 69315332683663274))) (.seq (.seq (.w4 251857395622288306 87337151980474006 65240388028146270 254955454412430238) (.w4 61441223302643842 183881944692884518 25549478448009798 69033849095260606)) (.seq (.w4 231446933642615730 312615138127845954 132082719242652382 351642525314491063) (.seq (.w4 351640064490644063 211782991649563 306878121337885402 14714371352370070) (.w4 178387062291243586 60737767783466034 184158983035881330 79454560992697994))))) (.seq (.seq (.seq (.w4 133913711011367714 159107177374880874 87750603697751598 86485709994396362) (.w4 336294317990546498 130538030068208198 231022693881153542 241724008781912498)) (.seq (.w4 135469975232520094 146304232254807026 65274687713385438 270291966413578781) (.w4 24277927593186318 40743509321647890 246924062924407938 230323872787274830))) (.seq (.seq (.w4 241583275429009710 135466895880955110 251572347376443130 55666699779775474) (.w4 249462805213418614 351640300733534270 332493821910097659 136586228807574034)) (.seq (.w4 16819497851750238 214484341817542 307585760323771418 164598104131051834) (.seq (.w4 184297439766055242 69033849118198970 105208928450580206 174870330107299742) (.w4 299318308893428834 0 0 0))))))))
def a20 : List (Nat × Nat) := [(1261,11430309787013281366739481996205164872202775487250189105377570382823014414),(541,5207526208996415589081221732025792923265384470),(1889,39050494454044337694943645658258751627),(1608,7012983178075729009831409665135962617458987998553472122624480506689077265),(1609,2832521345184862068320919300816785322115579921),(2528,1025080548854740112622702813326),(896,43847491334675653839964027459451654821194054074440),(1819,104500688589291319437825018946413528267026284545394477799393443854),(6,247521052043761922985118882551959168898551003762727068690657132891536629889845260849741180802978619179020),(611,499105397870406274939492915330717697328341605012659631512359448970540830311894748734024720390),(1640,337599987421892548144988743791834665713670),(2221,4315482789262195386041641132350467188313153579),(2199,1940339077947834633961269083352923170715025422),(1734,2312447264810770937560815832236104),(1982,12756542076939392394431507121458703952633401182883295753543686),(2126,394198044861488524691825329266657510509820704974152035563704543605029489120143113439777267718)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 183596518456758569 299324184556674014 67346369351717997 178357316451634998) (.w4 133349923671574618 249183331903675502 228495092942438530 174870450581346606)) (.seq (.w4 134477068966632410 164598104131050078 183596909125241162 114631463973619246) (.w4 105203379291490606 146304232038664094 351640274873949174 72123521081659))) (.seq (.seq (.w4 61579641496346498 230885362317591590 252842618205446746 129695215608994842) (.w4 274378202637864758 332362017891356390 133920892351488022 164598104240757742)) (.seq (.w4 183596909125241162 183733570756085294 79731358525360378 109847716407216430) (.w4 146304232039450550 301116371252878326 299323926871218470 274235412145047977)))) (.seq (.seq (.seq (.w4 134063317559479042 280560357103964890 227086743044825746 16678601445016014) (.w4 265229733212520642 25545552949350014 241578538096331198 174874062492211930)) (.seq (.w4 111543150608189626 69033849121476906 183596909097979018 244116765138556022) (.w4 300552588241342190 251575946415381426 44723423820059754 37796410207048653))) (.seq (.seq (.w4 311424537580605134 40744213696283313 254953495680057910 311383056849508702) (.w4 236511748024243050 231027650474222822 279016788964740874 251716675302269278)) (.seq (.w4 183596909097980486 183733570756085294 69033849091727726 251012223367846834) (.seq (.w4 279057986331941878 283519074086228265 311383739588354626 355855446000081946) (.w4 180637307259919874 71925687451658 287744884034568770 112944387899462214)))))) (.seq (.seq (.seq (.seq (.w4 82686772711461290 221594544881600430 241583387244305206 135045069912087254) (.w4 68612736282467290 246649979693107098 351636701550941290 19775247102812027)) (.seq (.w4 180640734818538202 341360068692609798 129270782839692802 62417812843986950) (.w4 126735807076834662 240316041036892078 244116198196452050 105208520536559358))) (.seq (.seq (.w4 246787289736087454 293905504515988322 111534461935755958 53130255418722062) (.w4 184162728299005810 79454560992699026 283526113539593230 135045069912217998)) (.seq (.w4 250871906875022038 183877615418805998 55666532210248010 69174998926690310) (.w4 68612895073044394 251009775332558746 246790712968158198 180637706639412143)))) (.seq (.seq (.seq (.w4 154600133437489834 253124960867780194 285918354581688034 236513444687974154) (.w4 246786396588287206 279018833318714174 69174569429961006 130541633343391642)) (.seq (.w4 251716684001780062 83672901599040618 55667279577549962 226522594611500150) (.w4 279056444438682590 68614140622085153 110699331151397282 356012044263618))) (.seq (.seq (.w4 248620364581903526 66358067451992522 226805388405833734 268175286253460726) (.w4 111397826027787370 131384048226997362 31605265520502538 353731672736646)) (.seq (.w4 49336364513035526 246509315326155142 223140067375784130 49610701269041470) (.seq (.w4 226948586624190302 48210550546045230 164598104256086018 75338746442354414) (.w4 81841355920313134 68893317761666230 248761385617793530 83676384937319322))))))) (.seq (.seq (.seq (.seq (.seq (.w4 130958532069002334 81841355920313134 68893317761666230 49336364618293754) (.w4 154609079752268714 184160619286438082 146298244852942714 55667279577549130)) (.seq (.w4 66359239773328502 226944811634196486 351637637831266030 53975449019909251) (.w4 306882261938284502 183734489829023070 159106150925012594 111399341237965838))) (.seq (.seq (.w4 295096931556334626 336856735360419549 295065410971441610 223143297153044682) (.w4 307581787304822370 68613015445379378 183594606993803558 6836001092995278)) (.seq (.w4 164598104256086018 183733570706018030 53980980019701514 71148420486465394) (.w4 154603535050416246 134052644510704998 250871906903336178 80716164458155342)))) (.seq (.seq (.seq (.w4 82545064572815286 37374180568273934 70577087909582 133920892194332102) (.w4 183881210319805422 112944387899462214 25549478448010338 223146093231019110)) (.seq (.w4 134481918059550926 251010166016117726 134060529013597962 184163303586735346) (.w4 358812346243943758 56790198884567346 251577432459381538 183738415541984246))) (.seq (.seq (.w4 237496738661339198 251010166016117726 17526933760085770 76633905480278654) (.w4 82123805667167022 85360780657101078 48063954943543594 129270782613464286)) (.seq (.w4 259735057046115442 180637169804182174 57492554879535498 216288120997210) (.seq (.w4 325598204648423426 164598104067220494 183595500348706878 183733570756085294) (.w4 226805272223223410 231447655134730546 133921214426979226 260723578304401134)))))) (.seq (.seq (.seq (.seq (.w4 251716658218864394 241903289208873310 292384651174415441 292420578525906510) (.w4 14710561763823817 260867068925642662 169800125490596614 258044210237865990)) (.seq (.w4 111402644996032210 241861554951754866 146301642280865430 183596909125241162) (.w4 231448406851782190 251012558365203698 248761098007682034 241896662076695178))) (.seq (.seq (.w4 124767617886391793 81842227566677802 82405181958719054 68612207898463718) (.w4 81137620970309566 71145826242595070 241724008635502318 184163926475704579)) (.seq (.w4 265227671690610386 111536935728389926 164598104231579946 55667279534557514) (.seq (.w4 159105957697361014 135467789184469982 300552588165585502 133921214426979226) (.w4 66219003909869294 60736298902160994 292355042677556710 292420763219463262))))) (.seq (.seq (.seq (.w4 292387752085364081 119846271668784866 81844362146285494 241861443254951546) (.w4 79306813912457866 300552154265357278 184303422784605918 112944387899462758)) (.seq (.w4 251010166010221666 34693454143526222 226948792802155742 328559622211473166) (.w4 69175153514061978 71145826415746658 251716675457454810 114316197330096190))) (.seq (.seq (.w4 112240661923694494 180642186321661530 154602302081926654 132086223783011046) (.w4 23152036482851214 54826638388168302 211121275470410 66359759658359726)) (.seq (.w4 183877615247236530 183595500348707398 183733570756085294 226806122706962458) (.seq (.w4 351633853932575026 203154820034101835 200627777295030154 201753621458261890) (.w4 5735 0 0 0))))))))
def a21 : List (Nat × Nat) := [(1800,43847524802126506706475726437823294905080814862408),(2431,159213866046569143596325476308873815676409748080165565695114207239),(1982,2832521345184862068320920850428855906637955089),(610,45757593177975216953534677971322707120075970545804766904403390155755183159678670253203468),(892,153543024963568506460930236),(576,104501693293443496966033672368518153351329240166586437586229903388),(1884,39879436336451296680724117695274278929),(2077,5132006768937877483627365341945886),(288,12756542085919132608429536241332603334167650101660371378118662),(2233,495500645740203621324469578040898929008645),(505,19915268213464082661315225630560050880149390426156),(146,856077047351603220440538368730370092161735973354597014569456739950598),(1433,121739736796053660264109312299690721419197699174825288819867696)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 209775400597002073 203582994065856134 204849760305616678 205975621558933250) (.w4 206398959340951270 207523690982348506 208649556530632378 210056888465692310)) (.seq (.w4 211042016525489778 212449348460680782 213575214008833578 214701079556986374) (.w4 215967695478396398 217375048888423898 218360194128221642 230745797473670586))) (.seq (.seq (.w4 65942215784339866 66077657589816830 70388276987054 220748505033677910) (.w4 248901852678789142 60875030551796970 86061667948501358 303500580673099178)) (.seq (.w4 184160619421049018 129693686711391650 285914785517604442 86349740035219062) (.w4 342069739198548962 260578949459152274 68611653831560442 82545051701020582)))) (.seq (.seq (.seq (.w4 37371315822593614 251572347218100810 83674791424236530 183880243888589962) (.w4 55666699792359774 130117415088100470 223146093311232026 191902491218483402)) (.seq (.w4 193449589947569558 192323651384841582 251009775281183734 123749367240000642) (.w4 241719992881317822 300553734910057166 122801801818446543 105064265351629114))) (.seq (.seq (.w4 274371240496793534 95634488669182594 51266549715378526 260441811355108766) (.w4 287853509205104946 70710464684498 226806646786040046 316983914436824726)) (.seq (.w4 68617478014438854 98166917202904998 251012988015674958 169774730445659122) (.seq (.w4 353744254771596038 74236478692842 241719984187705262 238348233210272466) (.w4 300552188625231902 226943664744764522 269481115348571250 117342911124934129)))))) (.seq (.seq (.seq (.seq (.w4 18930242560394129 114493810217885351 289293193981922566 289258010707958446) (.w4 125053631771911654 68893111632989714 169807066355408482 61572932726759078)) (.seq (.w4 332922051571948738 164598104286232994 159106284080010358 180642186480129122) (.w4 114493810175282699 342069739294238422 82685779566365450 109707197962194570))) (.seq (.seq (.w4 83676114154229262 154568733741616266 180640352352538122 184017184595715294) (.w4 137009991528551538 251572347376440722 112944387899464690 25549478448010338)) (.seq (.w4 159105957647422566 194324526323407838 306886019780380509 47368320571477718) (.w4 63551048442121954 34701890495252066 133915892793279974 37372866358216238)))) (.seq (.seq (.seq (.w4 183981004781322802 14709122815822494 169801409917165430 126034529082477318) (.w4 289293279850866150 62985646124113526 251572347376438934 146301642280868850)) (.seq (.w4 183596909125241162 226946009814729430 19781277359735846 134059615531337471) (.w4 57500887113730022 53138501469799026 183733570755692402 260577562177243162))) (.seq (.seq (.w4 300552588068065034 251010934776208366 343049962255459075 315327962729351946) (.w4 82123397626398814 62984744133527830 56795876905128974 119558963934596578)) (.seq (.w4 75930394066881718 260583811317958574 191896804651503370 251716684001780062) (.seq (.w4 183595500348706878 191938409966929946 136728516751205457 271949996653348398) (.w4 119845627423693486 68893120214404110 111402142423256254 134062441481440858))))))) (.seq (.seq (.seq (.seq (.seq (.w4 83676118500974750 184297439831854218 221593402527122134 285345259887467102) (.w4 251010333617229550 136595242683967242 53976896324834318 230323924235518490)) (.seq (.w4 332500461663883662 159107903208890174 183734489860740202 232260186867439770) (.w4 45107917862672682 37366509702938630 266914266902893582 57493203274633514))) (.seq (.seq (.w4 79314282734486630 164598104131047150 184297439831854218 159105957697356502) (.w4 246649936846461918 63657238556121958 281413281706608406 287746640643949890)) (.seq (.w4 67071396852860322 221595146164571950 274624009206045542 238761597977034846) (.w4 115337290393915594 238622505474395174 281413436538029946 7390498618937086)))) (.seq (.seq (.seq (.w4 211125560608166 23152053444215486 129277517197935654 293793598202778738) (.w4 251572347376438910 146301642280868850 55667279534557514 72977994815837302)) (.seq (.w4 245383290866831786 7429758964407142 80716293529606773 56790568072972198) (.w4 95636738259257522 281408553009481594 51447697615688818 775836487321382))) (.seq (.seq (.w4 23152066329247762 78331087579186214 300553614435881258 183881210319539934) (.w4 112944387899462214 25549478448010338 251010166010221670 191903096826174262)) (.seq (.w4 70583825482424239 68895031534880734 82551507219318382 81844362069213198) (.seq (.w4 133349910589671198 53130255190663710 184297439814158194 72976358580617942) (.w4 159106150899322634 134482119958665618 183881059976551266 335274303047015390)))))) (.seq (.seq (.seq (.seq (.w4 49338198687416438 52707712017178022 633342326277298 24559445484830726) (.w4 61441545390326446 292387644683518514 130538124364682354 83673459962744542)) (.seq (.w4 55667279577549962 251010917585327222 191903092530941554 131387153641049866) (.w4 263390336470780111 228636199579624274 52707712017176886 774264528766130))) (.seq (.seq (.w4 24699431354040338 315612306662163130 180637706636297938 260577562153256526) (.w4 133920892194326734 164598104240757742 183595500348706878 183733570756085294)) (.seq (.w4 251010166010220146 191903092530944154 79349467321667338 184156878538478605) (.seq (.w4 52714339405333970 277042482414552242 81140343932782062 134477932255059186) (.w4 251713084864797278 184297439766055242 135464688070495858 318109157119955242))))) (.seq (.seq (.seq (.w4 228637174739961210 66783939198124494 39618893658785162 776356147298778) (.w4 100697675065917458 278168382344069822 61441545207482654 75930394000818738)) (.seq (.w4 260586134895268878 79310292782750302 246651156515068326 191902328026897206) (.w4 25552369030334490 146299172608607790 183878551672132710 251715910844354986))) (.seq (.seq (.w4 133919397657910262 300589280117335578 258608388406578249 81841368541105234) (.w4 134481883614480594 23119520195742810 273383140379395122 57069088176021722)) (.seq (.w4 24138238047756826 307863262221107398 25547837871826262 351633969722492462) (.seq (.w4 301257121719552983 34701349330027198 82545790392927942 307448935493207974) (.w4 124528550340928134 0 0 0))))))))
def a22 : List (Nat × Nat) := [(1715,348490520370509940471428853418340268523640),(679,862822795393607091186155409448827483955771747661973990602838844899358),(2365,282282369254773580851658825733),(1840,92798230332100526060787843733122071607066277911281669),(2359,1569464771203529767779976655716616936990683307980172001310),(1914,474341847349695728440547682648202431447668292200936065134702536015927930742087685),(833,1257824460501553204378184720557),(1961,1140306896264117593054315322878326746927516768856332017690),(1696,1569464772391077921139131112313085426745071341003621941344),(899,5196418037226670146068645869768926477814022290),(2324,98738409458202843283835939193177779837649959787785877162253590535),(2485,22107687944108728255913121641589559550441296060446),(2135,345766765769636482949330969335237173297169),(788,306291020748082965485903664451656233336862),(757,28299558965862255089245013476457066279789645605265299687414572082103524931678351898922923505897054214),(884,349397001448528813937471123675627336684198734341366729407669458134006801569227702136015223546049733120887724468086864404533339078662)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 25547837940501969 4857490027513390 10635053179184906 63683934701684482) (.w4 66639207179158438 37366861929056094 233279510369735710 44406476690889186)) (.seq (.w4 25551123490209930 351634661335041582 281411529572126163 39619357525352906) (.w4 61010760186920962 184722980893951014 238202371664580050 351634313339145966))) (.seq (.seq (.w4 6122117391355347 181481204163355162 336301623728734214 130539039218144298) (.w4 44402825830400726 24145005936092938 238207594519789574 351636718783370570)) (.seq (.w4 3308381116211659 84101546701196974 86767313867312510 54538807098281458) (.w4 54819031981429262 211130075513462 24137233125811546 231307111126601306)))) (.seq (.seq (.seq (.w4 37375091234773254 69175115040885718 126319508705314730 68893669950557362) (.w4 307448935378523466 236235070711734782 134483889395407422 83671832050729686)) (.seq (.w4 130541290019163218 6090150924189834 39758561926125762 66359759426748430) (.w4 352583566069374 295204662195724038 39944993512822090 105065996185575001))) (.seq (.seq (.w4 135320673561412082 54540408913340194 170372026220609954 52294789525734742) (.w4 11330843184924282 70375187350186 6122289055858902 67348581194340546)) (.seq (.w4 336293368775903054 233279510320977086 106615629113792966 131385959429506286) (.seq (.w4 111254683228245742 238209256538050002 236372694137114238 227502206934030894) (.w4 113928287463348806 69173212220293126 19633152420283030 191762608449716354)))))) (.seq (.seq (.seq (.seq (.w4 111257088607981274 77018658475681110 249464540641958838 68758155162880174) (.w4 115195736670014378 151373925578378430 304628348700660870 48204614883542506)) (.seq (.w4 307581782948249918 2188352620666310 180782949561732698 124485562060051018) (.w4 235809056988925010 134478679600077374 25547837940508730 23119932762162734))) (.seq (.seq (.w4 273388023626400242 131659956864618706 296191418086788718 1477956251092902) (.w4 191762608217595062 336301430679216774 164879626232202478 25545552911996026)) (.seq (.w4 362332767832185390 124528223919741554 230176181574900101 34692772585210802) (.w4 86880229804803782 129270413263578458 86491602888365230 354310670710674150)))) (.seq (.seq (.seq (.w4 39619542433204138 87475961864847678 71509076279550 68615377703600134) (.w4 336301623942517786 56374854101705250 165017258558036818 124487962946639014)) (.seq (.w4 302097101341137454 130541290019163886 75228827280320266 36943627276588010) (.w4 82551575965142734 181764568603894218 258610986983292934 336301623743941714))) (.seq (.seq (.w4 25544002354218546 165583326843970082 124490161971598478 362332767832185390) (.w4 124528223919741554 37790526101853141 224410548736560846 43420034278555682)) (.seq (.w4 43701092796670490 218998241428142 307872745686113358 44403457425875322) (.seq (.w4 164879626232202818 239892677629383826 235809460763430018 238209256559942206) (.w4 54504392665403006 57070801789718286 56373908945306130 159809473469914903))))))) (.seq (.seq (.seq (.seq (.seq (.w4 90853695994268734 158827098272762458 280001302599238706 131659957003690202) (.w4 296191418224545390 54679377059063018 1477956251092582 74945081496899706)) (.seq (.w4 254945966598195110 258607228828066354 4857163524014806 336301623942519638) (.w4 160098383019581986 159671476018418102 238202302998581682 236375821014994558))) (.seq (.seq (.w4 351636624289107674 147002362029575635 129975269102258318 1767471659941922) (.w4 635696015802570 51018905108807690 234968403178492074 191764875962421370)) (.seq (.w4 131387664648578286 246222789287543510 351642877521494154 79730310699983411) (.w4 249886684204173230 146870626494389242 131387664648577586 123641076041484618)))) (.seq (.seq (.seq (.w4 137010309390338214 133212471630170754 317859686967214610 224412769473725082) (.w4 129972395621687514 296183382148710434 54678268720520710 1337214455710822)) (.seq (.w4 232287226892322218 280285870136304874 191764875962421370 131387664648578286) (.w4 4862957445382870 54722429887120622 104359740367375245 181204977482405046))) (.seq (.seq (.w4 137009991528548254 293089889016284210 146860782667368274 134757813912279530) (.w4 25553073596998194 44402825830401582 141798871413203507 302100228076935334)) (.seq (.w4 212397121766931 66359583377006522 267479119523420926 221735995490240370) (.seq (.w4 288768872920193326 129270799792284325 82265067269592202 82688911631256354) (.w4 236235147833706414 47402568570572866 61018512336035761 351639540501776242)))))) (.seq (.seq (.seq (.seq (.w4 77054223839567795 67344355081527762 78531339945306 302100438560480094) (.w4 226802931570118294 177365892127332658 184868803727393738 302235506504958110)) (.seq (.w4 169942190132758030 23159741412999182 249318485760614862 260444053249792938) (.w4 48209579878318342 185003373474811138 236229319629283250 25547863769812698))) (.seq (.seq (.w4 146442993856218670 351639540501781038 77062771013748035 66085576496482946) (.w4 281123474439734978 312058776449124210 185003373474810598 332922051566182198)) (.seq (.w4 131246420373471650 37790526200157138 134757590480913446 82687004675481142) (.seq (.w4 109988458191063258 238345750706588718 249885262540115462 68617142932413378) (.w4 362337608042486454 308009630546599182 130536573858555222 302097101341137454))))) (.seq (.seq (.seq (.w4 301117028354821782 60446967357613834 131667009485997482 191764875962421370) (.w4 246220384095379834 184441510216536134 130534800037978674 131387664747010606)) (.seq (.w4 351641804018224594 314478778878566963 59041728000885154 66928550708842274) (.w4 185992878308662498 226805276657914450 51017350328162610 51298833841063198))) (.seq (.seq (.w4 351634175876859542 98202578530240151 258044184261887885 111959667894984362) (.w4 185282713921982042 226805658856002726 353928989448498 259838674483873194)) (.seq (.w4 14717729797112046 178807217592013014 8798178353022002 94083030300296478) (.seq (.w4 48767667919195538 226948582431463882 238345742113380654 249885262540115462) (.w4 68617142932413378 261569566380071606 234718786 0))))))))
def a23 : List (Nat × Nat) := [(2162,20006110209182624944012890992540717547079497695238),(23,742781856998157596871310417937),(282,7768447628588946031512373977792524),(283,121236129548123023002499112438006286180759517469392900),(2331,156339204934266824030901172423586800965479462109892788974738685964),(1989,10160597424296712429009556036386818178003645713803627149472988857431580681),(884,104501592767848786130760299799883978356952582703798641917991985158),(388,19915257064449455784933190649643567615805206323230),(2051,7012989916416640143819817210679169109659432301699825385668871792126803973),(2028,25211525806825557053916564421147944501011279526977085738500232),(1997,2832367524427264577183059974807641568489668620),(2188,856077047301318962535062735874415150757664904932222006280690744827910),(697,10304097980428391741310521711222908),(485,517457870347414653266671139477676264316492965381171010155966455182239633228124619549404438533),(1790,2884976720701105787521125972334208070340357941169292931421313505337504069693328286237226488455697533032811048726338567319686157279830022)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 83675946806877177 184582891913941586 235809645608375442 124486318083611194) (.w4 308049908893950302 83678588161032261 25551368186299630 186412453510321314)) (.seq (.w4 130543420225163354 131387664747010606 308048367000161746 137011903026893245) (.w4 131659957159272666 7107296854737066 51298825243526762 294496684260787626))) (.seq (.seq (.w4 329262696317784186 25551836606174538 246220384106513646 160093156040058198) (.w4 159671476018418102 130537819634995634 300552115705028974 154428009397690762)) (.seq (.w4 133349910606710970 24146200988295058 329255360449808294 301539464318753974) (.w4 134481883740709510 25547837940508730 351633969722492462 135319659889992327)))) (.seq (.seq (.seq (.w4 117875568615556702 23152302703444974 54819032027037970 67345914008241150) (.w4 9922725251450738 65799974864224278 356417901867761666 223139474915132522)) (.seq (.w4 37367020988078274 233558597295868090 231168439454210538 235809099964031622) (.w4 134478469301997274 25547837940508730 301108004741908014 180892348040152302))) (.seq (.seq (.w4 284362206530569254 270850032991014518 191764875960327090 154890808189192378) (.w4 300552102890116246 238209256559939026 301109555019583102 83250950189590282)) (.seq (.w4 133216155662780746 318559599218852766 71509088600350 24000760508907526) (.seq (.w4 110973908371309230 153765049751374978 222723953922216526 44412167522556170) (.w4 134483889490821258 83250208166193210 25553026258767314 311005396149405230)))))) (.seq (.seq (.seq (.seq (.w4 169947606035406237 221588120864166 23294165321713914 4574567645382570) (.w4 191764876233350066 154745895877941874 266173901569333806 69042005222033658)) (.seq (.w4 354173124568587663 68893094421662898 249881916765178150 185002463085403058) (.w4 66366476883003250 307581782948250726 135185279116451270 110973908475773990))) (.seq (.seq (.w4 184441505892994178 25545553085666434 362332767893397870 124484849045019250) (.w4 311005396148886062 24146961450603237 181060872565885170 110980853556250810)) (.seq (.w4 185989626855099522 301117346239026302 302102190877383214 238209256559939026) (.w4 43391821916999294 43700504318772598 329255360449815390 4856798462413954)))) (.seq (.seq (.seq (.w4 307872316034587474 185145219133547042 83255714332087474 124491480572567918) (.w4 158796562368368366 130261223784776742 80090477691566 83819222455484422)) (.seq (.w4 4857163524014806 301539412789371126 159530828718607450 159390078349152686) (.w4 301115125693620870 302102190877383214 26923315281333714 63124828747140794))) (.seq (.seq (.w4 18366807069364014 264517850989530894 289428626990501538 37366956397494938) (.w4 284366926575763542 27523900656779778 24278979858990618 492587711268062)) (.seq (.w4 51159629648166914 230323924160021922 148417828547271062 4862957674374286) (.seq (.w4 351633969741760066 65798845599622379 69176656738847022 39619709949116418) (.w4 191763836810371250 240597859763949274 293087913403030794 236237093571334222))))))) (.seq (.seq (.seq (.seq (.seq (.w4 125611917294870727 237075664334031070 114073436054821454 137009991528553934) (.w4 112101891350927930 114178990290702650 68898235524392442 78464141495044322)) (.seq (.w4 65798845322433566 227362737560949950 318559307079025878 221738722782413930) (.w4 80575701861998790 112104751785510994 155171063445921930 229479593889042510))) (.seq (.seq (.w4 130534800027493610 238207418313284154 300552102716442942 229516848270475402) (.w4 232287926783649049 50877347273311114 211121264984998 65796800945260374)) (.seq (.w4 178807578160203402 131241777466643482 186271746244552586 137011902803284138) (.w4 254251960077067798 294495301301509174 185990443061156786 114357191709501498)))) (.seq (.seq (.seq (.w4 235810139515717534 66122166350717322 276200484268345157 79871168362650782) (.w4 71849513719244778 236231917939528422 56372878360779326 235810392782476454)) (.seq (.w4 78463659427604234 257763885058067234 137010433921845666 71856969765424394) (.w4 18937621215643462 69174998900610074 336582690723011518 16259180954459190))) (.seq (.seq (.w4 318568820515344098 236375821130203798 246227745705501066 185993779996590218) (.w4 235810392750231626 226805272379335006 96447174967367986 250726607996132078)) (.seq (.w4 25131157186612878 98034142760211174 37793541265361078 66505273042732070) (.seq (.w4 71109632655842 48767096688017418 223286951196826058 84234756289005398) (.w4 87471533800884466 362337608314587038 185989068509355274 302100227978893690)))))) (.seq (.seq (.seq (.seq (.w4 235809460715461234 56365512491999582 185431786908393838 133780171977987218) (.w4 300552102716442942 165438564927969659 343051809138081902 317433540331250526)) (.seq (.w4 774058569964598 24004729090146310 240592830162469566 44410660045783706) (.w4 164875636381647574 225397961849900990 56372367237257402 236237063408517258))) (.seq (.seq (.w4 83253493875674842 56409720580672978 133349369613852545 184868915292740002) (.w4 129692118937569462 69175961032396598 254109294209082174 249466185393183794)) (.seq (.w4 184582853301183630 261708702180774474 68613015405923442 302100215108804746) (.seq (.w4 109536710572186170 114218047748507558 266067428006208215 254111806914104378) (.w4 98026102549193430 236235070515513526 66218741764689010 137012036153058494))))) (.seq (.seq (.seq (.w4 134343620040269034 71849139110517810 268461945307073390 134056595982451226) (.w4 24419696120365726 66639202884191842 53279239189896110 164738858846592434)) (.seq (.w4 226805658874218030 121534471701633330 99434869109623006 185005070103288402) (.w4 137009991528553934 69174998896020346 238347923850992574 184582853342600242))) (.seq (.seq (.w4 78466666851535986 83251853053202734 167801545312117130 86767313791689366) (.w4 135605756270283522 23582752864797210 79660923422306 330951726734842798)) (.seq (.w4 55666704075791794 226946121532380286 122374713390769930 79871013795990414) (.seq (.w4 77057483812314666 184861725458238962 137009991528551562 294500811740746314) (.w4 232492790 0 0 0))))))))
def a24 : List (Nat × Nat) := [(884,1557195077659924140853149768505371451519886847150664065030),(591,60453412149110868246331420),(1692,1557195078847539201891753053438347630650848202303056519174),(2362,6626370783133104077198886099019958455699914598371248007619234685641695238),(2097,12756450135438300484040454524515582740184357975449115780775940),(615,8397395477290141453546436550574110),(400,104501592688149287418830900375294818190388583223625472698411524102),(1806,3642908102324385253424735685005315961509249041424339772570659887431552009238395011076),(2229,197472700757568716538581954399966140353178976314214701950621712414),(557,197481237689492370104184243306546391648954895263874295612653682716),(1804,1617701300868572428643197673223636788560805875593350022071435584208901),(1693,2330463392472890451923431513855209223302674275528211485248613210315043911304067835734129714941630138825097221),(1773,1743859745708530792635927579643268226256902281452822777181477070823536101974168843820935958378518427034002574288468377259002521198554689186437866825882106232837)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 236235147968191413 180784117862438014 146442079174330550 235814880964187258) (.w4 254244667326530598 80574580864388614 68612194992588882 55672734310800054)) (.seq (.w4 146445343269520086 130535740755874938 238207418408706414 300552102716442942) (.w4 58344276926694979 24699435649533350 335029660771615406 317435516089469230))) (.seq (.seq (.w4 249466185498167210 114355061488289974 240592830449780978 44410191625913906) (.w4 261571679774638806 185145219133542722 56373217571181746 235814850943453502)) (.seq (.w4 124491527877499450 332464402500754034 159530828718606670 159390078349152686) (.w4 235814850937821810 178494119858867930 37373618023499402 180781485063872090)))) (.seq (.seq (.seq (.w4 111256371232711234 293798301012135662 245382599371591318 55662456353135458) (.w4 362331217301279870 69174998926691966 68470881984251818 69315332683670878)) (.seq (.w4 302099781359311794 184443687740575810 268430369904597850 281406358293253858) (.w4 58342777983408590 24699435649533350 180778444127797934 336582497491429258))) (.seq (.seq (.w4 69457448831224882 362330770516805550 249457977698224458 184723586487750722) (.w4 246789037872321678 246368453258713918 301111840034330778 302102190877383214)) (.seq (.w4 181632485637131731 181456564967646166 137010000161999934 1200879574001442) (.seq (.w4 230323924398579938 1337214498834190 279575731435020046 336299291713932926) (.w4 44403457165033610 301540116895827114 279761673670171070 131242318552442033)))))) (.seq (.seq (.seq (.seq (.w4 81700609679755354 235814198111044658 336296237992185562 329255961784287370) (.w4 362335744240329082 82545975145336446 261568514174946486 351636748781953418)) (.seq (.w4 1899975422549775 37375434630824634 112663744938869302 130545078086475534) (.w4 2606197018796426 231874214339478698 232016012382634710 67352737872324362))) (.seq (.seq (.w4 137579925107839058 296182226900942882 130534061258114658 145426049894253270) (.w4 78900731906642 231867389417300194 4862523817400742 234821854406837822)) (.seq (.w4 337144677500426778 77900310849456430 293511092366548038 234968497670131754) (.w4 329256636057460494 130534800266958154 231874231432845870 4862523915046666)))) (.seq (.seq (.seq (.w4 54368392525973834 329677908048553070 72333743031418 1900039846559766) (.w4 135466908539748606 246086578858432934 32405080825464530 28367668461764906)) (.seq (.w4 130536019818126210 99292340465076039 95493751052506282 134061522200629462) (.w4 65517482086173866 18226511973777910 492592069411022 305049891179266702))) (.seq (.seq (.w4 8946874502814086 25122417071559338 231449875680530102 4862953314657622) (.w4 61432517144806974 8905691251414042 11195551970697670 264235345204290014)) (.seq (.w4 61435102786948790 181060881190421042 111256422769564854 146729889247334126) (.seq (.w4 236375808032055054 231874231492611802 336296237992185610 301109572180187586) (.w4 279761673532018130 226799787521156237 43981987891053942 24558698161046786))))))) (.seq (.seq (.seq (.seq (.seq (.w4 246086578858820270 49189076145907466 71698082636582 152067305278079170) (.w4 36946084088842330 82543913751350990 110979401739863974 25545209323916418)) (.seq (.w4 147287470585486602 235809645399449358 231874231492614718 4862953314651914) (.w4 351636413834790462 37790311449796367 24559140563783890 43980673417543850))) (.seq (.seq (.w4 134764698568032258 4859427006646562 132645904193005322 133209117235937802) (.w4 17664296675254814 230323924362666018 23433945070246294 63684059259143802)) (.seq (.w4 279583574292497170 17944762081936802 7529457774690326 307164191874154694) (.w4 79446494835312966 2606162701388578 42010748076104778 191764876200976530)))) (.seq (.seq (.seq (.w4 44411879880989962 185849507834168022 246079646618033934 236375808190910078) (.w4 135466908781977950 232016012593666470 246897276596063698 305048525550322826)) (.seq (.w4 351639677945447098 89300850593268875 273388019312562850 99299594505097422) (.w4 53134047633411674 48344935964018130 216292444930370 248761385552387878))) (.seq (.seq (.w4 329121538148473754 40893871853338754 104498725436065490 110973612123031850) (.w4 134478065400093878 56084668724095034 184582844669041934 130538030062048398)) (.seq (.w4 133778196298932590 231446933722308958 279761673570032066 154464571126261281) (.seq (.w4 26389358321048110 32159488948768458 775149285745818 24137233019764742) (.w4 37367678171815254 231868450290077990 232012812842635018 19915636702387026)))))) (.seq (.seq (.seq (.seq (.w4 357511595209068270 104502311873743618 130259368031226106 134476777046607790) (.w4 130545078086474674 235808202338673034 44403457165033610 232012825793205578)) (.seq (.w4 104543500470256810 279435625353904825 145597044258964690 337139296984041762) (.w4 69456044368398630 130254995827132658 146582314179693682 104504747180628498))) (.seq (.seq (.w4 301535921000875178 231868995671360750 4862639643498946 268424765080143422) (.w4 329681657689345846 329255850115146314 780977532109274 280842412063916034)) (.seq (.w4 343475035117528918 69035738864748794 249882483856312414 37366406658461322) (.seq (.w4 114495472328968470 68894387202361642 237780090658425986 155033401060296890) (.w4 130537209635344458 135466908781976126 83253304831318438 246088670511570702))))) (.seq (.seq (.seq (.w4 124491497585180810 133358400704456458 110974028735777046 258608573016246182) (.w4 25545209271881454 185848597502041354 56227815748342962 236377800896872586)) (.seq (.w4 83250023386915210 104541941598199566 248758697102351525 80863181405232026) (.w4 69031877689156746 249880658495218442 180779809940637394 78603989736294698))) (.seq (.seq (.w4 362332767852891266 261706081965507286 185145798952816706 130542556774599578) (.w4 133778196298932590 231446933722308958 279761673570032066 114034606218224597)) (.seq (.w4 67347765234175038 295901894404542198 307159755207541154 1337214498832402) (.seq (.w4 264235345204282042 4859706251742846 336297088221905622 129276910387308298) (.w4 149000642 0 0 0))))))))
def a25 : List (Nat × Nat) := [(884,23204014862476648999052491314789227418897850023953),(18,1538924300918524675027890629789662032370434059),(465,10546926707709733238653039217306649330635722553576403108266280165308481541),(320,27679662920084618827767902890743048166634686627846),(290,50347086508463971442056321712815325190),(1097,560822729665443355499923302691485765697564),(1987,190087289753408708600238060853906407558499766557089798),(478,911162256773433663381343428649),(165,4005199791924285650813597256299184986480748070111947803723401897914176048945713350782521473900550),(1136,5664710544370131380629410027396634049449099294)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 235809799989825985 280280690235838915 232009883675723222 24665850405782698) (.seq (.w4 18657778189795350 57350975604459306 57500637764984158 52565454049444034) (.w4 246086561589169790 44403457165033610 301540116895827114 351639695222577598))) (.seq (.w4 131660128948362591 264524173186629634 336292308029870530 56224774989483646) (.seq (.w4 111257088427492054 329255961784291762 261568514174946486 126738242390139274) (.w4 191762440777959342 231869871969476986 351639811003587010 53129207193439763)))) (.seq (.seq (.w4 32872264521810826 70375187350522 315611881460400830 158825281448249042) (.seq (.w4 223561592924737922 153054576481078902 69033849090018834 111260597413544502) (.w4 261566474307964654 56225406175879546 160093155988406410 279720622304989622))) (.seq (.w4 302102190876991854 231449849915316670 279761673570032066 263390387702005869) (.seq (.w4 267050984154400238 42293223822140762 4292701700951642 62417078255555722) (.w4 19775492126088550 230179656329397286 112667809113377874 362332767852891226))))) (.seq (.seq (.seq (.w4 249458909678078282 184582844669041934 246648300383966350 246368448984848554) (.seq (.w4 231449880114436250 124489384535071142 235814850943459722 302137375154051646) (.w4 246509315326155885 295759833963110462 35263954882111242 116745884901118678))) (.seq (.w4 211842841251498 226798464918553202 164461799192205518 287783710509962270) (.seq (.w4 50737627918965193 1337055531565066 130543282552250586 228494908258820531) (.w4 60166214933750562 116707506066490470 23437969517251850 2041426084963302)))) (.seq (.seq (.w4 221732855649207470 276342106515251186 131245033248591522 253828454849128286) (.seq (.w4 178252372064143450 230888712436122674 181205054786970966 25547940922462786) (.w4 82686845954491950 134477541387995682 236377302881734286 129271564308515790))) (.seq (.w4 359376541896744562 68470881984256558 300548224348654766 69033849121474890) (.seq (.w4 122238186125069450 251857348306208702 57460081678557578 290420833357070338) (.w4 66472142942045742 246925931254580918 229198067372595690 24700634236361075)))))) (.seq (.seq (.seq (.seq (.w4 165446110996005850 37372797783054502 133915802756124302 301109555019582602) (.seq (.w4 274230941115420398 83676122903546970 302102190758632046 267479832268672655) (.w4 329121662447982894 164457285082616778 66327561457960494 226948586673602566))) (.seq (.w4 351639609316546862 24700634236363915 165437637025530842 329121392039762178) (.seq (.w4 295482392076944422 332782134513441514 129271383937843330 114211837229862710) (.w4 111263952009109106 130541285511990222 133915802756651566 83677608831159958)))) (.seq (.seq (.w4 301109555019582602 82686583784541370 68612895039358894 302100704831014810) (.seq (.w4 113930413644220719 137050325631305586 177690319960871597 35122664357699010) (.w4 57499534214762186 302515233384760422 134618824432486082 165159593793228506))) (.seq (.w4 187011915039840814 66649188683154101 294220380257980074 170509164507765154) (.seq (.w4 186973230305578598 133779845560080738 97180934392712854 68470881967474906) (.w4 165162858072182554 181343314170154642 114634865700444718 83676049721067438))))) (.seq (.seq (.seq (.w4 92959995386564243 93140714702703190 75234343196631617 235811127171942666) (.seq (.w4 112944387864468026 23545761488509682 269864149076738742 53276748126553958) (.w4 226805388368481446 4584124069780042 242984426966421114 271978256670986038))) (.seq (.w4 240877251748631586 94085534527983386 108441887750293862 69174569388149946) (.seq (.w4 249459304855046074 251853822293252654 83677608831163378 55662456462445706) (.w4 21997919800729966 136595836641019738 132082714878874962 53973902942216054)))) (.seq (.seq (.w4 134618824395392882 146863896497297942 235848042462646314 234968626525833893) (.seq (.w4 23996456021891610 271422294369305118 110272020470636786 129692445336211106) (.w4 288444323779644002 37789662776201254 294919515204423766 143351884559485938))) (.seq (.w4 94093119395795510 107738037075643794 69738949567908550 82966851835856822) (.seq (.w4 275073940065552690 236372595410537250 251716675302264538 112944387864465046) (.w4 235003591681049302 0 0 0)))))))
def a26 : List (Nat × Nat) := [(373,5731571929796438766237904785993425473794850827),(2146,2832521345517169067267149818654807671708041233),(2156,784723032173940214892267882202880151430515810452851752966),(2063,31583668427527231680472321478195937375378560554017635426831865903114161927779656103215110),(1628,5152048990365219364373250292826118),(2338,12756431703580509457540667153308212611867801687896987487256582),(973,5352509639497037297582848076320302169106153544),(661,4884437635991528819199053358515708555800264758),(1726,1617790992769655551969853310477779500081858468796313972121353287434294),(1789,7012983179308551588362962632608530487698763807988176273985194752886317062),(1670,133595047882557840719765562),(1669,1165232816860692098271971672318094900376117347705685245799908822400540700647838366954998749085495878481969158)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 37).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x28125010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f527e64fc49f813ee27da42886328c6318c22eb45a78a7e14ee29d852e08d80a28144428784e809ca130425d8478067c0ca018a031305a40ab00f781ee03d607880f081970278042408400d901ae024401e803b0036006800b0014 else 0x289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250b8a16142b285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a) else (if page < 3 then 0x291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e else (if page < 4 then 0x299c5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e else 0x2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf))) else (if page < 7 then (if page < 6 then 0x2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f else 0x2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f) else (if page < 8 then 0x2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f else (if page < 9 then 0x2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf else 0x2c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b289650 else 0x2d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b489690) else (if page < 13 then 0x2e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d0 else (if page < 14 then 0x2e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b889710 else 0x2f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba89750))) else (if page < 18 then (if page < 16 then 0x2f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc89790 else (if page < 17 then 0x301e6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d0 else 0x30a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c099812)) else (if page < 19 then 0x31226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c299852 else (if page < 20 then 0x31a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c499892 else 0x32226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d2))))) else (if page < 32 then (if page < 26 then (if page < 23 then (if page < 22 then 0x32a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c899912 else 0x33226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca99952) else (if page < 24 then 0x33a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc99992 else (if page < 25 then 0x34226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da33b26760ceb99d633aa6750ce999d2 else 0x34a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a12))) else (if page < 29 then (if page < 27 then 0x35226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a52 else (if page < 28 then 0x35a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a92 else 0x36246c44d881b0f361c6c34d861b0b36146c24d841b07360c6c14d821b0336046c04d801aff35fc6bf4d7e1afb35f46be4d7c1af735ec6bd4d7a1af335e46bc4d781aef35dc6bb4d761aeb35d46ba4d741ae735cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb35b46b64d6c1ad735ac6b54d699ad2)) else (if page < 30 then 0x36a66d48da89b50369e6d38da69b4c36966d28da49b48368e6d18da29b4436866d08da09b40367e6cf8d9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365c6cb4d961b2b36546ca4d941b27364c6c94d921b2336446c84d901b1f363c6c74d8e1b1b36346c64d8c1b17362c6c54d8a1b13 else (if page < 31 then 0x37286e4cdc91b9137206e3cdc71b8d37186e2cdc51b8937106e1cdc31b8537086e0cdc11b8137006dfcdbf1b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b6036be6d78dae9b5c36b66d68dac9b5836ae6d58daa9b54 else 0x37a86f4cde91bd137a06f3cde71bcd37986f2cde51bc937906f1cde31bc537886f0cde11bc137806efcddf1bbd37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b95)))) else (if page < 37 then (if page < 34 then (if page < 33 then 0x3828704ce091c113820703ce071c0d3818702ce051c093810701ce031c053808700ce011c0138006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be937d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd5 else 0x38c8718ce311c6138c0717ce2f1c5d38b87164e2c1c5738ac7154e2a1c5338a27140e279c4d3898712ce249c48388e710ce201c3f387c70f4e1e1c3b387470dce1b1c34386470c4e181c2f385c70b4e161c2b385470a0e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a38327060e0b9c16) else (if page < 35 then 0x3950729ce531ca53948728ce511ca13940727ce4f1c9d3938726ce4c1c97392c7254e4a1c9339247240e479c8e391a7230e459c8a39127220e439c86390a7210e419c8239027200e3f9c7e38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d271a0e331c65 else (if page < 36 then 0x39e073bce771ced39d873ace751ce939ce7398e729ce439c67388e701cdf39bc7374e6e1cda39b2735ce6b1cd539a8734ce691cd139a0733ce671ccd3998732ce649cc8398e7318e629cc439867308e609cc0397e72f4e5e1cbb397472e0e5b1cb5396872cce591cb1396072bce571cad395872ace551ca9 else 0x3a847504ea01d3f3a7c74f4e9e1d3b3a7274e0e9b9d363a6a74d0e999d323a6274c0e979d2e3a5a74b0e959d2a3a5274a0e939d263a48748ce911d213a3e7478e8e9d1c3a2e7458e891d113a1c7434e861d0b3a147424e839d063a0a7410e809d0039fe73f8e7e9cfc39f273e0e7b9cf639ea73d0e799cf1))) else (if page < 40 then (if page < 38 then 0x3b1c7634ec61d8b3b147620ec31d853b08760cec11d813b0075fcebf1d7d3af875ecebd1d793af075dcebb1d753ae875cceb91d713ae075b0eb59d6a3ad275a0eb39d653ac67588eb09d5f3abc7574eae1d5b3ab47564eac1d573aa67544ea81d4f3a9c7534ea61d4b3a947524ea41d473a8c7514ea21d43 else (if page < 39 then 0x3ba67748ee89dd03b9e7738ee69dcc3b967728ee49dc83b8e7718ee29dc43b867708ee09dbf3b7c76f0edd9dba3b7276e0edb1db53b6876cced91db13b6076bced71dad3b5876aced51da93b50769ced31da53b48768ced11da13b407678ece9d9c3b367668ecc9d983b2e7658eca9d943b267648ec89d8f else 0x3e409f6d0311efc4b2c98c504527bc3ea88174f9ba6e740be9d69092a6814682855d05ba66950be9abd3aaa6bb4296831d2f3a742411e847108520ee452c8635017a2f350ea93b912ba1b544a8a18d414a1ab3bf877d8efa1df33bde77b8ef59de73bcc7794ef21de23bba7770eed9dda3bb07758eea9dd4)) else (if page < 41 then 0x42da92d937f9fab3d3a8a953a920483dee84693caa2914d7497a53fd1e783f168c211be23b55062942528622e845528b8d3bea14449c68674f54a00646ca8aed011285c4cb898ed316a30746ee959916526c24a729ab1135224545e88bd52bd9e964dae9edcffd9ffa4fe08ab921927b642f07e0d1662711 else (if page < 42 then 0x4a0e98410d425e14f3c965d3d2210e4a349c8134225c3414e878d3f3256f4a5a9bf92679e6d4b04879d423a4af4b9082111aa25c24da0977d084a1244bca9dad26ea0104e067f84ffea6d540cc99c0ffc1fa6473082b506a9f974fc88d812cd26b249aa9a493c6285d4b0c9e9d065a5dd4d1c85bd37ea285 else 0x93b1276a5644a4a83f111a2789498699d9369a6c93fb881151581f893f4e80e12b9a0944e38833934c27a1416c813109026344ca699a931627823f0279f936ca17b4d7ca0713bda1ea))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<7783 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-7783)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 39, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<2727) : wantedMask i=outRhs i := by
  by_cases he0_21 : i<1344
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1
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
