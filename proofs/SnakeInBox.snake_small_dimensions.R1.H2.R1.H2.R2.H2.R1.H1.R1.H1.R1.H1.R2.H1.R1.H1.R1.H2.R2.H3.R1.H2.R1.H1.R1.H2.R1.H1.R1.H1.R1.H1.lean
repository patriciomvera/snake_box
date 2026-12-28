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
def prevDec (w : Nat) : Nat := (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x46010c042c10a042410803ac0e8039c0e603740dc03680d9035c0d603540d403480d1033c0ce03300bb02c80b102bc0ae02b40a702540930248091024008b022407101b406c01a0067018c062018405f017805d0170054013c048011404300f803d00f003b006c01a00640180058014 else 0x7581cb07281c907201c707181c4070c1c207001bf06f81bd06e01b606c01ac069c1a5068c19506501930648191063418c062c16f05b816c0590163055c150053814c0514144050814104fc13e04f413b04e413804dc13504d013104c012f04b812d04b01260490123048811b0468119) else (if page < 3 then 0xb2c2ca0b242c80b1c2c60b142c40b042b60acc2b10ac02ad0aac2aa0a9c2a40a8029f0a7829d0a602970a542930a4828d09e027009bc26e09a826909a02670998264098c262098425c092424208f823b08e0230087021b086021107f41fc07e81f307c41ef07b81ed07ac1e407881d9 else (if page < 4 then 0xee03b50ec83b10eb43ac0ea839e0e7439c0e683990e543940e283890e203870e183790de03760dd43730da03630d883600d7833d0cd83340c9c3250c903140c4c3060c143040c0c3020c043000bf82fd0bf02f90bd82f10bc02ec0ba42e10b802dc0b5c2d60b502d30b442cf0b342cc else 0x11644581150451114044f113844d113044b11244481118444110844010e443610d042c10ac420107c41c106c416103440c102c40a10244080ff03fb0fe83f90fe03f70fd83f50fcc3f20fc43f00fb03e90f8c3d90f603d70f583d00f3c3cd0f303cb0f283c90f203c70f183c40f083c0))) else (if page < 7 then (if page < 6 then 0x145c513144850f143850d143050b14285091420506141450413f84fc13c44ee13b44ec13ac4ea13a44e813984e4138c4e213584cb13284c213044c012fc4be12f44bc12ec4ba12e44b812dc4b612d44b312c84ae12a04a212604971258494124c48e123448b122047c11ec47a11e0473 else 0x17c85f017b45e317645d517445c817145c217045bb16d85b516cc5b216c45ad16a85a8169c59c165859516405851610583160858015f857d15f057815ac5681598561158055f1574552154454e153454c1528546150053f14f853d14f053b14e853914e05371488520147c51d1470519) else (if page < 8 then 0x1c006fa1bd46cc1b206c01afc6be1af46b51ac46a61a7c69d1a646951a506891a1068319d867419c866e19b466c199c6651990663198465f196c65a19606571954653194463b18d863318c863118c062f18b8629189c62518606151850612183460c18045ff17f85fd17f05fb17e45f8 else (if page < 9 then 0x1f307cb1f207c71f187c51f107c21ef87bd1ef07bb1ee87b71ed87b51ed07b31ec87ae1eb479e1e587921e387891e0c7821e047801de47781ddc7741dc075f1d647501d3074b1d207441d0c7421cf47381cd07331ca47271c8071e1c7471c1c6c7161c547131c487111c3070b1c24707 else 0x23308cb22f88bb22d88ad22b08ab22a88a922a0899224888f2234888220c88221d487421cc87221c487021bc854214c851213c848211c84620d483420ac8272090821207c81e207081320248071ffc7fd1ff07fb1fe87f91fe07f71fd87f41fc87ee1fb47eb1f947e11f6c7d81f487ce)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x260c981260097c25d497125bc96e25b496c25ac96a259895a255c955254c952254094f253894d24f493824bc92e24b492c24ac92a247491b246891924609172458914244890d240490023e88f723c48f023bc8ee23b48eb23a88e923a08e723908db23648d823588d523488cf23388cd else 0x2904a3f28f0a3b28e4a3828d8a3528cca3228c4a3028bca2e28b0a2b28a4a282888a162854a112840a0f2838a0d2830a0728189f327bc9ee27b49ec27ac9e4278c9e227849e0277c9de27749dc27609d727509d2273c9bc26e49aa26949a0267c99e267499c266c99a26609962654993) else (if page < 13 then 0x2c84b202c74b1c2c6cb132c38b092c0cafd2bc4acc2b0cabb2a3ca8e2a34a8c2a2ca8a2a24a872a18a852a10a832a08a8029fca7e29f4a7c29eca7929e0a7729d8a7429cca7229c4a7029b8a6d29b0a6b29a4a68299ca64298ca622984a60297ca5e2970a5b2968a592944a4e2914a42 else (if page < 14 then 0x3ef8fa33e7cf9e3e74f963e40f8c3dc0f6f3db8f6b3da8f613d6cf563d44ef93be0ef73bd0ef33bc8eec3b9cee33b68dcd3730dcb3720dc63700dbb36d8db136acda13594d64358cd60357cd5e355cd523534d473508d38344ccf633d4cf433c4cf033bcce93390ce13364cab328cb22 else 0x50a942950a1427509942550914235085420507d41c5061417504d4125045410503d40150013ff4ff93fd4fad3ea4fa53e84f9d3e64f950a14161057415904f413904d41290494121044410d04240fd03e4065018405d0144048ff63fd4ff43fc4ff03fbcfe93f40fcf3f38fcb3f24fc3))) else (if page < 17 then (if page < 16 then 0x52a94a952a14a7527949a52614975259494524d492524148f523948d522148752194855211483520947d51f147b51dd47451a945d5169459516145751594555151453514544c5125447511944551114435109441510143e50f543950e143750d943550d143250c543050bd42e50b542c else 0x581160358015f757cd5da57515d357455c156fd5be56e15b756d95b0569959f565d596564d58d56315825561552554154f5531546550d53c54e553854dd53554c9530549951a545550b542950654154fe53f54fa53dd4f353c94f053754d953254c052fd4be52f54bc52e94b952e14b7) else (if page < 18 then 0x5c057005be56f85bdd6f35bc56f05b9d6e55b916e15b816de5b716db5b656d45b4d6d15b396cb5b256c45afd6b25ac16a35a896a15a216875a0d68259f167059b566b597d65c5955651593d64a59216475915644590d63d58f163b58e563758a5625588561c586d615584160f583960c else (if page < 19 then 0x609581b60117fb5fe97f75fd97f55fb17e85f957e45f5d7d55f317cb5f197c55ef97bd5ee17b75ed97b35ebd7a85e8179e5e6d79a5e517935e4578f5df57635d8975b5d597555d4d7525d157415d0173c5cd57345cc97315cb572c5c957245c8d7225c8171f5c657185c417095c0d702 else 0x658595e6571959655995365219476511941650193f64e993764d593364bd92c649d914644d90b642990264058fc63c98f063bd8e763998e563858d263418cf63058b662c18af624987c61e587661c987061b186b61958636131848611d846610d83f60f983b60e983560c182b60a9826))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x6a75a9b6a45a8e6a35a8c6a25a886a15a836a09a7e69f1a7969d9a7569c9a7169b9a6d69a9a68699da626979a516909a4068f9a3968e1a3468c5a3068b1a2a6899a186855a13682da0a6815a04680d9fd67d59ee67ad9e167699d267399c166d99a06679996663d989660d97165b1967 else 0x6f31bcb6f29bc96f19bc46f0dbbe6ee5bb26ec1bae6eb1baa6ea1ba76e95ba16e81b9e6e55b8f6e29b896df5b7c6dc9b566d55b516d41b4f6d39b4d6d31b406cb1b2b6ca1b256c8db226c75b156c31b066c09af86bd5af26bc1ae76b69ad96b55ad46b4dacb6b25ac26afdaad6ab1aa7) else (if page < 23 then 0x74c5d21747dd1c746dd167441d0f7435d0c7425d0273fdcf173c1cef73b9ced73a5ce07369cd67355cd27325cc672e1caf72a1ca4728dca27285c9f725dc927245c857201c6c719dc657191c5b7161c537131c4b7105c3f70f9c3970a9c137045c0d7031c026ffdbf26f99be56f71bd7 else (if page < 24 then 0x792de457911e4178f5e3b78cde3178bde257891e1f7879e1d7871e197851e0d782de067811e037801dff77f1df977e1dec77a9de67759dd17741dce7725dc87719dc37709dbf76f9dba76e5db876bddae76b1dab76a5d9f7661d8b7615d8175fdd7275bdd617555d5274fdd3b74e1d36 else 0x7d69f557d4df517d31f4b7d29f477d19f427d05f3f7cf5f3c7ce5f2d7ca5f257c89f217c81f147c45f017c01eff7be5ef87bb9ee17b81edf7b79ece7b2dec97ae9eb47ac1eae7aa1ea77a99e9b7a5de937a1de867a15e847a01e7e79ede7979e1e7579cde727979e5c796de587955e54))) else (if page < 27 then (if page < 26 then 0x8172059815204b8126046810e042810203880de02d807a0198062017803a00b8005ffb7fe9ff87fc1fec7fadfe97f91fe37f79fdc7f65fd77f59fd47f39fcd7f31fca7f19fc17ef9fbc7eddfb67ebdfab7e89fa17e7df927e31f8b7e25f887e09f807df5f797dcdf677d95f627d81f5d else 0x88ba22d88b2229889e226888621f887a21d887221b8862214884220f87ee1d186ba1a6869617e85c6163858615f857a15b854614e853214b8526148851a13f84f6114842e10584020fa83ce0f083b20da83520d183120c082fa0bd828a09f82720998262088821607281ba060817e05e) else (if page < 28 then 0x8cb632b8c8e3218c6630e8c2e30a8c062f88bce2ee8bae2e18b822df8b722da8b662d38b2e2b78ad62b48aca2ad8a9a2a28a8229b8a662978a562948a4a28f8a322858a122828a0227d89da27389ca27089ae26a897a258895a254893a24c892e244890e23c88ee23988ce23288c6230 else (if page < 29 then 0x911a4459112443910643f90fa43b90de43490ca4289096421908241c905e415903e40e90323fb8fda3ec8f963e18f763da8f663d78f463c68f023b78ed23b28ebe3ae8ea23a78e963a38e3a38c8dfa37c8dee3798de236c8da23628d7235b8d463488d1a3448d0233f8cfa33c8cc6330 else 0x960a57395ca56995a25669596554954e551953e546950653f94ee53a94da53594d253394ca53194c252d94b25229482519946251094264fd93da4e093624d593524cc932e4c9931e4c6930e4c092ee4b692d24a9926a490920647f91ee47891ca47091be465918e450912a4499122447)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x9b466ce9b326cb9b166c49b0a6c19afe6bc9aee6ba9ae26b79a7a69a9a666969a1e6869a166819a0267699ce67199be668998e654992e626982e60897e65f097a25e197465d0973e5cd97325cb972a5c9971e5c096fa5b696d25b396ca5b096be5ab969e5a6968259e966a5929626587 else 0x9eb67a99ea27a79e9a78f9e1e7869df27759dba7609d7e75e9d7675c9d6e7599d3e74e9d3674b9d267489d1e7459d027379cb672c9c9a7259c6e71a9c667139c467109c3e70e9c3670c9c2e7069c0a6f99be26f79bda6f49bce6f29bc66ef9bba6ec9baa6e59b926df9b766dc9b6e6da) else (if page < 33 then 0xa516944a50e942a4f693ba4e6938a4de936a4d292ea4b292aa49e924a48e922a486920a47a91ba3e28f4a38a8b1a27689ba26a83fa07e815a02e80aa0268059fa67e89f9e7e69f967e49f8e7e09f7e7dd9f6a7d99f5e7cd9f2e7ca9f267c89efe7bb9eea7b99ee27b79ed67b39eca7b0 else (if page < 34 then 0xa7ee9faa7d69f4a7ce9f1a7c29eda7b29eba7aa9e9a79e9e4a7829dea7669d1a73e9cea7269bfa6fa9bba6ea9b5a6d29b3a6ca9afa696994a64e98ea63698ca61e982a5f697ba5ea978a5ae96aa5a6968a596964a58a95ea576956a556950a53e94ea53694ca52e94aa526948a51e946 else 0xab6aad8ab46acdab22ac6aafeabdaaf2abbaaeaab9aadeaafaab6aa6aa96aa3aa8aa9caa6ea9aaa16a84aa02a7ca9a2a67a98ea5fa96aa57a94ea52a93ea4ea92ea4aa91ea44a8fea3da8eea3aa8e2a37a8daa31a8baa2da8b2a27a89aa21a87aa16a84ea11a83ea09a8029fea7f69fc))) else (if page < 38 then (if page < 36 then 0xaffebfdafa2be5af6ebd5af4abc8af1abc0aefebb7aedabacae86b9fae66b98ae5ab95ae52b92ae3ab89ae1eb84ae0ab7faddab67ad92b63ad72b59ad62b56ad56b54ad4eb4cacfab3bace2b37acc6b30acbeb2dacaeb2aac8eb20ac7eb1aac66b10ac16b03abfeafeabf2afbabe6af8 else (if page < 37 then 0xb582d5eb56ad57b556d52b53ad4db52ed48b512d43b4fed3bb4ead37b4b2d27b47ed17b432d06b3c2cedb3a6ce4b33ecb2b2becadb2b2ca6b296c98b24ec88b20ac6eb1a6c67b196c5bb166c54b12ec49b122c3db0f2c39b0cec31b0bec2cb0a2c24b082c1eb076c19b052c0fb03ac0c else 0xbacaeafbab2eabbaaaea8ba9eea1ba76e8ab9e2e76b9d6e74b9cae62b986e5eb976e5bb94ae4cb8c2e2fb8aae20b87ee1db85ee16b836e0cb82ee07b80ee02b802df9b7d2de5b792de3b78ade0b77eddcb75add0b73edceb732db6b6d6da5b68ed9eb642d8eb60ed80b5dad67b592d62)) else (if page < 39 then 0xbdc2f6ebdb2f6bbdaaf69bd9ef63bd8af60bd76f5cbd6af58bd5af54bd4ef52bd3ef4ebd36f43bceaf39bccef30bca6f27bc86f1ebc76f1cbc6ef19bc62f17bc5af15bc52f13bc4af0fbc36f0bbc26f07bc12f03bc06efdbbeeef9bbd6ef2bbbeee3bb7aedcbb62ed4bb42eb7badaeb4 else (if page < 40 then 0xbfe2ff6bfd6ff1bfc2feebfaafe7bf9afe4bf8efe2bf86fdfbf76fd9bf52fcfbf36fcabf26fc8bf1efc6bf12fc3bf0afbfbef6fbcbee2fb6bed2fb3becafafbebafa9bea2fa7be9afa5be8af9ebe6ef9abe5ef95be52f92be46f90be3af8cbe26f88be02f7fbdfaf7dbdeef7abdd6f73 else 0xc203018c05f014c04f012c047010c033009c01f006c017003c002ffebff6ffcbfeeff9))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet) (r-5054))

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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 20, refAt (2560+i.val)<12417 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2580) : refAt i<12417 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7363, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2580) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7363, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 55804121465301069 55241154328859362 137159722911993026 270710270448306842) (.w4 142362911550448906 35542140717570338 132088732250744214 54540082573673170)) (.seq (.w4 363209404807709418 50735871025813461 225391386101350690 272408483287466190) (.w4 11611974829811794 140949369931891434 117421333948075950 118997268326586010))) (.seq (.seq (.w4 211884069573856622 243971844198304074 141941090765183238 131945696879253350) (.w4 117416682762208270 357582465174022066 119278609880519909 191617438655779654)) (.seq (.w4 210757749650817378 110831246832374970 55241154300282398 55663714699642566) (.w4 137159722911991338 363174800297757338 132092464447432206 6262983902564006)))) (.seq (.seq (.seq (.w4 40040895653675870 306178823425560570 55804121465294646 112810475068136974) (.w4 227642902494905754 355574039617013262 342066771353732082 333629265056567206)) (.seq (.w4 333483043125887963 140955193838208526 493803160404830 182364906264795462) (.w4 83533444112261013 119278609941726838 110127465075643666 179230250332525630))) (.seq (.seq (.w4 143908495057029826 30330331095171558 492583641883166 112802593746003326) (.w4 132088732250743626 54959670810054310 55664930144454342 77196644884088362)) (.seq (.w4 170082957684050402 318138778253461890 56227540861003818 140949370081576506) (.seq (.w4 363174753104498602 342072926171637810 238023337274837450 121254067284020262) (.w4 121952721036448998 333621615725579574 96902311515429487 306183784055902226)))))) (.seq (.seq (.seq (.seq (.w4 157985142916844994 119278824749991798 108867712484842866 493116082690866) (.w4 137018319745390894 55664728280073926 54959670739928618 55382097967777878)) (.seq (.w4 55804121465292322 56227540861002578 111398023695107642 54542844188502098) (.w4 14848580367492622 19354787067141694 161119421333317498 120826717957461221))) (.seq (.seq (.w4 188208519640845622 265223436899911286 12174173070500950 19362462142239202) (.w4 55522637872565326 55241154328859362 363176488504466958 342072926171637810)) (.seq (.w4 363033410175699402 29594973901229998 296607978402022022 362337350504483822) (.w4 120971183492107330 99995847448929806 55101653763032622 56085605037966874)))) (.seq (.seq (.seq (.w4 362047964372606478 333620907274479098 296188527541002139 140952007055442566) (.w4 21471504821489578 122376565627358658 119278609880519910 47648326668592214)) (.seq (.w4 12174172847539498 132508397904796434 161081471021682374 88173095417747894) (.w4 61013113657954102 89018155801185238 85643952184165942 318140599319463462))) (.seq (.seq (.w4 56227540861003818 140949370081576506 363174753104498606 342777004461467726) (.w4 153440106773292538 67063326786520650 340940102553634514 20622459523769546)) (.seq (.w4 501925196795086 112802211493913982 56791757903436102 55804121465292542) (.seq (.w4 54540082573673170 206120490952625362 270710236087519730 333628676648012946) (.w4 296188527541003739 220049061113692710 345446661430120126 47650044681982822))))))) (.seq (.seq (.seq (.seq (.seq (.w4 212023246914858 107456570719020514 83677905340404534 363174147518172370) (.w4 112101590944908814 55664930186398890 55804121465292330 55241154328859362)) (.seq (.w4 114782462074232334 355583703584932562 333629295145848742 124350313634759643) (.w4 362334361145249374 100004837030569466 318140599319725614 56227540861003818))) (.seq (.seq (.w4 89020642820556346 96906022154208822 286516523241775646 286473423211407273) (.w4 30330623157013118 144608544738705422 362053788116394494 137012246642233258)) (.seq (.w4 270710261858109922 286516523470488298 194572960249482645 54265359309935358) (.w4 54959670788689094 318138786843659034 56085605037969210 334508006758751758)))) (.seq (.seq (.seq (.w4 342598970480332237 286478873722685314 40743509333976354 144611237791733662) (.w4 8655782921834490 79712731734654 227652587703435278 137011971568769026)) (.seq (.w4 55522637903760554 270710261858109922 362047964372602050 141093633817126394) (.w4 342767211900774478 107742468640974090 68197768374095018 362330920887193038))) (.seq (.seq (.w4 342062549408881874 270719410190755342 333622526399686698 107736804678737871) (.w4 342597948266712430 252844885892597634 270718766094950350 363035750810724394)) (.seq (.w4 333628676571472894 251153210081715491 30047455911543466 115616501900182354) (.seq (.w4 83390344205896930 171640424545193146 309836868730819990 115764295894631146) (.w4 342767211900773666 55664930188496694 55804121465292330 55241154328859362)))))) (.seq (.seq (.seq (.seq (.w4 25414156968599054 141100183629670450 34737156809756590 243691301284676705) (.w4 215162952811022 242005526789826634 25406537695036942 232858487410855846)) (.seq (.w4 142785518938197934 123078401963530142 140952097452925422 205547189892878250) (.w4 7255584889962982 26107244540927550 342063240706985902 251005999934904607))) (.seq (.seq (.w4 342628776276466722 259601354733852958 26117827460406798 2891979739300562) (.w4 112104515629948478 363033410045813758 342776592138577970 211498359039242)) (.seq (.w4 26110216743227622 342070370619532283 252282403142346254 270718448120831170) (.seq (.w4 26117827230378026 2891979739300562 112104515629948478 362058267694534338) (.w4 333628655383553914 354732337749196883 116604481583522406 7254884984363946))))) (.seq (.seq (.seq (.w4 132936451211467986 26107244540927550 363033410025095710 111819355567367694) (.w4 89018155801185238 85643952184165942 318140599319463462 56227540861003818)) (.seq (.w4 362047964287796794 333622526477149690 359383551346780239 25404780959701754) (.w4 34727574531149734 62704360058327305 129418233160206034 124344124577745902))) (.seq (.seq (.w4 144756746786767258 17100229864792354 177684689253769854 12317972647454218) (.w4 248481735977533766 131945426406680550 55100648741867318 55804121465292314)) (.seq (.w4 55241154328859362 109142697798082062 362058267694531118 333628655383553914) (.seq (.w4 40749775876696039 248763391240503786 4019464603634790 109986697431293594) (.w4 55241154328859362 109146223966232078 259625548534711258 0))))))))
def a0 : List (Nat × Nat) := [(2580,34064266674028102361059142679996506143),(1691,446164844551046949020163075664862667608795787723850501492021778203895795262492839175679885340),(1702,544491834225263754654296942938059834621976),(2034,38219848633791625185818539542899654702),(944,34064266674028102361059142679996522541),(2302,1961690084698693941711397041300380150147734197608537784331),(1840,191585238100779890641196226107163975679663316104626180),(2579,596749366179329330617527164944),(246,4158235677981946088996477377814545),(2553,596749366179329330617527164933),(1844,503981681746784286755816212396104727208813838510632485031621442714255466912858116)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 141089377405312209 359381489761714898 342073544334053294 177653818128148346) (.w4 276763558946873970 55664930209861694 56085605037966890 170082957684050402)) (.seq (.w4 270710244677716354 16370520488742082 173040240336642082 362894167371222710) (.w4 107741962712847290 112101590944910534 89018155801185238 114920420663690806))) (.seq (.seq (.w4 355583703271410878 333622526277390246 124344124485443227 113646821113757811) (.w4 199496680388368398 361488570447626242 106049058394414006 111675319705085450)) (.seq (.w4 320670820593376954 55522637915033398 170082957684050402 114913845068368258) (.w4 95494571631649618 109150183641384510 249035052535972826 362047964167077930)))) (.seq (.seq (.seq (.w4 19637189959949886 259601148824856654 298439265678632202 232682665701346850) (.w4 114634092554424266 332354815266720826 137017400384759306 55522637915032682)) (.seq (.w4 114913862248761826 56227540861002578 2184762068764218 25407422354234278) (.w4 110690633870941758 21750304103179530 107461119008116318 120127351261039814))) (.seq (.seq (.w4 118299327481840358 249044252202180250 110690479375588258 272397454050665370) (.w4 109142521399814118 342770458725656654 66783350680522550 55945868239767086)) (.seq (.w4 55382815313823282 114782462219322914 355583703584932562 7676349215384842) (.seq (.w4 143347559308525854 113368503103458330 113088359496092806 72982212527198222) (.w4 55522637915032150 55241154328859362 299140888121646606 118124905685650546)))))) (.seq (.seq (.seq (.seq (.w4 200489191603377382 58205918752342762 131945426394615122 61013113675386506) (.w4 137158391227549230 270710270448306842 73968607624105554 11617970513977654)) (.seq (.w4 342063240795458706 112108261047076366 363043391534467530 158794762760300046) (.w4 35966247263211150 167830487933979718 144892704009951574 200906207282010562))) (.seq (.seq (.w4 189644772765667326 82964755962596494 72976268492743614 55522637915032150) (.w4 85643952226765298 318140599319463462 56085605037969210 362331943267142710)) (.seq (.w4 233561281760266294 25406597824577866 112108260760692218 363042811713882570) (.seq (.w4 100849459316860970 251998734320993822 273106023789470986 118151666307240790) (.w4 283097312663506342 26252362866300482 362331943098457082 233561281760266294))))) (.seq (.seq (.seq (.w4 114071155381174602 77196189598944362 85643952184428094 361773975238411814) (.w4 54539232357450450 116462962742208562 252035838830388750 271980124944276245)) (.seq (.w4 299148408581859254 66781903228963954 55382815207130670 89025929748612642) (.w4 137016206335477302 356463054965252386 256078352164783201 143204708819734498))) (.seq (.seq (.w4 158682744364794890 633552795665538 199918124063719426 113227305971814058) (.w4 199953226839294494 122940271329611269 118160136093240914 29627017330360674)) (.seq (.w4 269731623554585818 356418271252251034 121677027216526878 342769707056962554) (.seq (.w4 61013113657954102 89018155801185238 361775422642914870 56085605037969210) (.w4 363042790154247694 333629067718362638 232431958753975291 73679826829123854))))))) (.seq (.seq (.seq (.seq (.seq (.w4 144048098675199570 321939536630718138 55664930150223390 55382815313823274) (.w4 361775422697965090 56085605037969210 362048853117574670 355573649047880238)) (.seq (.w4 251993803749793438 342769574168961334 130965017496364298 271834504029052919) (.w4 184301687429207462 31877073592852106 29907633251090438 112107870167701242))) (.seq (.seq (.w4 362048853432009426 251990857618358830 14434682080831354 26958648771551574) (.w4 114915580502811582 54546855629498410 12606444144109618 122908837848882170)) (.seq (.w4 126312589713934266 298331703474455362 280739435859091241 492686440207478) (.w4 30048379329380358 114634620880749394 83676883041586158 55664930186666294)))) (.seq (.seq (.seq (.w4 56085605020927530 55241154328859362 310256177529687234 55804121465294210) (.w4 310301158798990862 26112535737212397 121676666279764594 251991072059892670)) (.seq (.w4 361769135078049294 355583703584932562 191586597547092046 299137735523641142) (.w4 342064546428161362 353219268019299854 4574979866828437 126312550895885975))) (.seq (.seq (.w4 354703480916609070 14429065265481182 299142060544431950 493507008471998) (.w4 109997125478588054 342063240793361578 110137545150761974 301927876291660902)) (.seq (.w4 299141386245840366 353184440214292806 114640212753583646 276763507446058086) (.seq (.w4 309836267216643594 25414195750964810 361769220954466354 95492999419597538) (.w4 55946203264912342 55804112844817958 270710253268305442 137152863872165370)))))) (.seq (.seq (.seq (.seq (.w4 361811079740591218 170646629209547333 270148059246692106 55100425588114998) (.w4 307028608599925426 145032964871496238 57916167382961974 74988078207272578)) (.seq (.w4 63403928654257697 205976334399905526 58618931361156114 118538433726842846) (.w4 342776591925319202 356984265357364330 310822035243081582 60736470511457510))) (.seq (.seq (.w4 278873014707625038 286199078097462162 74806401115686994 137018405625333726) (.w4 109997198488702778 58618931361156294 73118108768904458 240874077741844030)) (.seq (.w4 117871492693297082 107879178475864682 356984537010342602 19354787040011790) (.seq (.w4 342062978800354118 57916167362389882 21747705748489858 342774242574404602) (.w4 240840767109399078 321235037577879246 126737924452059850 342071104794591870))))) (.seq (.seq (.seq (.w4 355576676785661454 58618931361156150 96900743676857827 96203692169039006) (.w4 118680480935513914 126596662986085922 115056309401232890 277888573901411875)) (.seq (.w4 56372714979395102 82546275805894178 111816834397177822 115063748283924958) (.w4 122548956893219274 277467426810828953 283097054914353854 107875287090660550))) (.seq (.seq (.w4 127723013949819594 58628058198642226 112107869949986414 130679063746776234) (.w4 37084682621882286 342062978714242126 80125710611720058 72552612708944798)) (.seq (.w4 80187346632904470 77022330677434521 320116954310444598 74663361547930782) (.seq (.w4 22451170701150506 73935754560106 265367198036199390 356984214882553062) (.w4 10895386027534 0 0 0))))))))
def a1 : List (Nat × Nat) := [(28,631417127261000229226375659550),(1420,95791202897271692824165124554008457050337229838352389),(2045,436951140063935746574124992725796618756101),(2119,21996926259185111023234988083786655267322454950795125480357920),(1994,5517483929133797494590426948182021),(1957,48049185800775335106458865936308586924239973769233),(2287,347128061431401865424010408384644784857145),(2570,8892258497764607230090),(532,842597487001227883728816281082122308239050649050554530817168302669840),(531,12103711249215852341139343514713659940009096355321924905336848),(899,3568456825107276992669549436069766098921455647),(888,72376709811763777076512798283321991674145431815112697985242253883344324657183),(1416,29232898720441505652651130851514078775150947598367),(569,258645839511065533491219076914605579517998),(870,495479707154091899955845615908757906497541),(2536,6611207850297817257118937611570764702615995087005895268849106176191619247675266869312720201129285104598779887444835017293829)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 141092813251618721 37095368526597762 111816834397572174 355583703263412554) (.w4 331905077482949830 136448635202505866 56373831838668006 283097196705287326)) (.seq (.w4 57913478721766598 218357178958678474 124908328511675762 114071155572680610) (.w4 141234057573108842 16821512179755050 357019335052305914 70869105811201781))) (.seq (.seq (.w4 126876613185964110 124908096594709946 111819342580220662 75653707007495222) (.w4 261845062904779626 63407983107836166 104921651098886786 61856138399255426)) (.seq (.w4 323072699244676638 97744472999404434 137152863622599958 70863114294725066) (.w4 139972164981466378 342774242758698006 110841623442427702 361767502725188042)))) (.seq (.seq (.seq (.w4 47781692933121290 141096219170374794 29450778785025666 187540406375222754) (.w4 55663435487055686 286191617628643862 147142897446755838 320960352748897822)) (.seq (.w4 137010107499750422 109989665116065594 342769535194175550 355573777622830238) (.w4 88182475477028010 333629256414332526 56514741011122259 187540054126300714))) (.seq (.seq (.w4 54116530219720398 74946614645951902 111818625349256834 114068247605087390) (.w4 19358068623084658 113223663819892218 74988357645314090 112944620000578765)) (.seq (.w4 116857430780356090 21747461784544698 217621117265057026 74664774497015298) (.seq (.w4 82544660853099602 45820182316256482 29484506061537862 265362185918941898) (.w4 74946288218475750 130678776002317418 77057960618299310 113655380996459430)))))) (.seq (.seq (.seq (.seq (.w4 112100890561676622 342063056208996258 361769169129376846 74988078460512122) (.w4 74946520357342425 110831362841192354 113655982345224522 361776565067908430)) (.seq (.w4 357026262607793322 70867435215326741 58622526285745458 225568661086439507) (.w4 57919221046775261 117167732296976842 307020529574680842 251429204531545790))) (.seq (.seq (.w4 634339048489142 29907646344658946 218355671430539170 342065847752393182) (.w4 140952075763262990 141234057564589722 355573618769995818 100562160542984099)) (.seq (.w4 320391492962552478 73960241055472206 199358468520977431 355576676999826630) (.seq (.w4 125051392876447798 199360375534325262 55663435487055686 286195427148374550) (.w4 254947813526937086 320960352723341398 137018405625333726 108730561093504826))))) (.seq (.seq (.seq (.w4 73959317591886902 117838547331122818 127582186327446758 292251322542661326) (.w4 127863905904036554 88175448910534178 58627083229796414 114076317909976686)) (.seq (.w4 113223663785551354 74913613391275898 60730388916674294 6405237318946150) (.w4 643023386256390 30048383624347654 110415223442178898 57915733518132246))) (.seq (.seq (.w4 131945409299286474 11614298222038658 114076317909985146 61434002197816826) (.w4 65515403459757886 115900764363621918 63404718871094582 115340653405996658)) (.seq (.w4 44128085617999874 117026767113356038 112107870186441986 140951912554237098) (.seq (.w4 109989802582412930 68929653439267146 104360290083086893 205830511935038774) (.w4 358106541546736958 27234050679048906 124908328519403010 281267338728377410))))))) (.seq (.seq (.seq (.seq (.seq (.w4 112107870186448802 130679059448925354 11614298427428782 163053731809699706) (.w4 54116482796562350 236935334865471862 114071920076856686 73960241033187238)) (.seq (.w4 236977185267450406 292244291677135365 270149287588858570 57916167361466170) (.w4 171770841305360303 142357586708594694 141231416295105706 131947938750336054))) (.seq (.seq (.w4 36103467304292010 277358656615679078 277330163751917673 140955138245459970) (.w4 130678788887613354 37084682618867630 283097084057715434 240874056130037318)) (.seq (.w4 97188154467358018 342776592012217982 355574065445276786 292212174887520714) (.seq (.w4 252416669250423498 355583724904580610 55383248055405714 35258252217618674) (.w4 112941845143034146 40885492483035086 225679265086120882 86486169515401158))))) (.seq (.seq (.seq (.w4 137012216364731074 131944876508516154 88173168310029954 333620005069063790) (.w4 251433448064325955 226412166714688642 58624106896628301 29907517297722990)) (.seq (.w4 226376252358724686 130685197187089082 219873105925181358 195417577272739330) (.w4 342073359836974558 361776565156652558 98026192592349091 91277986147829814))) (.seq (.seq (.w4 97186629767733370 88174293529595438 296293562102123634 137152863819473178) (.w4 184862209827382538 112802778706807702 208935047388400718 82971980093263902)) (.seq (.w4 116182067345427286 342065457074343166 130685609276941838 236976927575183278) (.seq (.w4 104364658325785917 307865779121884610 310547020107162950 107181911841644486) (.w4 236935369242512838 355577449902974478 236976927340701738 107174563329673989)))))) (.seq (.seq (.seq (.seq (.w4 352874314479242410 255652192542465990 137014054657527314 255695013296541498) (.w4 56227527914234657 188238248305559078 111260786463540802 255687522870690630)) (.seq (.w4 203437910030488057 101826641651632502 338406213592877558 323066879777506870) (.w4 255653158784271166 357412620894149998 88173803888253250 111820120071546382))) (.seq (.seq (.w4 111397078672675714 197385240104469226 76650237067498 11618073389635874) (.w4 130685197187091602 98027142047403950 315153364998760354 242288010874915790)) (.seq (.w4 164568216493165738 116041501642925874 29488972900143890 130678784573901938) (.seq (.w4 37084682621882286 104923983312653002 107181456532114394 115336143714061434) (.w4 115873045742423294 29206596069696954 55946353852220950 29911026396898270))))) (.seq (.seq (.seq (.w4 115337754030834690 357441607406259174 86485357997662797 107174563390361482) (.w4 342773095813031130 205829377858801462 8239166866653882 236942000775036930)) (.seq (.w4 130678213249935266 333629067718102958 54825891150600515 191481820551516782) (.w4 88173804130472926 119278292089244194 227505957522709874 29912997849009230))) (.seq (.seq (.w4 26254450033230058 342073359852831418 111819415673710094 113234349726830210) (.w4 16512366099104074 215231673860586 2472885406735222 131381776145128682)) (.seq (.w4 11614873739005598 201334982340025579 5566558979687922 633342347772206) (.seq (.w4 214977086858526722 306315592270811174 343193341181234170 137159142885630066) (.w4 17665194 0 0 0))))))))
def a2 : List (Nat × Nat) := [(1551,12756548219642557531222779367247417899531322812659898064822288),(339,28581221471353582426409868038286819373),(2358,702384846643103824828649251489399500308485),(532,21594946554819587276737636967276424780196292147385261611016212),(1602,155356339338479776754548741),(2309,2687558334783902394195849332233809203481346106),(1970,3163260873405555577679499241860779602304006593993999900677),(1608,155352096371152448855056415),(1562,2832383858313406872821360856919136887235780639),(531,190835670136297508736778076463540084255135534151893008),(1388,12806765033525650977355249737386485643935580675525633074528272),(2385,5172640919437616696441166116298891),(2536,328066433491065337115112456467105070702608),(1850,3488814636074391893489792896270341),(134,9545637701653165937164710563661295773646752514871360859277239425203369301215154808641290365887721851828268285958)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 141093633590100505 361770023938756266 19073307674741814 3036707259622906) (.w4 215264818528881098 14707589560598998 269302835655147522 131945413397382386)) (.seq (.w4 19074239793532586 6377295219196670 34129770940268562 299567447109609494) (.w4 67768727965991554 61715388194948926 307865521423846842 113226721860977178))) (.seq (.seq (.w4 359938061405457462 3026987854791422 330385155967617570 292385815095738910) (.w4 132085553999848974 342073505792593538 174972461475758410 80574778609568078)) (.seq (.w4 87330259424183838 18931831507585438 359938911845550342 120686379965941514) (.w4 140952007258611830 3026678520417334 254386388211803310 112102771984246690)))) (.seq (.seq (.seq (.w4 342066775569010346 57916167586382154 5704370495531050 111822246140249182) (.w4 9785324931189906 206849277870148662 191512173147655517 91272081888316969)) (.seq (.w4 177124101425538362 54818138661261906 5569290544158454 634085356536110) (.w4 34411525127864326 223843157781185362 145452196379951638 55943600645540774))) (.seq (.seq (.w4 292251253952548006 107174563372279110 140952075786593806 37087684821454762) (.w4 19080012110693118 260445616622996554 130678788869133186 11621282044252078)) (.seq (.w4 223878737356466042 225673011443208229 214945769030616210 206818079230461406) (.seq (.w4 141234375400563970 26951811022651722 40180722586550358 335310808006755294) (.w4 194570464743331138 70796132161242 306317409041979358 137151648391960794)))))) (.seq (.seq (.seq (.seq (.w4 110700117158595754 54817606153608254 342770179544252718 104359890617436618) (.w4 251430965649802782 3030294848930758 260445616403841790 355578626727939714)) (.seq (.w4 123468794215867898 29065764001093022 41594209214076314 14707069693657574) (.w4 145033458811475934 106615478695961374 55100425443543934 114071920044352022))) (.seq (.seq (.w4 310541286120296362 137011400320164730 10627353367743542 145452213574245354) (.w4 356981221206458454 131945426323578090 342777193234370178 18931883311965690)) (.seq (.w4 102812632061158666 260860308622484430 113648479012457170 137149260283842442) (.w4 11614221088787626 113226752095756922 10629191609028406 145452213574245354)))) (.seq (.seq (.seq (.w4 356981221206458454 131945426323578090 355584304674705026 18974558094435854) (.w4 352058011938136621 351354659512984890 10626258094329086 251430965652300666)) (.seq (.w4 254387449051546566 19070752161211566 137018405639228490 113227340331551858) (.w4 130682705785719862 355584304706817966 306290854602286586 147143331457733830))) (.seq (.seq (.w4 342064628223379210 108723130823681550 132086146599817126 54536131204025986) (.w4 225647461769741934 117874202977440426 56508199973883442 69178370593588918)) (.seq (.w4 111826394944308938 113227340331552678 260435853936233526 114776784151973506) (.seq (.w4 57915141076615890 110549792162547330 318427919801192534 69174191434173082) (.w4 131663929836111490 342063240820756098 225639490337974138 63408795083805894))))))) (.seq (.seq (.seq (.seq (.seq (.w4 69183236682747358 250865473126338506 34411524978836898 342766335441437522) (.w4 140951912554237042 141234057564589718 342063240723759434 69211042516633102)) (.seq (.w4 278871352509401169 58619326463939182 352480812888950462 225674244173794866) (.w4 40612470079167466 342768263865893814 11615152910700186 355573854990960142))) (.seq (.seq (.w4 69209427359901178 24419034594747497 227643971894444330 141234057573113090) (.w4 147538830011466058 142356263841890466 5560194005009502 633333739619438)) (.seq (.w4 41026062362279946 219627802021135506 218356324265564430 131945696847013390) (.w4 37084682618866834 175715064333016298 110841528876204754 69218099147899430)))) (.seq (.seq (.seq (.w4 50595133718468157 264660980789480494 42578800401652714 131663929839651858) (.w4 141234057564720806 25406619228504394 89130092589024782 113795603333188230)) (.seq (.w4 306321905936437242 141093517649451106 227963856884928170 29495557041364321) (.w4 39619001031138266 111816456364688338 130678784592120850 54536551990103982))) (.seq (.seq (.w4 5704370815215394 29488848369423282 34833445559534686 50876621368001654) (.w4 251433903294973366 362187928434705334 130678784601033834 37084682621882286)) (.seq (.w4 188212260526031570 122656318188095166 98025943659911562 316842291911657930) (.seq (.w4 265223385309841286 109008205183651270 213009682899998270 7959878087153454) (.w4 114208482556576914 50596155708997638 135467505727774750 250865069236358214)))))) (.seq (.seq (.seq (.seq (.w4 20478247343687074 140951912554234342 131945413397515926 11614199411707562) (.w4 141234057684255774 54536552086180738 88172627115845410 28643486976509870)) (.seq (.w4 342072925944883254 166003455120222074 306880376462318962 106608843011330866) (.w4 51441250654030718 9079421574914582 240310942951478470 204850082472073014))) (.seq (.seq (.w4 71388831621966 362191334365666266 137018405604890958 140952007043780410) (.w4 113227340331552410 260435853936233526 114776784151973506 355584021126120146)) (.seq (.w4 57916167358457338 361776608066342082 5704370711536906 111816834302940082) (.w4 64678712613375030 58619335261889458 296467305562705310 39340472519953510)))) (.seq (.seq (.seq (.w4 39899247632390426 351863048700198 40885496683365362 286196569755162954) (.w4 113648479012457170 57915587668283274 137152863872158154 108723122212244594)) (.seq (.w4 11614298213388198 141234057684255774 54536552086180738 110841812625729314) (.w4 333628655395471910 39340472519919535 39899247632390426 351863048700198))) (.seq (.seq (.w4 40885496683365362 362194813467040074 141234057564589990 25404248382835858) (.w4 228637401388123662 352346354648031822 69455683602551522 55664028238547598)) (.seq (.w4 72974095013316126 319835706963462162 116041050658509550 362191334363830334) (.seq (.w4 115764682441295838 342769535194171310 113226730451046198 141234057684255050) (.w4 361776608330191746 69217841437288314 187111034110412217 30794909301283250))))))))
def a3 : List (Nat × Nat) := [(2077,345761115901483578008498319752711694032927),(1360,5530929215038699065556443921902918580811661340),(1033,1317210214886741034070928891918),(75,5909871718799796219373738720440507802159783967),(2536,4888570807741065876411087162302495),(2504,344185113432222843991969079327),(1619,2687558335282464307140299825792139755816173613),(1260,141529463063449244268772109506937807425445116207949408205113769990),(2573,1918053304840796655446120588169275419379736607),(491,40047172057014811659438018946025242655),(218,12698222892164719681775136551777675711181752737797)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 130678239073338217 352478703909408686 342073317019428770 69180105762441135) (.w4 342073359655831054 357026674924660238 239570491659845725 55100318033058110)) (.seq (.w4 137157755819593106 69209448806550546 119700199779542965 88175457515015546) (.w4 36944937229917123 108727340040785298 286156610302577822 97188154453332506))) (.seq (.seq (.w4 69176283127811390 46796845060522822 33706647788782434 137018405540928262) (.w4 141234057545846586 19351986720155554 16819588105699886 112100890882942842)) (.seq (.w4 46840580552336890 343329105200352817 109850641467113706 88175491857058922) (.w4 112810492209071726 325325769307293314 69180105812938126 57916794375054358)))) (.seq (.seq (.seq (.w4 307020529599841990 163892392625671302 325316489069268438 69176283127815538) (.w4 19351986720155150 355583703266034142 61020741469407690 112810466439793434)) (.seq (.w4 127869081403033519 29906718633037278 108730170190923694 19080823988227714) (.w4 355573777622830238 57923915480632490 335733175124338730 108725673407882782))) (.seq (.seq (.w4 337982863156614579 195417810182540742 57914904641867838 356984094618625550) (.w4 113646121012628558 361776565067908430 46840838272650410 115760129987513553)) (.seq (.w4 342767611136640306 361769031785843826 16818711929759650 46841250803679790) (.seq (.w4 325315617243342913 292241396766023374 36950473419459274 122234234633263054) (.w4 141093633592200306 130678788887613078 130369165728223150 5287673935238810)))))) (.seq (.seq (.seq (.seq (.w4 70375236370602 134475690209509394 221739586089586418 130679059666904570) (.w4 163892384096685998 254246381164631362 357687245148195190 171215622397695202)) (.seq (.w4 137159142885630066 110835082201205874 342063064611226150 58618931361163130) (.w4 63124206240830211 246360992805624582 36944937214215662 114071155375019982))) (.seq (.seq (.w4 131945404816494502 88176346575998634 77251541637979 277464871181821878) (.w4 362617657178264322 131945696847275534 16818720547999362 88182888008057390)) (.seq (.w4 72975761546061891 17382396271208030 40887682783846934 362617025932108290) (.seq (.w4 114071155381175938 141234057564721066 342062978713979982 163892392898963322) (.w4 124623048263140178 58486354438594254 265223608679604338 342777218988838254))))) (.seq (.seq (.seq (.w4 19074239793532018 88182888008057310 106330214700779118 146018616742316050) (.w4 112811823804125206 335733004433696118 114078194759437026 110841812424789634)) (.seq (.w4 355583703263412766 224129450851011018 190069781328497934 282820450681036066) (.w4 265222762752706174 362617657203953006 112101595048257038 141234057564589990))) (.seq (.seq (.w4 342062978713986978 57916167298819962 120658279260301354 142225310245390882) (.w4 190104617802335322 88175457487102897 321552615867483758 224163326346726717)) (.seq (.w4 265082738019345353 321520592760147342 53138948249295074 353061360305354) (.seq (.w4 310541681173005326 308996042868726018 113648479012462534 137018405644472202) (.w4 111819415673704250 113234349726830210 19633392891930530 333619644554094074))))))) (.seq (.seq (.seq (.seq (.seq (.w4 116040599928350787 303227343437238066 112805166452378146 243415938020871290) (.w4 634055590093950 53270769282777102 16265258171303394 140951912464057574)) (.seq (.w4 132086159475936918 59042342055644238 19073462615215314 34411228599354394) (.w4 117170841740969062 130685218649342510 328175490044333998 145039351316031417))) (.seq (.seq (.w4 328136156682194054 112101595029767194 130678788896133030 115758012585807790) (.w4 97190130001445406 342063064933272830 313186111071922042 323064611852061658)) (.seq (.w4 320117431071738854 117026603981934390 362613662785932506 355583703266043810) (.w4 115168464947455502 257903047348918590 46664126187247566 58056140348524006)))) (.seq (.seq (.seq (.w4 115342860710379534 144609017011307534 225679265084023418 86485357966860878) (.w4 59049390211665054 117026754285603530 137018405350352962 141093633587220282)) (.seq (.w4 141234057564720806 16818712159004714 333629067699749422 320955087098643763) (.w4 137150471488997046 286024827821033930 117589137250262734 362613946348674418))) (.seq (.seq (.w4 112107869949986414 342063064613325902 343332626056193914 342774882518240486) (.w4 19073312295816210 286094981007737390 307866728363399325 60729942116082522)) (.seq (.w4 239580404470580938 57923490230765182 141234057760934346 19633392892185678) (.seq (.w4 306146535131653626 86344491445981770 137017662534518334 45679345005465402) (.w4 16265258171303402 131663929722340582 19633392891924138 307021934294246571)))))) (.seq (.seq (.seq (.seq (.w4 219630198679867418 225531827252831402 112101595029767194 132086438657461266) (.w4 19073462414282370 19636450981383378 357870709239522810 107181916134908893)) (.seq (.w4 112383074525586810 58056140324411710 115478629011752590 286056257373015258) (.w4 356991679554332174 342063064613325902 46795594994093114 103944154138126202))) (.seq (.seq (.w4 103379723317742514 60729916346272434 321516636982412994 57920316248230618) (.w4 113649003022322122 164701218735459010 59041148097864474 103938167868558542)) (.seq (.w4 17382396541209670 47781625088376842 113654255950698766 110127456419123082) (.seq (.w4 137152863872156978 130678075906395250 110841666601291694 342063064611226142) (.w4 240275506455717754 343332450888910198 66788182447039218 55663358124296218))))) (.seq (.seq (.seq (.w4 164883337366143210 251434199578510350 260153257993640006 111820115968199730) (.w4 132086159484587026 356984094646013570 19633392891923534 355574142754563578)) (.seq (.w4 361767502725188042 26814190775936266 343337613472763282 195420675045918686) (.w4 111826394945758230 110841666369817618 28784224443499038 355573777622828654))) (.seq (.seq (.w4 342065886495320106 58481402443634759 120967657345589362 114078194908466650) (.w4 342063047518922658 57916167359244154 109713781212555306 286199112233592354)) (.seq (.w4 318423736607376958 67205116636761446 246362818290585214 137152863872157314) (.seq (.w4 356984665867619990 57914354883035694 218645701900831838 110841623330359754) (.w4 342073505792593538 77059088885196042 144750214088427474 92375810))))))))
def a4 : List (Nat × Nat) := [(2536,596749366179329330614775701535),(23,81604190059559036492267526),(1776,180358986781079376989194113271947120079364111338799120),(1388,859447453417112964933761581738867427113001671373582258651222612639760),(1750,190835670247802596689828602856006046121285996880732190),(1350,157163363099842885999560842003547455825897803635510500398832254981),(2284,4888642612797480483469118640627851),(1592,36225519797906650231524063463816282140),(2576,1477500819710602242684183803337256139791995429637551521808),(2331,4471627483391239850071654225776833356257140741),(2346,15066601309114927195536245088101384704872191306922581760753669),(738,12103692854779628920584340346527678597057592440254395022802960),(332,328066433491065337115260152026782505615409),(1553,22016477879911689155503660766875195478762274111537),(475,22016477879911689155511096568135075017341016727601),(704,412352459316283205359492769385830650895208583919640688)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 290841370615161821 97188154263407590 120971965223603650 25976080380136922) (.w4 88173804037276398 141234057547949582 19073312291366954 111686048563397086)) (.seq (.w4 218681053879804810 189932690290975309 117167500356167022 59042921885139682) (.w4 115764682440648222 342775921996139774 130678075927891766 110841666601291694))) (.seq (.seq (.w4 355583703266034206 120513148020395110 274795746427346658 103936424095327154) (.w4 108723130749884642 144616503181642434 141234057572065870 219621965250105146)) (.seq (.w4 353465108204638 333621684542571658 117031710679405851 43146586576065818) (.w4 144609016973427182 225814758447719034 86491920698120462 218639959610821314)))) (.seq (.seq (.seq (.w4 46798622961500974 112101595048257038 130678788887612586 110841666601291694) (.w4 342063064611226142 127826253259810682 195419798896713902 57916987698120322)) (.seq (.w4 337991314443046974 120967657371403902 57917941253606874 325317670280402199) (.w4 294395344412675514 124626011885741085 294359975351623026 113234349914526998))) (.seq (.seq (.w4 19351986720155554 54818903447896622 294398492545712490 115760108491705601) (.w4 89019719391579390 342775922093393462 110841666392100662 115063335666778654)) (.seq (.w4 333629067424761346 64670901198169055 55100687596461374 152632853493515814) (.seq (.w4 103936424095327154 112100100325972194 333620855504964778 115484938337290019) (.w4 110551257864670426 352374189532766 225814758245600350 139966900622006542)))))) (.seq (.seq (.seq (.seq (.w4 115054548157277150 19070442939024690 137018405625334862 355576745505132346) (.w4 356991679558258306 26820710376252682 254949544418804362 60455261839885894)) (.seq (.w4 277466121111542462 122093475648053362 141234057546108306 57923395767307294) (.w4 17637230656554626 25268815383822354 195423861998558146 355576676785661454))) (.seq (.seq (.w4 132086159484587026 356984094646013570 110698618152487966 342065946855540018) (.w4 110127456490395059 355583724791469490 195452518033074218 335454643334358977)) (.seq (.w4 292243179280605126 124767475066931914 137152863872165370 88182887795723378) (.seq (.w4 334860599098148462 325315531228119690 67770995599543562 282254296432190778) (.w4 318426996329615142 97188154467355170 137152408399449398 109146232340941938))))) (.seq (.seq (.seq (.w4 334858283854006730 117308370913919626 107877009316318566 277474431794611894) (.w4 141234057546107594 58478193872800798 329264826613933595 127722949380867958)) (.seq (.w4 58478193892331318 119699770336773895 343193341130377078 63264466962816718) (.w4 358114302536386174 114071155572680186 141234057564727162 361767481278532638))) (.seq (.seq (.w4 292246370555963331 137011752611154634 88175517630009146 136453423022974218) (.w4 97187703322379958 109145343274716470 277439248325872074 58478357055736522)) (.seq (.w4 110127456415589914 355576685590423490 88175367245342626 358147687391233646) (.seq (.w4 210902189374767605 282288248218387150 67204631314368925 224128090275121558) (.w4 120967657345589078 342776592069365210 140959445928971378 57916167386762882))))))) (.seq (.seq (.seq (.seq (.seq (.w4 306182796406728219 67768392829312150 121952729584306250 22173582674824458) (.w4 111253639548437126 36953956908728338 141093633511195890 95317538422197610)) (.seq (.w4 335316418395573026 118996619567375750 137152863666638202 100734624800902786) (.w4 117305523346416941 67204210237443430 120693329415800703 81285947925372551))) (.seq (.seq (.w4 27100355924429854 175151096621763942 137152863824323150 97181020322204106) (.w4 333622526267688830 320533033682503551 269311223512760322 67487527755645698)) (.seq (.w4 100699457531088042 130678788869135422 195424476177698734 356982067623430206) (.seq (.w4 361774632636196730 337807217246145226 106613739224374814 307019279723071474) (.w4 290842650708348942 67487132606997894 141092813274811082 109146107963313298))))) (.seq (.seq (.seq (.w4 254386083305294282 141234057564720242 74244988989154810 361776608045508546) (.w4 67528991577679738 125889689804280569 320533033566411746 120545427669591182)) (.seq (.w4 100699457540001326 342776592127040574 141100183415229554 356984949334675114) (.w4 361767481298060594 333629144759735730 81285110308047663 224128090281150870))) (.seq (.seq (.w4 88175457512263110 65516545971357567 63404718908449154 112101113995135522) (.w4 101684872519190126 119567489509558410 47499669122652030 150237696207291670)) (.seq (.w4 27100185261965314 290839364885482490 117306644583227982 137018383943404858) (.seq (.w4 141100183415229610 141234057564720806 109146107963311410 315887077444617838) (.w4 342777047156067018 271247258656516138 337842039559489522 358257324955607574)))))) (.seq (.seq (.seq (.seq (.w4 113234160707248914 67485393127541790 315930937715402658 167553973526400529) (.w4 320531328492701546 58478374485959190 127722949436968238 12457327450459534)) (.seq (.w4 74242098259099994 342776591989417922 141234057772862634 57916807248947106) (.w4 120653176839153706 358145054353205174 98030135616936557 75226088120985538))) (.seq (.seq (.w4 146024496549005686 58619421227816430 29350606161514926 342771884674846614) (.w4 320110829721947250 30049221225025338 141096996445553826 72974249867281950)) (.seq (.w4 112810466439793434 130685609195674518 333628655401242542 58619420961572955) (.seq (.w4 133354634142518302 338826222755062162 224125246963646982 49612260407843438) (.w4 55668563681411498 39767709953885314 13581732442473430 112802211775315970))))) (.seq (.seq (.seq (.w4 251153630926536710 342068429113459386 355576745505138190 141234057564589994) (.w4 57916167298820002 282255923279931434 141234057572975310 110692291773634835)) (.seq (.w4 335310696504593438 75267792295103866 104787793948385813 275919571874817414) (.w4 75269553245720374 291154362240667185 166847945567577473 55663860734697554))) (.seq (.seq (.w4 306324513011204514 292246739923182158 137018405625334474 130678788896139130) (.w4 320118311554191278 57916167356878650 202561523183593514 320539867061487790)) (.seq (.w4 63826987453982082 166848190240329342 189935713883326078 88175367534218386) (.seq (.w4 225814951588202094 361767142075990378 342072925944883066 335733252567049482) (.w4 335770490921621390 0 0 0))))))))
def a5 : List (Nat × Nat) := [(332,4888570807741065876411087162302513),(2005,17780168919037812878168671110186639365),(2544,544493994950936042969271640097466351861788),(1691,990424876883569753895700889739),(1388,328071085809345381788963984951718018031695),(1604,2819450552406036475597037563543581),(2068,12756621767455989080510090471514279238917595402774771864559644),(1349,328071085809345381788963984949517182689338),(2385,1820000455404541056698064182361686603385968608071882387148242726813768)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 58619421217990593 335766230304885930 20765267101161129 23715175276153938) (.w4 224125246963656094 99994442936689990 55663358334404294 307863863537501314)) (.seq (.w4 70783236514326 248478317081201798 189928640025009122 54115237174253842) (.w4 112107870186444210 141100183415229610 356991679558258306 61434002276975922))) (.seq (.seq (.w4 65796882548333842 112804793022088750 58056999291912906 119003667727059206) (.w4 130678170396986746 342769574041161646 143913424534742522 88742595228011654)) (.seq (.w4 58055904123619982 82833085074973814 108723895327721438 333620018016620162) (.w4 117877754821907735 65797973570168250 25131011259172398 112803023294631010)))) (.seq (.seq (.seq (.w4 116186594261935314 130677723676611862 225824194356121518 342769574162016298) (.w4 189929137382598138 195424897003883918 355584304586758418 255554533718428786)) (.seq (.w4 339814254387596757 55663684639331118 25125084203000342 91270741850921902) (.w4 342776591918501082 204112152186136442 334886444843991634 53410703646467510))) (.seq (.seq (.w4 636894270784022 243414597897356526 138559499994077214 235809967575338810) (.w4 355580155664210862 130685197175164018 13908008531988398 27102186404383993)) (.seq (.w4 239468412104156602 165304171172267890 55100734685906650 13872012360877614) (.seq (.w4 115336143466203398 137009892913781294 361772605223931522 342072925944883066) (.w4 237076084087425738 13864731342769382 130684978145070226 342777004461199278)))))) (.seq (.seq (.seq (.seq (.w4 117030456556028299 355583724960547210 46806255223115394 73679602408854962) (.w4 66781740256536178 115759992377116698 187819145367193134 63121680541753878)) (.seq (.w4 115478628921445510 24568813042342806 342776592017719690 111819415673704246) (.w4 141234057573115770 195415430990473258 196402705139606794 14713761551682586))) (.seq (.seq (.w4 27093325974405942 41589377552160798 117167251254608270 184867635224185990) (.w4 66648905501583406 95352704327814110 55944867511993894 65937529842632522)) (.seq (.w4 116187869926591706 108730561095607802 141234057564589994 63122535291882554) (.w4 342769724239718442 115757939428722519 62000612535764622 188662140310719714)))) (.seq (.seq (.seq (.w4 225674570561685354 30056823272834606 214548648886798 24566356318557914) (.w4 58056140324407126 117026745695538378 110127469048955234 114078195023413642)) (.seq (.w4 130679063973792874 356984094851403694 301073096274150706 335309602281950158) (.w4 249323656946584834 225816755431081750 130684978131176562 333628676870311854))) (.seq (.seq (.w4 117030456556034991 130685218568739758 46806109399617454 115058860420309898) (.w4 355573687395878402 297453257090901258 115619362217986374 22166835187223778)) (.seq (.w4 20626913501713646 115897345283392798 231450300777300466 40604464260254626) (.seq (.w4 73334504104470 115337947376323718 248478317189991634 225821097602131154) (.w4 115054548196458858 342072234532733322 114071155381184014 130678776002324346))))))) (.seq (.seq (.seq (.seq (.seq (.w4 46806109399617454 44554415731483914 291119224104125186 356991099865212934) (.w4 286199159496444610 137152954035015694 641279522443062 46656098768061586)) (.seq (.w4 25263128669782030 355574503427872474 114069051051677390 46795745625181298) (.w4 352309856374402 195417470977639562 291160860337186858 120543443397845081))) (.seq (.seq (.w4 13899594467839534 360361008335357785 121389715214113506 316031786767453298) (.w4 119701054329391650 12466265037676634 57913899783621690 356983957394753994)) (.seq (.w4 139972861850618562 260860308491013946 205829343394857658 113652408864800770) (.w4 141234057485292978 342073316788742186 87189516527707402 65942078204087418)))) (.seq (.seq (.seq (.w4 133498400495569946 54124565880048698 91271836783936754 115345115627325042) (.w4 13872862586670290 25268647767644754 46665363088278202 17382396268844762)) (.seq (.w4 70383804678578 41026092399919122 144609017011438722 308996042868728442) (.w4 113648479012462534 342063893706248074 112101595048257038 130678784800918698))) (.seq (.seq (.w4 333629110667775918 117446093544260915 270149309187687162 278873014893217470) (.w4 58619326714940818 121389775343388750 88175448910532410 51447198291428974)) (.seq (.w4 210902185079803658 132086159455618046 42574754550975678 119284094611004371) (.seq (.w4 17100100050979858 271421950874812418 310398220688624022 67203995434813118) (.w4 58484073821701890 19358360388048306 137018405409980958 131382746890701938)))))) (.seq (.seq (.seq (.seq (.w4 331658785599327902 46795990251277954 57916167586391546 252940875385350186) (.w4 227930325993193890 114781882259146814 25407426769528018 195451878081635834)) (.seq (.w4 112104249543563857 74242659959146094 110549746241837390 61015664999734522) (.w4 55666008251504286 307020027277935426 35537132817417322 225813306613629966))) (.seq (.seq (.w4 342766576177585046 131945701141974130 331649555941624978 46795990251277954) (.w4 57916167586391546 113791427267635242 187115110098870786 501950728177198)) (.seq (.w4 227653193293830370 342766576187021786 132086438630592314 356991679558258306) (.seq (.w4 54546215679364286 72796890310968626 71149086297099166 224128914878958298) (.w4 122233483177531103 316840440817061242 119700976968992630 203722683441947966))))) (.seq (.seq (.seq (.w4 333478374261591142 204990437491940602 112107870108195502 132086438627445866) (.w4 96899528193812386 137012216525425050 25410068357779258 34833604264666618)) (.seq (.w4 39908331494113298 54536861255008266 41024993098534850 219621965166090510) (.w4 131945696755780766 355584304674705026 99861817554085130 55381939038783510))) (.seq (.seq (.w4 58620146821045674 141934820227619042 351858786113818 40885492384203762) (.w4 286199679317121122 139966900445710746 342776591861350794 355576685398921014)) (.seq (.w4 141234057564589990 333619644555405354 19080407352639883 355583725041159246) (.seq (.w4 116857778690395154 115906747105748170 20486652819869718 112662809801198406) (.w4 14710643197021410 55663358124297286 303254998716064170 0))))))))
def a6 : List (Nat × Nat) := [(486,1551060607407753886745436725909578618741435899775348375582),(1349,175118407285020092016398784519982003053629823869255708),(2379,33234472853655834613136667267928899589),(2561,48416501688034673700118936798910325649227118911520),(2560,1551062102523928878986033322231400742294900163965838655512),(332,596749366179329330616587788367),(1780,170158963852519535194703705248766812725253),(1684,280426735867120915179163351647675872559132),(1203,22016489046618008288001137157588797789294985429022),(98,4888570807741065876422632034394144),(2439,328071085809345381789517508888163015598096),(2154,758416387128597662385515712820052549771850228241703842913684932451981277243236768773660992169050787985185866683274946192160906674181)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 212310466390729129 30048667378065966 112802181503454426 248478927143239686) (.w4 137009893001337826 141092744532135738 115476773602266794 130684879360819594)) (.seq (.w4 46795990456668078 189970885631616506 344459429041212673 53274849668440578) (.w4 115335593668838834 36522462815256590 227653193234451590 189928786274359770))) (.seq (.seq (.w4 132086438632427322 13866166674459794 141234057750587298 342063893547919402) (.w4 298122982160017274 19073505570261306 297315277915100866 141092650046659750)) (.seq (.w4 227794519195193002 144616503390307854 137012130489901646 327570023926793202) (.w4 342063240998102542 35254983535821194 226099106555428874 46802101896413198)))) (.seq (.seq (.seq (.w4 189928708926145550 141234057564589990 226140140966062122 316170343228448873) (.w4 179231362581472830 226101881111907546 51159294689871150 58056140239732750)) (.seq (.w4 40885492384203762 327573391331626190 189929511986340430 342776273992748242) (.w4 130678075927891766 356984094851403694 46796879496544978 320354132307552122))) (.seq (.seq (.w4 108721498674373422 121075221543717322 120823746025690910 143906347439038974) (.w4 225681910786360462 14710509962461766 212310466432270338 63408034675098142)) (.seq (.w4 342769857409518858 132086438653923126 342063240820756098 333619983607474042) (.seq (.w4 110549818956749975 55108431428517890 227926207119558334 141234057564327574) (.w4 262371287575759306 110833029316545670 342773387820598574 25407426769521778)))))) (.seq (.seq (.seq (.seq (.w4 58478193802421754 355573635856014486 356982067302829114 162203603041101866) (.w4 119136321914213838 74240723878481158 14010336076834178 73742454688902)) (.seq (.w4 19076408873393046 342774010586536218 113227619503247274 342063893547919266) (.w4 12455639245851706 57916167586382218 19355091044378666 342066157163062218))) (.seq (.seq (.w4 355576676787496462 114913518845859527 121949697259904359 322503233877773686) (.w4 169380541596240174 205125471492574610 111826395004209130 110130587516341394)) (.seq (.w4 86486143692243302 54539245135927566 355583703291331282 308993569029563002) (.seq (.w4 141234057681506186 333622397424707626 19073303612004683 319127282220475186) (.w4 58485319252903682 139972166273145162 137018405625339030 141234057542963002))))) (.seq (.seq (.seq (.w4 12177153598236578 57916167586382218 103907309805447210 73964815373502438) (.w4 261286253260118242 88173804073454686 141234057546114574 46795990452217898)) (.seq (.w4 12174177244882426 116855158754574730 208231226629889402 101547391683202270) (.w4 20057091481340722 41034471881246238 20484191613166202 14710643198460302))) (.seq (.seq (.w4 261005753367330818 297311476778997650 108723895327722726 113227619503247274) (.w4 342063893547912382 58054594158464058 361766085439457026 12606899632147666)) (.seq (.w4 333628676870308234 99434418012332683 196685929357184226 55663358259300202) (.seq (.w4 307028226373395154 355576676787490618 55946207579278430 342769677037675914) (.w4 86485357838770899 55946624156115666 338127525979689958 59040301973308850))))))) (.seq (.seq (.seq (.seq (.seq (.w4 112802181503844366 261286253367068018 115195405951640202 12463125469662414) (.w4 13866003426640218 46798717447636494 137018405625341858 131945701139097466)) (.seq (.w4 361770023938756266 70869836001617827 46832166683871286 124766749374091549) (.w4 144891935165058510 97187663521878042 73958978291699246 286192317545916310))) (.seq (.seq (.w4 333619983653080886 124350562592136875 254949826939823370 276623212067888210) (.w4 294643851162357294 356560215670987374 61011928230599830 109994776308942382)) (.seq (.w4 57916167356877994 292246098935522570 46804507158842058 276201742701232522) (.w4 114071919885230022 121359329592150474 333620473265333274 325178702329979931)))) (.seq (.seq (.seq (.w4 73964815170477086 61012585512371842 325041658515883566 57916167356877930) (.w4 274089387693351959 276235986454121850 305896609851969821 113794688263070862)) (.seq (.w4 260716212226949590 145030430605773922 251435106021871638 137011387596740638) (.w4 131663929814617914 88175367333285506 356990558458022986 355583703566985258))) (.seq (.seq (.w4 136452383684666634 97189189580950870 356991679531132430 355583703271279050) (.w4 63406135256786186 154181872122926170 325043668378518222 342777004461205410)) (.seq (.w4 307020529587783502 326167492809303182 274131624268467598 196402921099826981) (.seq (.w4 254386371156976658 127299006269820246 112107870186447926 141234057564727162) (.w4 57916167356884898 305797559380936318 130542458089180689 325745440463590862)))))) (.seq (.seq (.seq (.seq (.w4 129552755776882454 18515344222003698 14707074218394002 66785532464012258) (.w4 329264723530286790 342072384777683486 355576745505138190 356984949334675370)) (.seq (.w4 361767481278532638 83818122108970250 55101185638212034 86766596549183038) (.w4 278171530644097458 96901173387923742 308993569052232090 260860308466500302))) (.seq (.seq (.w4 274087081189772930 137152863683289030 16826713669838754 113656373186200910) (.w4 342065946855547926 193869567918843146 58485760524389986 281266329650663710)) (.seq (.w4 144471444891304654 86491920698115406 325037500807449282 137152863872165370) (.seq (.w4 130685609279032434 333629110667775918 154223984280773655 60450404220868757) (.w4 271414099837652014 72692602856474210 58618592168708118 88175367303007346))))) (.seq (.seq (.seq (.w4 145032616817657454 82690319420990730 255937949540093406 145034291871551402) (.w4 8518803618734022 112808769907261450 203966024734017310 256917824854756550)) (.seq (.w4 90568265348748622 86345951756226846 137152863819468826 33706639232271790) (.w4 17522313495121666 131386118370295822 342063765006385874 130678200556523166))) (.seq (.seq (.w4 342769938962780078 67625785930392842 64108144412264062 16258553793940934) (.w4 33850748236661234 217235986466931898 138559499968651982 131382746917053966)) (.seq (.w4 361770023938756254 325034004699883426 137158451636545018 223704523929265418) (.seq (.w4 137571154718433686 57350537242283842 251430870905193398 141092650145227898) (.w4 69832346 0 0 0))))))))
def a7 : List (Nat × Nat) := [(1349,40047739964483714459963536988550865035),(1881,38388006814603011529482245),(2536,72845381613687662428561487),(332,4888640140241468220224343423148078),(1962,22016477897606372235432078877236716477956787486750),(1947,328068427353353811956701668501332687388702),(572,2810215158459690272865288402122498755919413276),(2309,4888570807741065876422633846333498),(1095,328069424254055848945360880125437748396078),(1465,328071086073019184028704685016529053892654),(532,2201999470842788374729046803505462722508769855690263228995774626977573026505794177254192646137655533500604421)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 57917786527698561 122197612719048322 35825531385484046 16259305290930322) (.w4 210895145644262838 131663929839651954 141234057564720806 356985344373631018)) (.seq (.w4 325034528903473018 82969986072290810 21604018593140070 51447250958748998) (.w4 70870755225047054 130678179006973234 137158451407032238 106611531553376282))) (.seq (.seq (.w4 342072384698259790 110136479930324462 58619421129639494 57916167476938642) (.w4 206260158707730118 355584158657882154 51405028283721230 223002963393055814)) (.seq (.w4 117871299574047226 68188612355886458 197532415845795398 58619421127022926) (.w4 131663929839652662 88176346575998630 325034004935149166 55102912434873850)))) (.seq (.seq (.seq (.w4 57634228478878254 307020529606003326 355584158657877734 255333648910591502) (.w4 33149062257508614 117586186553328534 17668608576521142 636701231356906)) (.seq (.w4 327573395628827770 175721214614640490 130678788887613350 342063240790871982) (.w4 232429617909897067 346284596568720546 265223531300330466 238482150242061758))) (.seq (.seq (.w4 68190094158530366 124063787706027326 137018405450351206 130679063748873330) (.w4 57916167587696558 342072384698263594 55663684598572922 307864937314460182)) (.seq (.w4 26820607397041894 123920975586854118 325742910425468382 63833034692697058) (.seq (.w4 279301042622111090 58485718636370542 55100588621631774 206260158942610990) (.w4 130679063748879886 88175367534219182 325034004935149166 206296155107960314)))))) (.seq (.seq (.seq (.seq (.w4 129695795404803677 114781882388254122 154216614319686354 120687290396648457) (.w4 108307395156708986 311244466777164790 227927835006535742 112802009803727362)) (.seq (.w4 264805167105376674 206251371350531322 175714235410359822 130678788887351210) (.w4 88182930976083886 355583703550460626 356562220470215946 109714541550215630))) (.seq (.seq (.w4 327575040507055162 130678075904564146 73228676131524526 119559565300271478) (.w4 253400701975988998 73292030022061114 120683227531781605 73263928051960822)) (.seq (.w4 118997182343218218 321518239164075338 140953956909123558 132086159475806122) (.w4 219629584448424394 225673818856292534 144618650765298846 139972861904619930)))) (.seq (.seq (.seq (.w4 137012130491076226 120938684790147778 286199679218031538 356564343171520610) (.w4 308993564548599822 137152992523653002 327611869829336886 35826227136111221)) (.seq (.w4 58478490364217014 356564343370746934 342776278378021414 109152816535506034) (.w4 325034004652165578 86486144010495482 144470500187381702 206255060817481742))) (.seq (.seq (.w4 137159722747235970 129382934091468598 107459435569807978 296473361215065286) (.w4 177685036956715730 139966853238558242 333627693072190146 107737521901177135)) (.seq (.w4 139967085151456106 107737521901180711 121391252813449442 82689190920394122) (.seq (.w4 310543970433043138 308993568897572806 137152992523653002 352765001010998) (.w4 333621684542571658 129692132010002735 109714812113489442 291398062969392690))))))) (.seq (.seq (.seq (.seq (.seq (.w4 335453719875360550 264800958114367102 144617765839248634 308995858269802506) (.w4 113648479012462534 325034004790316938 137152863872165370 141234057772862578)) (.seq (.w4 361767481278539682 56513451640202506 58619421015480942 124350846034321102) (.w4 57916167359630946 110840498125838055 248476457495235746 112809830817142942))) (.seq (.seq (.w4 114071155381178166 24561382646550146 99476401433683834 274086716010471273) (.w4 68190991892158722 61011958429060154 307028784485699034 112107870059957002)) (.seq (.w4 109152816535637634 24569731985377738 333628655395480598 285919123365074663) (.w4 109145403609779662 227642902455199286 130679063973790394 99476659056480174)))) (.seq (.seq (.seq (.w4 191623438495060053 252272748895212942 342767941812165230 24419451127402154) (.w4 227642902455199286 141234057573106362 180186044954385666 265228646758025810)) (.seq (.w4 109152773773659214 68190365019342446 55382892734646814 94513055588616666) (.w4 256674175824627246 74242536410261417 113791235218022806 226376252182954442))) (.seq (.seq (.w4 131381926699142510 99996826625576606 256637694356294174 492845670272318) (.w4 130679063665514822 72979262126624686 137159533719258734 307020529563536138)) (.seq (.w4 206258762896582562 333629256662459898 99437909729287458 55672180043876378) (.seq (.w4 112801112235114742 342772447407315270 130679063747039034 57916167587696558) (.w4 355583183579588650 260583660048328186 58626975862950434 129552652917738922)))))) (.seq (.seq (.seq (.seq (.w4 57916167356884494 308993573192540102 110834953358217098 130675507601408550) (.w4 225673801675902894 342073316788735134 112950369693574410 124766242595209418)) (.seq (.w4 112107869982499894 355583183579588514 286192321918215674 144612178174875746) (.w4 130681052342854222 137012130696466350 63130235118658826 120121235401149494))) (.seq (.seq (.w4 124350846210083594 109145403418158606 303968229724586682 110130767672845469) (.w4 26248686492525774 327996415437743211 71152612321598894 193869530248841270)) (.seq (.w4 53132158123581886 352159408915434 219625259497096330 86491920698120462) (.seq (.w4 206255060635552450 355577449902974478 109152816535637634 111404762300615114) (.w4 120090557598213142 115061785463555958 271273259145826114 94507407523643594))))) (.seq (.seq (.seq (.w4 55667580183053926 23997032441513598 274095628055151446 113646876938536322) (.w4 260719639594729474 248479700252171510 19077035719852442 111394471697124426)) (.seq (.w4 109144613070513174 111819415888537082 130679063743899514 333629110667775918) (.w4 284926290309850135 19642188977873330 304489114552964026 130685609492030970))) (.seq (.seq (.w4 325044123878100910 116181925758673359 16826558952836350 114078195023416418) (.w4 58062637735323514 19636450998291146 342070048425708622 141234057772869134)) (.seq (.w4 352086417670146 255192494733853630 114071413062962018 294080115285335127) (.seq (.w4 67352098816068298 25271688739096178 492720803089506 90572246917645250) (.w4 342776591912470934 140951912781253746 216845595304857254 0))))))))
def a8 : List (Nat × Nat) := [(2533,328069424254055845016130605449008415981614),(1481,1508155971381837969964049527990714170366177049486907883548),(2309,72845381613687662428954703),(2163,40047740011527250005732792614743654446),(1813,22016477905775475291968993250460854796234338549788),(1540,99153401692461188942935946973766934711606371754663678479767650350)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 325044123743103017 216851466687023558 126736627331827933 65233898284979770) (.w4 495985244569778 237354124155364562 91129458869734798 19640965013767794)) (.seq (.w4 117025229539444702 312931504136588762 342776592009339414 131524545235986298) (.w4 325044269701598850 203970422780535246 331479214090030070 237357349696898094))) (.seq (.seq (.w4 343329599019093762 116179331410233118 33707227609497610 248476461694780354) (.w4 86345213119765482 137018405411823558 141234057564327574 137158451608102954)) (.seq (.w4 333629067699749586 98030487599097375 357562477776038 248475576923266422) (.w4 70868938454801386 264946849594281170 130679063961865266 342063240796114862)))) (.seq (.seq (.seq (.w4 135463343724731499 91128019948343998 115334906478265350 33707227609497610) (.w4 306041251233072066 137018405509077994 131663929839651954 114775731875155622)) (.seq (.w4 331620381288628946 342065985284145478 269170596594820622 108301072958554886) (.w4 306179557837442038 303362566042356194 137152863720115402 94515662372276678))) (.seq (.seq (.w4 69314946320238126 110840167372097494 333628676870315382 308999208234554351) (.w4 179512738890847042 137018405409987958 65797462639316794 56796946074372734)) (.seq (.w4 307864937322710962 227195544332995102 187394179906866202 258467925748811706) (.seq (.w4 200202618576636202 110129157067051966 177860533642137510 116885789139733313) (.w4 115906747101291722 302098651765875278 34551682758284222 6122495220974506)))))) (.seq (.seq (.seq (.seq (.w4 211108380475542 231450463985402354 70863260576456506 137018405414571238) (.w4 141094694449122418 65798278479684490 307864937351547698 25404222687086194)) (.seq (.w4 37510850768086522 94507450609507306 216816578670036526 356990558723836358) (.w4 329441457418872874 130684810319570129 216806876389904302 101376229763786234))) (.seq (.seq (.w4 331370138022644206 121114034054696982 184582509525672526 231446160428573066) (.w4 63402837960892218 91137576194084050 342773963321181810 141234057547943734)) (.seq (.w4 320117336823638058 25406619275956026 72974395940611578 100847779929590398) (.w4 343338498135100230 255976488449808402 82825959719772993 264946849594279902)))) (.seq (.seq (.seq (.w4 130685218649345074 297282452756697006 115760129775175282 82828505813453842) (.w4 121143433198110350 124626350999276353 308857491429467338 65379841220351446)) (.seq (.w4 144892940135237378 110552743986274894 20625917004421806 492815317664946) (.w4 196821899319771138 110128572873645042 331656474997103026 317581815739646510))) (.seq (.seq (.w4 100841509463854134 72975271844972250 307864954488162126 114772197315125782) (.w4 342071757691361298 111819415696909838 131383807747630970 356991679558258306)) (.seq (.w4 333622401890067478 177681429397283279 216851745894894834 226382273711243497) (.seq (.w4 342776592054160594 276027423933795970 112803732110642254 141234057532220094) (.w4 331621132900043206 276060154787987782 197385433426496030 141234057760938002))))))) (.seq (.seq (.seq (.seq (.seq (.w4 24568611277449258 311213582916069242 66788560636682074 55663358358656474) (.w4 307028226137194618 251149490386436102 331649693279524570 124344536655142250)) (.seq (.w4 114078194825497842 131382751215686530 141234057564720806 24568611277449258) (.w4 304493366773360506 110136685147038986 91979531642145870 312932582155160710))) (.seq (.seq (.w4 112100761943744262 141234057572977834 254709850853018678 90990086958162693) (.w4 117026741528103626 63126764963466410 120545281635322398 112810492449195550)) (.seq (.w4 331655474176655710 196829149501260334 111826395129515062 356991679558258306) (.w4 304486305632298006 255976488484808570 147143116524033493 355576676784477166)))) (.seq (.seq (.seq (.w4 72981783004515518 91129295670019630 115586141935570138 73683168401359494) (.w4 320253130579315718 15275495908641954 17102978570059786 76216552333826)) (.seq (.w4 26254450040051086 137159142902926546 49050414281460906 99996869575246518) (.w4 88034741668480558 8665858910128670 261283453048389646 304486305730468970))) (.seq (.seq (.w4 130685652425188858 333629067718102958 225672586238530959 113791888132080122) (.w4 196688321652918686 12314536782921850 331655555781034310 58056995118711342)) (.seq (.w4 342772769320274374 140953956958669938 111403641592680086 344182923065232574) (.seq (.w4 24565638828065014 141234057573115770 112810466439793066 304495995213126914) (.w4 351918046551975978 308997142415085594 196685667235859594 59047358615850042)))))) (.seq (.seq (.seq (.seq (.w4 19643000956587298 116610275610135894 114071919885231630 111403641592679530) (.w4 307864937304755390 227642902455199286 130679063973790394 307020529568911278)) (.seq (.w4 342070276088990854 194150722040046030 196687916968551690 252273719635805954) (.w4 61717570113703118 53838773492223030 201187922821317358 303827513698487614))) (.seq (.seq (.w4 91129450186087033 4300175226766962 331655555781033990 194155347536314926) (.w4 344175535769454298 307863519969609246 227646329831498262 24566502222929154)) (.seq (.w4 342072234634316894 355576676808986422 130678767421297538 333628135710199726) (.seq (.w4 116888555124466127 186693365800176826 96619350403386026 86626589162276894) (.w4 37510060426463774 130678239113321394 286192321918209966 219625036151721866))))) (.seq (.seq (.seq (.w4 225673810266097126 115758755369258142 110135615749203210 115485161625948750) (.w4 116604541821197234 19640978108261374 281270113316307422 114071155572680186)) (.seq (.w4 325044123642439546 141234057572065870 8521320469565242 353160144552370) (.w4 304489024453018762 117130092475656234 115197201296729326 110129157060633810))) (.seq (.seq (.w4 94367353114661566 91130167343384102 197387013954143858 356984060473972754) (.w4 286192321918215190 139972861904752650 137012130491076226 225673810266096474)) (.seq (.w4 24569732215016606 333628655395472586 120121218250741227 124342170356614798) (.seq (.w4 130685218649345266 279548537086480302 279437644191829782 219623489938199118) (.w4 139972861904752650 137012130491076226 7962866 0))))))))
def a9 : List (Nat × Nat) := [(2439,328071086194745828394052175907390388559930),(257,33234188860310930744071346177234403333),(2340,280426735867120911552348697566768508665872),(1540,37222440789797506172531661783456776197),(1961,2821372338700318575708542491966451548022079533),(2235,2687546084784948213822045581122332181013954576),(2158,209814185872163096564903068379188807312332967798075744469997813765),(2163,596757828696982654562750554158),(306,596749366179329330613567569966),(1402,596749366179329330618869342254),(2025,2620642487893633679802343286718129144620130350),(60,14466852383876446951908758208508479755240504419552189340051584688184336400)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 225673810266095857 279540097475742878 8518138006144770 308999616395545818) (.w4 137152992523653002 8559983739998006 103381823752839913 106751075038463542)) (.seq (.w4 117307679498111946 96908221236584890 139972166274582938 251717083327172406) (.w4 351979176005270 114781542855672970 40602767729689970 260860308567955726))) (.seq (.seq (.w4 285066469173690926 43139439670400490 114078585879340054 113655960896474754) (.w4 251754363852497358 184579868217772665 251710769682385310 88031559120653370)) (.seq (.w4 111394471688871846 96900400277816522 137018384115502986 130685609277198138) (.w4 325044123878100910 11477880549123338 43174783098887243 55665247997862285)))) (.seq (.seq (.seq (.w4 219624293280719550 342065989711102370 110694344712850602 356990558723835082) (.w4 333628676870318122 276206870870791659 43146479202796242 197392103775872930)) (.seq (.w4 355584304826754070 113795490551014666 14710797800249498 307026796110612014) (.w4 248480460374740366 118995318163316394 43142064119290954 141234057573115406))) (.seq (.seq (.w4 19079849231591466 333629067699757518 112382327072134635 55102890742587950) (.w4 65522945268976162 25412327542034018 112107848496906954 67064769819518842)) (.seq (.w4 342769818698059042 183489285900380191 129415076489532557 264802199296609894) (.seq (.w4 129556776090934522 112384178115908702 74523233924746054 55663358127834958) (.w4 307028226092106582 248479700165525510 120121492917266462 264938401526385954)))))) (.seq (.seq (.seq (.seq (.w4 116610275612892414 175714166690752014 130678767421296550 325044123878100910) (.w4 342071757627133002 197388513162110842 94514446081959178 307028380758772990)) (.seq (.w4 141234057760941562 303650423591086122 333205604250133770 342774122306283038) (.w4 325044269701598850 355583703531323934 261182860591172662 112808885943868309))) (.seq (.seq (.w4 19080390177268414 261146495202042318 141234057760286586 16509260817311786) (.w4 17103077518541218 307863258005441670 65514982605267710 131381866602235710)) (.seq (.w4 58058524067958430 107737362825388419 202874788245342846 211555342549518) (.seq (.w4 251147506368580742 67352098839272342 255229206891267842 141092813251618318) (.w4 303643817812502434 261144768344825194 304496407610196510 208408076227120770))))) (.seq (.seq (.seq (.w4 165298656430593385 127863987512085022 311244243396136294 55666068354565966) (.w4 110127709841070234 331647893470519830 212310466447484446 261146495113298642)) (.seq (.w4 342772176863824326 132086438632427322 19080970017115778 333629067699757518) (.w4 7116844669900267 24002302507286602 260716199367083394 14433175512882422))) (.seq (.seq (.w4 342766902578053862 130678788896132266 325044123878100910 342071757627133002) (.w4 100278120328570746 91273859768977234 97469757203778674 129556939132832058)) (.seq (.w4 110130514223504626 2613747693849942 116604893940489578 175721605765735930) (.seq (.w4 356984949334675370 86486143962915862 137152863683289030 225673810266095742) (.w4 361772820024593566 97469757001147658 115483190285633850 264944242485824742))))))) (.seq (.seq (.seq (.seq (.seq (.w4 112107870186439374 141234057772862634 286192639939126294 219625036151721866) (.w4 225673810266095910 361772820024593566 294637502268024074 86907089216938382)) (.seq (.w4 115336143466072478 130678179198608890 96907053197103022 139972166322293146) (.w4 137152863769794026 333624918482946502 122091543072645519 104470607421050166))) (.seq (.seq (.w4 108161752844667806 114071413062961690 154786234120735426 65234495254234969) (.w4 58056994996685214 47783781308633390 114071155572680186 144612178149575362)) (.seq (.w4 137012130489901646 254811925003962822 355582488080354362 141234057744425422) (.w4 225673810266095742 361772820024593566 104641201544471818 91130167434348966)))) (.seq (.seq (.seq (.w4 268887052678006386 219630074329107514 351979052534214 310541681173007430) (.w4 286199112381439222 139966900445710746 304486138241684970 141234057774179350)) (.seq (.w4 137152863872165370 361776565158481010 106335415900939530 58619421182206882) (.w4 137152236569822830 8800763028147218 17667663652783178 213858153586557194))) (.seq (.seq (.w4 12174563791670378 282255275768191855 159814957966099446 4292955365249130) (.w4 229613218694234214 325033828652226266 111819415673708854 127167361106119698)) (.seq (.w4 12184231684279346 355583725055053386 278735690596060806 292251709193127998) (.seq (.w4 25273419479453498 97190086955574778 278776240785133142 112810195939693677) (.w4 358532181193990218 116468945608707458 269305128990482162 211108384022630)))))) (.seq (.seq (.seq (.seq (.w4 3589388068787930 361771076190276722 25266564903538206 355577192088675834) (.w4 333628676871622230 55663366988660839 306460109377702542 129270653986742834)) (.seq (.w4 325035920432244746 129126755355135214 114071155381183994 109849490501209194) (.w4 342777047193813338 204526865858504570 250587575520133550 325041993255692014))) (.seq (.seq (.w4 361769031783751990 342063236496559646 3595229110142478 356984567292035418) (.w4 213403137338707058 213463957173640146 298163349321748049 212868902248716894)) (.seq (.w4 256072880263726170 6123087950315522 228913817629955138 113370560309829910) (.seq (.w4 335597451179790362 137152236541642366 25265731545402538 12180215899819198) (.w4 129268192773344358 26954942078714626 112107848410799602 355577192080672270))))) (.seq (.seq (.seq (.w4 342777047192380438 146684458224134186 109150686372364802 110690616810734322) (.w4 54536874297861142 342063236405592166 128715473645538418 299806145483581346)) (.seq (.w4 108723191102380782 88175002183601694 87189934484268055 102536660028302726) (.w4 112101595049691542 88174821831411466 335316219736859914 307020529567992738))) (.seq (.seq (.w4 127160033753369006 299138113521389130 119981674770015254 112108303996485734) (.w4 325079265282172430 58478477530179237 58057634970149910 81278865537042186)) (.seq (.w4 342766262522809886 106330356178200482 107181830219440494 127159638868173130) (.seq (.w4 333619987948053386 54115177249016727 113367992002354662 138559499988967718) (.w4 131945336070016826 2851 0 0))))))))
def a10 : List (Nat × Nat) := [(1810,596730625393610091750767190033),(1303,1020139064493251303135014789260),(2144,1434580468796708291933628178021553315521719280027709055004),(1852,42041622530409447519103260816487719052),(2536,8892258497764607230031),(1755,384649694308623924058913378596703560137906281546637317),(1516,20771256480102827463580880650018988037),(25,4888640138125885010465428785807389),(2309,344405803064001252274940835513569475960890),(619,344405803064001252274940835513568602832902),(741,189339092571200252598261310575715779169124959453192250),(712,6654072146847838081093065080074738259177851991974309096256057148145106949)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 100320826168249121 71066704221777 27100184978722386 239468781474096570) (.w4 183459307170105202 55100734685906650 100284830211049006 116460656248425858)) (.seq (.w4 137018383953758638 63404010297953386 91272141777078986 119982649552609590) (.w4 356991490785083494 260683674931367026 325043853020826006 97190275976858058))) (.seq (.seq (.w4 3592467531106566 263083470741382670 55662155707518150 168964724399213690) (.w4 113930439274205346 78544434823286 121674583127301466 19080969986837610)) (.seq (.w4 140536821145215286 356991099714601318 67069368768898938 245381718779694366) (.w4 74451116169438 54121078465701618 86351560999502594 114071155572673670)))) (.seq (.seq (.seq (.w4 19072895401142178 361769701826307578 298619947469046118 128986606041633401) (.w4 118159491698066946 67064748466441818 61718987377550650 55663358185507746)) (.seq (.w4 230185274264199726 140677038946582886 299140192249253506 97181716137970582) (.w4 112101590944255574 63404010297960314 356984519719587154 74769976817690126))) (.seq (.seq (.w4 297313740488248378 108723122210414902 116464152176035442 11617970513941783) (.w4 221558652900147922 329118089120392938 132648503796768866 251146054441701310)) (.seq (.w4 355583703265510098 291406369281216134 137159722729016862 141838385429292962) (.seq (.w4 342070945959584081 342770033451402866 27102663368936399 112803869624700506) (.w4 342063047439354994 300168059829030274 125473464740417029 55664152795219818)))))) (.seq (.seq (.seq (.seq (.w4 300132063687418898 67205395640422194 19072590517700222 116462962587929674) (.w4 58057695121974778 127156430362445578 128707617869998122 333629067700414370)) (.seq (.w4 70869835931751703 19639290018439507 73679354556093027 170926364769324626) (.w4 297170812533673454 288028334629391878 313501914430771810 137152911124925294))) (.seq (.seq (.w4 109142697565293738 121678410236625454 119980480598188290 127158852703561770) (.w4 342769574163325238 126317614662328571 297209484354585222 128994977169219577)) (.seq (.w4 55664900085451758 297035838942683418 299852169051441462 299139694292176258) (.seq (.w4 127159638695677750 119980480624665482 54536552316207206 12606444144102294) (.w4 356984567292040470 141766901058840078 203859147484897546 112379015476220350))))) (.seq (.seq (.seq (.w4 113371711498289158 138559499786723890 58057626402492218 127156430362445578) (.w4 286897083029851166 25408912718242042 128707617869997562 342777047410878330)) (.seq (.w4 288696259081211526 291933547470979842 113368924092435482 211121498816642) (.w4 333622208346391390 359093593581716311 85921952552260438 313502099064949222))) (.seq (.seq (.w4 111262066417279670 30053408763350534 278036277768947562 137158451409522486) (.w4 19632989258974986 112106220720818490 297035224578067998 342063240866103654)) (.seq (.w4 355577192174519822 333628676871628842 86345221813870303 61998468478379274) (.seq (.w4 56226982549727198 176142534001494502 55663383956228490 126321939865871030) (.w4 297736111691473162 129269919491497978 297035224578072590 54541572814340454))))))) (.seq (.seq (.seq (.seq (.seq (.w4 3592467509871314 137152863871509386 127167361273629810 333628676871622218) (.w4 129135766216147047 259739961951455006 74805920267570514 58619421018620234)) (.seq (.w4 112101590904283394 139967360018222186 127158496210520770 333621770285681098) (.w4 25270881315227727 342769866207199774 66226654374436591 85218239357717470))) (.seq (.seq (.w4 87330280927594046 119981494334727010 26953889872551662 114071155366756682) (.w4 88174675802263114 74802557137389166 342777193435299942 318745408303867386)) (.seq (.w4 54118321102727177 110129620839763546 106336065454148946 63826235824742494) (.w4 74805353349450806 342066019615180398 111819415673704250 139967360018229114)))) (.seq (.seq (.seq (.w4 361765823405427098 74847620158262814 15411294183559237 287184970592354322) (.w4 331824412418966222 139965964379955433 299806506032630466 119980480511287554)) (.seq (.w4 112107848671634646 3590981459840018 74802359578863658 342777047193823098) (.w4 18094982974054731 637796217455822 212729028161640522 4293522077589862))) (.seq (.seq (.w4 165163381832220682 287174898799157214 19636210396243658 55101373790126438) (.w4 91271690819406238 4155696696332646 267893811510709414 252132033141870210)) (.seq (.w4 109144561595386994 58054598664716846 168928347261701458 75086769622138) (.seq (.w4 112105632440716314 104892836997172254 97470325282637366 86486143809687354) (.w4 332776391894017339 154602774572632502 71286177213783282 91271385846187634)))))) (.seq (.seq (.seq (.seq (.w4 85649720305163507 52426404553753914 314481983006246454 39060788415893862) (.w4 34974191621049510 52714485350990974 70392366957494 4151899792150178)) (.seq (.w4 260719626942093522 141661759162093578 130683118369836982 129268209885978090) (.w4 129129770239731002 111819355567492918 96901229049089042 19636210439096730))) (.seq (.seq (.w4 128715284347561466 63404010497320866 193693094322186282 55952199054068298) (.w4 129270357612628282 267897522178957326 12605155961015634 113648479012456526)) (.seq (.w4 342066393198563210 355576745505132346 342777047192381482 255092764395339879) (.seq (.w4 289852712057507154 121671787315922462 308013771018412962 46797003800912130) (.w4 112101595199244254 333619983607335954 53840303756838195 342776591927809698))))) (.seq (.seq (.seq (.w4 145039380402244714 86345212977157798 137158451434425478 187536454003696906) (.w4 159675294202013558 25262961388884658 342769814359188986 144895451824361110)) (.seq (.w4 118152555383956018 280278916674820002 33428548677471826 78028969935134) (.w4 131382472125654182 320110103871694890 203861539697921850 119979479794647350))) (.seq (.seq (.w4 355584158832862734 122909086936534130 113931032260581874 26952000115120638) (.w4 17100032192093810 10916215581115246 342776591825177986 493150516445583)) (.seq (.w4 180643431845007010 128986335433267322 274231314864735750 99997084602797698) (.seq (.w4 307028226139948574 203861758823831206 121668381179584238 88034754373684338) (.w4 3590234047450186 330135734593064478 0 0))))))))
def a11 : List (Nat × Nat) := [(619,20463342370293082659655401099224021749661163577360),(755,154166228412604679744708126476719698258341543281115152),(2132,323987697385974568493675119130529844256814),(1176,28580937371525883955021826870439165957),(2051,2819569409460071549135262631436320),(213,20791728846995575352040061792559245809288175530837174667845637),(2338,347124406054425839026204738222909354500126),(1979,180356429097424068634759081466611927339828631600103453),(2357,1895752556484923594379247374077506514835447825),(109,5172611207062104395664770129584267),(2482,15712692655562618868104450654274291047602172698641),(1852,5132034008454481987983272769200267),(25,72846045700980666258522170),(332,22016477905773315296475842459530170389927133978670),(1448,2832475066117920770852241630236382384701693984),(1449,42540468458990187652392982543303401611),(2345,1477500819802001879546970285656930715416634614237886783517)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 356991099913571665 301645697168254458 325702160953707034 57916163060602534) (.w4 333620279932552982 71895818347563 213857376182805738 131945426430273258)) (.seq (.w4 221636820300801530 196402916673785349 150522117787296558 207946641989370382) (.w4 221595163560841142 53838310566989086 129136586388210434 291406369281212814))) (.seq (.seq (.w4 330101726759552898 112101595032388302 57916163061517482 127156430294286878) (.w4 342072926177404834 151197322095961978 89442610237876186 173461812815531138)) (.seq (.w4 55100734676345226 204008359128925742 111819355567361014 91130876014038162) (.w4 22451457443858186 323488422037622354 17104511941288710 350513241168216066)))) (.seq (.seq (.seq (.w4 129269026149703138 19070704938849090 355577145151259954 112100190747299414) (.w4 68198353375530154 342777047077299366 160090475867576255 774998978527462)) (.seq (.w4 108728005744721922 16079506200661918 134338023744405558 132511343980911346) (.w4 18511577755222246 141659323842232326 213854601688453046 26956522687628794))) (.seq (.seq (.w4 127157748823428114 301674746945801266 57916957633612318 116470345523341354) (.w4 342072926172938342 214138648183023482 3452060759818330 51017731482420354)) (.seq (.w4 288023588650555770 199636129417334402 308004820096978070 58486367384833626) (.seq (.w4 129127420969160066 109848390716170622 57914904552613030 112101595239222510) (.w4 108730561093504170 342777047192381482 46840580473556114 147844737990466677)))))) (.seq (.seq (.seq (.seq (.w4 229758036597087202 175711525425718486 104641510727320110 108160988368539938) (.w4 114071675035001534 159071736611277254 217792210282414086 149253641902168634)) (.seq (.w4 130678806157006854 155731084082086170 113367798625670474 308013672111606946) (.w4 309837078933087118 55664552259816590 307020512486689730 107741593510289690))) (.seq (.seq (.w4 358814171580664118 63405427624182482 51305224855947806 7671144481752346) (.w4 275493635603497246 137011657923826554 88034754368703658 109146107963310182)) (.seq (.w4 355583703291331118 361769135037417438 333628676871622174 119979076238214007) (.seq (.w4 70862276999054962 114071155572023606 127167361043736442 88034754586683298) (.w4 147810499597762662 211237259772834 19638242159697886 2322518927770531))))) (.seq (.seq (.seq (.w4 203827580560802558 25413577161376514 55101601287874042 92255960075537002) (.w4 333620902753799158 91982645536000315 67353327114325126 118153066451895042)) (.seq (.w4 342769574020710750 128989213222674779 111816838692540618 180081830743806975) (.w4 125476896461361174 100841509400548478 55663358185507454 118158289367933486))) (.seq (.seq (.w4 203859078714032478 147846786736524890 91130712830182098 19633830991301970) (.w4 137018384130049330 355576745505132346 342777047192381482 333618325749959826)) (.seq (.w4 114071035301627187 183030630662055075 76602896876006 290277651971514134) (.seq (.w4 25265697144901290 53832920690658642 171040092486831706 55108538636765794) (.w4 291546187836100450 130681799688260654 228487903017377850 27242773667841530))))))) (.seq (.seq (.seq (.seq (.seq (.w4 73966623362449718 108723895254058626 113649793195248070 97744361144257218) (.w4 112106538442362458 25273419491640626 342073359951400274 12043179873380218)) (.seq (.w4 119988778482214103 113656373186209274 127167360986056682 116435158185748386) (.w4 171356462800119766 96619350268380878 87470064931637278 297310587816315314))) (.seq (.seq (.w4 329962393725110814 299140514368392794 3591492556360818 46797390359628482) (.w4 342777047192381482 110129148629263523 342770093606642046 356991490554399858)) (.seq (.w4 361767481503711334 55386234093085055 96055043141733338 115056034294866682) (.seq (.w4 26951562092811938 88034780141653818 96901229049086054 361767141960386970) (.w4 19080390397464094 333629067699758242 67633256156007123 57917661963290238))))) (.seq (.seq (.seq (.w4 121670533228955415 46799486303667990 356991679545147494 85643156580312590) (.w4 86915309748031330 342769127265997310 96902032080971682 333629256403323290)) (.seq (.w4 94370118925978323 86626576276588930 119980764018838046 97464264801980522) (.w4 96900400297345566 113225995927490442 112107870186438758 356991679757880490))) (.seq (.seq (.w4 36668967266526474 233842821079826442 325318640906077018 54114369689031314) (.w4 129269107588531798 238064812676417086 277468934308698862 112101595011162226)) (.seq (.w4 342062574992166058 361767502725188042 128704804724082742 333629067700414370) (.seq (.w4 112802778683183643 111819647804579326 12177145073174126 36669981110668874) (.w4 48628154631133590 240170136827631039 195840306042438086 24559497069665778)))))) (.seq (.seq (.seq (.seq (.w4 216073206569042266 113369018574898654 112811823877528734 129270374577022326) (.w4 54536874337047998 128704804767469142 3589555531091058 109848300776925050)) (.seq (.w4 116462528956270210 307973786019374606 108165678429705074 88176221990756730) (.w4 337145519476679946 126321827978745326 256494074726909470 49051574085558830))) (.seq (.seq (.w4 10910597887230970 121677619668517074 109847377144122482 113227495125616258) (.w4 89825928813022806 309280154879592218 318428186269917238 107737255396838266)) (.seq (.w4 311664858084869662 155164938542057150 113231016707557250 112101595048251930) (.seq (.w4 355573373874277470 361767481278539258 356991099714603062 87330504274907675) (.w4 113648642301037226 174164340570884955 126314436336887154 157277538444973958))))) (.seq (.seq (.seq (.w4 34411525123415150 112101590653535142 24569732035579050 310540822210356730) (.w4 342777047193814530 333618325999125230 271838498395947987 122900084404061158)) (.seq (.w4 71281456780866 108721361193993190 113655960768283322 12177213786497146) (.w4 321518239190158922 102255193520803858 96900400081078246 116462962747967086))) (.seq (.seq (.w4 163048651937097230 129236617440595766 308289881456058082 137152863648162426) (.w4 342769707028777418 86486143809693602 361770689603242714 91556763950228746)) (.seq (.w4 351500452369074550 144752447588339290 114071915781230154 88172146080032634) (.seq (.w4 361769267957402674 356989768318128010 301499303196036210 333621173313407834) (.w4 8571 0 0 0))))))))
def a12 : List (Nat × Nat) := [(99,344403144040055170004406227474327311859784),(1492,10446151771837353080285818870649995292512434466590901250793489),(232,2319466716254332093957791493367066709876514833),(1050,155662897433062073958656133996241857917911218761621521),(1448,42207167537777435345236087295955034144),(2357,231415106992788524704497970468445619462161),(453,38219868931070414059047192637383778443),(25,8892258497764607230010),(1391,188587788192535199757563446340455618024565001733513232),(1794,42041724006836392597048267365634105422),(1158,4888640132685681906179708048089104),(726,42041663164562364593356412664348491916),(249,699656771949695828585963973309806338613258),(1028,4888615373884896198572552342446096),(2142,23112682204079189279346174674990317713617511874638)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 86626537667758501 112101637954670590 52852563033564426 184754621851967310) (.w4 108307893579484753 121669622561185846 48626445296931970 108723190945874670)) (.seq (.w4 184757078576401646 166712129938459433 308288915058398338 144757708826158002) (.w4 96900400081078246 73962525980691614 112101590904276610 3589555528600746))) (.seq (.seq (.w4 57916167573809018 361776608321146094 104788063557625098 95069872094905894) (.w4 290843372066245258 129135147574175110 12178901916911106 88175448912367418)) (.seq (.w4 26117264496205294 279859963885060794 355584304861741598 333522844253366178) (.w4 325569498206506369 58478490314016538 86345213002981102 128706200583736454)))) (.seq (.seq (.seq (.w4 132509693897844238 93805756084032375 278591922017079902 307020529594733430) (.w4 295482301829817382 333481406640754262 26107244584701086 342067441270325790)) (.seq (.w4 361776565158481010 342769707056955494 128955700809639842 167277429180933150) (.w4 57070702967590174 357686042614892102 318425970022488686 137151648349363918))) (.seq (.seq (.w4 88172146307435690 128709408932300398 299139788841485954 356991099714604146) (.w4 346151065192211722 108730148993565730 346189497488182858 354025154121240729)) (.seq (.w4 14990035050637126 174726302818150215 212872050560146018 39624030629073270) (.seq (.w4 353750271903466406 108723152498134166 98028636467562954 11611644123090522) (.w4 129130573364399490 342073316705377998 299141012907163750 220651657866323874)))))) (.seq (.seq (.seq (.seq (.w4 212165369342004817 55663538605986414 346147797742854678 233559980293819814) (.w4 114071447322034922 342062574992165994 119989749090290122 112106538496889370)) (.seq (.w4 277467898975816942 355583725055053386 65656536073938543 60878436315630102) (.w4 109997262871660290 299139320611546734 111397134489161526 342073316685841082))) (.seq (.seq (.w4 119989749144815214 277510037168394778 55100416858333377 95211807916361262) (.w4 175151749472526854 97183421262136834 51017903518098698 199921590226066258)) (.seq (.w4 269586071522575178 24559488452198810 97188154483710719 277471377899327062) (.seq (.w4 355576745505138170 116462962414397482 342777047193817626 91271381791579855) (.w4 86486143733270986 274763681281280730 64671807356603314 321524629860453162))))) (.seq (.seq (.seq (.w4 122942771307940214 233564382634774106 111819415580115690 3589555528600594) (.w4 139965199630542330 58619803247643806 54537947934689334 112106538700181078)) (.seq (.w4 116465247445393102 342777047193823274 271385981805209466 357686253004589982) (.w4 58619335278136706 57916794424860982 342771128720755950 361774181425948578))) (.seq (.seq (.w4 52847447696844042 26107244567533758 277467426533212702 24569586239481358) (.w4 277509581913784422 63545469278297741 65656536127971010 60870817043645982)) (.seq (.w4 53842733355214090 314902005024327499 179793831519787682 107737349889526394) (.seq (.w4 63552375589506650 137152863681973382 238066590626286738 91131004794111678) (.w4 3592205738246842 277466039535340650 88173803985505618 112108303996488942))))))) (.seq (.seq (.seq (.seq (.seq (.w4 128953527556187662 162482334511334022 179371571803001350 111820115769368626) (.w4 68190094204930506 307020529593420414 290034174420519410 11192566745074973)) (.seq (.w4 24569152285775502 238450222377936378 128995857452699422 74242776936285702) (.w4 289992882789356682 129130100994805122 26107386071424494 14005233591460150))) (.seq (.seq (.w4 342063215004290218 355576676684598366 112108449742391186 55100610127398734) (.w4 55664560984891950 91839678762000918 342771128720755950 196688136038098850)) (.seq (.w4 55107567935751938 111397134470292014 342073316685841082 68187740542273994) (.w4 361767481348263250 114078628754951406 162026115765184014 96900400075318286)))) (.seq (.seq (.seq (.w4 119987176414449546 116462962464985626 88218115348178446 229622088017972825) (.w4 112107870135328494 24569586239474858 12606444144099430 112805325394225018)) (.seq (.w4 193417370306677950 7670925652727158 140526839582753054 130683792401698718) (.w4 140396616248525650 115056188937405166 171915551526293082 86907114950435674))) (.seq (.seq (.w4 119980480577604018 114774387513172042 114071155381184014 3589555757321234) (.w4 355573649047880238 86345891651324362 287149379364923434 171946410815986526)) (.seq (.w4 24559497292353429 272541339607408863 160091721346913078 206963043042790786) (.seq (.w4 30893427033187626 70392370365266 129278178655936282 171914503570268382) (.w4 145039699233932814 138559499782529586 3589555761777834 137158451623952942)))))) (.seq (.seq (.seq (.seq (.w4 299140222627414374 333628676643563426 175152904791171931 232291169549224934) (.w4 137159143062575486 356991679532960882 342063064598905530 114774112881934694)) (.seq (.w4 359799324460550858 125469960118801198 322783970133745034 40180748681416066) (.w4 30473654106656670 54114369709746154 175714072180100698 342063064598905530))) (.seq (.seq (.w4 65797466934280550 58057179728382882 342769814434031658 114498945813292962) (.w4 197811640456907878 107178991432045426 136730646798863074 119980480581929374)) (.seq (.w4 112107869958379978 24569586239474858 320117856200491110 88182887701221178) (.seq (.w4 99996642200454686 136771835815200302 287183248400650457 12596604378614834) (.w4 287887321264129550 151822229886015226 22735433031688185 107455320894803366))))) (.seq (.seq (.seq (.w4 63123317214094066 119983341058459278 54544811321794194 72974425801559638) (.w4 137017662563354158 24562091521543994 12606444144099430 356989768248403834)) (.seq (.w4 318463933315222642 172622846769433553 113084223428823890 212869877327401334) (.w4 320111645764559410 140357872612871754 110553833823110658 132226583453697678))) (.seq (.seq (.w4 108723130842420986 342770080955564730 122934872717041219 194579948009491950) (.w4 100002302731685458 307020529560390562 287181964009085686 114071919864517018)) (.seq (.w4 137293631234441914 17240469025129398 40462158898856818 14284998950192298) (.seq (.w4 129270374503219210 4573983432184618 109151639687729858 19636807384901674) (.w4 342073316685842890 342769574163325238 270043429730028259 0))))))))
def a13 : List (Nat × Nat) := [(650,39216891387003072176678229697898283148),(1979,34231677764613379968534850109855719453),(2313,1569466268877343771634378178009663177164809752682365935645),(1245,309512515687970694004348370973),(2513,1459110867190692125393491870922862078280716865521687314477),(2096,24909090751860692364963735799699182330324494882929848888025135),(1727,12698222874467543914021031740607707419232566476816),(431,4471642455815627760284126654510830049144430652),(466,21104029957138779870231259354220585005),(626,8892258497764607229968),(2066,344405803063988873479047807539674729947165),(1221,2819564449237175415894726743924753),(2103,21270224108086299797146413973268439072),(1650,675162257695084369279454870448322791612445),(1956,1550071948599810442598302930977837862126592017),(1078,15712692673255806140557485411171801614988234457119),(2262,4888640133290181732006912087302190),(1226,792320012116377257125983133728),(696,5132046387553233687206221156024366),(1918,11068816628484709654533)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 63130614286323373 119982421926156590 151795596917412514 98027601322778258) (.w4 17241289401500510 4573974814720014 138139000932991110 112106538724559994)) (.seq (.w4 3589555761777682 12606444144102430 355583725055053386 58057874629036490) (.w4 307873110850603422 55100425431622398 99856291065562662 12600586127352002))) (.seq (.seq (.w4 186551481537989738 24559290879385070 128714872101080178 3599657484485350) (.w4 233241784552466338 234539550506553754 4151886903050246 186552121502274242)) (.seq (.w4 318419364133805550 112107869987733862 24569586239474858 88172635704197222) (.w4 287149379385370106 86625695868459394 86347158589213094 312932582155161442)))) (.seq (.seq (.seq (.w4 342776591914306250 361776565158481010 88034754349574050 354562468783399770) (.w4 109986804603361702 108730170406805038 19636210395583362 231055877052637154)) (.seq (.w4 8665450854948501 209628491267909174 109152382879859030 140356859008451118) (.w4 353744482337628146 108725063431298606 89834484095451834 90004774395781798))) (.seq (.seq (.w4 91977950908319590 12318243340355214 145038762913366342 112803731938419250) (.w4 111397134512492386 58063343218131642 129133043031542302 88175491837797054)) (.seq (.w4 114078585883787366 318429461907704946 493505781409034 201187952859748090) (.seq (.w4 114078194980556378 113233748318161950 122944021087032919 352905726886480998) (.w4 168818562329813554 201187751014761990 342063064618437726 91136652790801290)))))) (.seq (.seq (.seq (.seq (.w4 312933746185801042 3591496855521734 112100890877175850 94514941126583822) (.w4 307020529606003482 196654826460088726 12318243340355330 55108096264831302)) (.seq (.w4 58056995018318382 114071155448679762 24562091521543274 88182475703779430) (.w4 129136363011509394 86388094203404990 222865275439879541 108719943852562954))) (.seq (.seq (.w4 354700813677691622 261425242637272250 109993504712753638 86342889370620010) (.w4 113225996175347286 114071155572679514 3589555757328426 355583703329866286)) (.seq (.w4 319273719300006747 55384146677926886 232294231862612778 112101590944915426) (.w4 19632989170116514 86486143809693178 114774112881934694 232333449412544486)))) (.seq (.seq (.seq (.w4 216103777055868365 74691670509018 114641655787228802 96054987242017146) (.w4 56233115690798682 310546676263227406 58056999328090526 97744356985081170)) (.seq (.w4 137152863872164150 24569586008788082 342065156262920294 96901229049096058) (.w4 114782462263757210 52847447858586890 26107244567533758 104648344032215738))) (.seq (.seq (.w4 59041302735822370 119982421942535794 54544179982573790 299147970435550226) (.w4 333618600865107058 129271796392298127 112806364983403066 70383977825118)) (.seq (.w4 112384040563835010 12597807066847690 139966763044245302 299139702685764290) (.seq (.w4 88172635708397758 356991078462455910 361775431500106866 295904229707982090) (.w4 100140188466349682 94647651040692646 216105856060295802 96901241967017986))))))) (.seq (.seq (.seq (.seq (.seq (.w4 222866941854681498 3591496768359582 112107848724195370 108160262428894042) (.w4 342777047128936010 58057874606892298 294637292695003910 355576745485470722)) (.seq (.w4 318421524571039786 342777047128936010 96062568125205019 55383150259538554) (.w4 86626589190850110 119980480581798442 88034075782879046 97744356823731786))) (.seq (.seq (.w4 96900400197607734 19642597119429790 356980748838701514 112107870186448938) (.w4 361811079740591274 339117507304564445 127863712685425414 112804518002627050)) (.seq (.w4 110551953831693334 96479016741835990 186695981645758942 158410894698023618) (.w4 152492120313498702 307725496928897474 55522637897469754 112242328401026574)))) (.seq (.seq (.seq (.w4 350060213480794154 37235414715006978 356984451109421830 112804522257617134) (.w4 87754005427194254 110551953831693334 96479016741835990 186695981645758942)) (.seq (.w4 307725496938990018 158410894698024762 55664728325033038 333629256611857962) (.w4 116188183396132771 137158073454108174 245098039309739274 112242878111878706))) (.seq (.seq (.w4 113653817587599758 109011004328479878 339107178024468506 271840409663769966) (.w4 154881608112209950 355583724746113370 87055682213972674 97604074628780270)) (.seq (.w4 110559895039445438 96479016741835990 307730779710228014 361775117753323322) (.seq (.w4 342065886495313718 155025995249067274 315333236874349886 308147357445718118) (.w4 137158073438506806 270710253267913398 357026005142282842 360639816334511505)))))) (.seq (.seq (.seq (.seq (.w4 349662661477737402 90708736800654030 87893218206485526 112811948169438862) (.w4 336302667447471274 187676814521736722 307725462594855514 55664431932706618)) (.seq (.w4 308147357378610730 31922406832154666 120691456547431841 52857270233435446) (.w4 315325918327939442 315749552426778654 87893986820557938 307725475479751814))) (.seq (.seq (.w4 90708813888425786 55522637899834710 137017348824964622 54117246427440394) (.w4 304770662514368854 112248607460100358 300309054713957446 11611223229533393)) (.seq (.w4 310969116383710266 347280015370821974 356984017222835730 114071155572680186) (.seq (.w4 86064416627435386 114773605828725442 110553478540757522 96479016741835990) (.w4 307730779710228014 357026004933093418 112246060582636785 87754005427194254))))) (.seq (.seq (.seq (.w4 333626477567608366 234405466108896599 211417648399466 26247745819449858) (.w4 131808003530785114 71736899077366 122240892041373406 161358981623782438)) (.seq (.w4 112100761708335930 58338315400842358 24561348446587926 270854998012012026) (.w4 110559560259931230 96479016741835990 87754005427193842 96900443113593862))) (.seq (.seq (.w4 342770338621622998 99997466694985594 361773975238673966 42996609654564106) (.w4 132091829011546114 112804517980081802 307725986602623542 350059015184912186)) (.seq (.w4 120685847586735582 112241568198496746 137017348824960134 87055682213972414) (.seq (.w4 317717064056774162 110559560259928762 96479016741835990 186695981645761726) (.w4 307725496938990018 158410894698024762 150310058 0))))))))
def a14 : List (Nat × Nat) := [(2044,97919273170200716942786176875171104400537484005336744386736947217),(1666,5731480733789147829531773455362910803590365212),(1583,2819517401772620795945244219007021),(2570,1085480773652906156),(25,40047192339424414278275418502577111056),(2536,42041723982071546960733006961477894160),(2389,323986035911869161562213102916326683844624),(1664,42041723982071546960751040054436274192),(2257,39216424842040102769519649201058037765),(1146,3359601399954514019998104373809433092159782583627872960528)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 55522637908873705 333625365456297486 37225068143481323 112102333764150694) (.w4 137017348849863798 317717536690736150 110559560259928762 96479016741835990)) (.seq (.w4 186695981645761726 307725496938990018 158410894698024762 55522637908872362) (.w4 158445409072913934 158403567458258229 270854997999163906 97611711331241054))) (.seq (.seq (.w4 110559757827115458 96479016741835990 307726699726571506 55522637897469754) (.w4 234302915296435726 117167410277847849 115484929796407626 234260931723069430)) (.seq (.w4 111401987800896702 309417095591045026 112241628138776058 96479016581276214) (.w4 55522637882395070 307725497161948686 355584304625028922 300661355068073486)))) (.seq (.seq (.seq (.w4 131101293540738526 12180216146237798 259875579852688702 3592317382497482) (.w4 19070443094608646 114071155572018254 86064416650103914 96901229046342198)) (.seq (.w4 99996663439754782 336300489846359598 87894747210123990 356991099937302570) (.w4 115058610126431498 114075665037988134 50145662037592514 192324613321985762))) (.seq (.seq (.w4 39762143892410742 213926029099946 270295441095986278 246502482126512398) (.w4 257761807482955258 12177218095351310 103093902063897734 3593459792154054)) (.seq (.w4 112241559421127794 113649703284574606 87751501225593538 55522637915032346) (.seq (.w4 307725497161948686 355584304625028922 333618729727370766 29766633887672015) (.w4 130542247574443630 54116938124957174 287459466277489862 112098232042458670)))))) (.seq (.seq (.seq (.seq (.w4 96902148145876138 85360540218362550 16829024094193182 336292600258298574) (.w4 152499735515440654 307725496928897474 55522637897469754 112242328401026574)) (.seq (.w4 39165303498025002 38070703963577454 122230515165103018 210474011467915542) (.w4 166988755868523358 111819415673704686 308147357231549558 55664354662485814))) (.seq (.seq (.w4 16829024295126570 336292600258298574 87894747210123990 349532403884566570) (.w4 150806095517295882 31315463556239710 298014958044774926 210478095981808710)) (.seq (.w4 138700306158132062 272261200374598910 12184459397108362 112107848495334094) (.w4 112804522257353898 113649703284574606 99996663478422210 85358981103945798)))) (.seq (.seq (.seq (.w4 336300489845835294 87894747210123990 356991099937302570 119240351642091998) (.w4 308144840569330906 307725496938991414 87751501225594682 270710253267913498)) (.seq (.w4 87190504682792202 342072088463871330 86064399471938674 87752781202137654) (.w4 336300489846359598 87894747210123990 361776608017589966 333628676870311018))) (.seq (.seq (.w4 206675662489555595 116182316472011634 342062979021738634 112241559421127794) (.w4 55664431993659958 97611711250892330 361768396152185386 333629110650087290)) (.seq (.w4 110836469469970911 210481162599995750 266771716896261646 112102063314111854) (.seq (.w4 112804522257353898 113649703284574606 87751501225593538 270710253267913498) (.w4 342062978719098786 307725497161941338 342777193184694074 116857967642748794))))))) (.seq (.seq (.seq (.seq (.seq (.w4 247207595384967666 117166890529129194 300549143497215186 186830680287548862) (.w4 349525085050052154 114071155355746650 308147357231549558 96478505458405174)) (.seq (.w4 55522637915031998 307725497161948686 342777193184694074 355573777601210274) (.w4 119250504944788986 137017349038480602 137158073439161026 99996663439754782))) (.seq (.seq (.w4 333626477567608366 190349778908912859 22456990381182174 64811595676189322) (.w4 310121345679427370 186691209702213630 111255804286542778 270292481856310350)) (.seq (.w4 11611644018239062 90847713140740766 115760104006948030 112107848718556378) (.w4 143626032207170730 308147357231550454 90286055970770742 99996663469640374)))) (.seq (.seq (.seq (.w4 62981720455449558 55101804118607986 56085605043078682 307725497161948686) (.w4 355584304625028922 333618729727370766 6968118757861071 54541490351217614)) (.seq (.w4 111825557428309346 307725496938990018 270710236087521082 115063541057299722) (.w4 347979145931590914 169804897255758798 96057585768271722 267479862607289918))) (.seq (.seq (.w4 349524930339996058 336303122625268830 96478204786575346 113648479022810670) (.w4 307724212758579598 342776592059540022 114071155381178166 87893987045477482)) (.seq (.w4 349075051062306858 16856816830326470 187395532735712481 200486687630627158) (.seq (.w4 12175444192336314 25265804500339882 27236236698789370 117167517755444434) (.w4 115767216429803326 72834697518845158 112107870190765606 356991679508588410)))))) (.seq (.seq (.seq (.seq (.w4 88878827100080151 306177384739315146 86206094759371298 58060225037765451) (.w4 115760103963952790 101683348653149414 356991679531132430 97886497732397770)) (.seq (.w4 342769664075567226 19073307768065194 25271150624613882 97603623670554603) (.w4 287459839745532394 348399176455096342 116604554667166486 342073046115223078))) (.seq (.seq (.w4 112248998302656014 361776608082201026 16856417434930366 110554440463093377) (.w4 314059409922794198 25265830183767114 156715078092924410 306177118240705206)) (.seq (.w4 86204677426319158 342777193389165270 267764076624586618 191055042470551730) (.seq (.w4 119698004804181410 161219863419489418 156714738897716870 55664620925684158) (.w4 306177874194008542 342065568577167906 114071155381052942 87894944596567930))))) (.seq (.seq (.seq (.w4 97190276255254930 329686497969474379 58762821598127810 97181866481354350) (.w4 115440439230270598 59325977471427738 112238660319775462 87612528997763522)) (.seq (.w4 130640088211064358 110549651762521666 113086366745562478 113648500501974494) (.w4 349106832685998206 57915269757216438 355576685590423034 97181866458680438))) (.seq (.seq (.w4 87610944159026310 361776294520883990 305472889764611779 115760103953204850) (.w4 112107869883532994 97190130230830970 72836758029437770 58055981434211534)) (.seq (.w4 222866039926367014 16818711850844570 90707001383914262 111819355758995070) (.seq (.w4 356991679508581494 355576367466482378 352158396556794 122375234264308242) (.w4 110833037778030666 69182618 0 0))))))))
def a15 : List (Nat × Nat) := [(1779,103273543139239308481916468661723526122069888497442822),(2536,72846045696474315972755472),(2042,1761933115860398899478544886059591559941447709),(722,626470505924098893414928957456),(528,626470505924161946560371195920),(527,446539532270972438913111709555383350292303257069762527619732366599236466640150557)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 266776153436398293 112241559607381358 342065568584370626 88595930685705374) (.w4 58767717590043698 86204677442702474 306177118240704938 124341942610366262)) (.seq (.w4 74390803141698478 39169791759296014 71371655945326 191054952276231142) (.w4 112942206025147102 58762821389198262 114071155572679598 86205029584414586))) (.seq (.seq (.w4 113648625051314082 55664354637718050 137010215089277406 306008069686759410) (.w4 210621466235836994 35114005522744422 322221930704864770 12175603137717174)) (.seq (.w4 342775737217518810 355576745505132342 108722392095329398 113648625293265298) (.w4 314101929919717922 86211519330192701 306177118240704938 167658604419682102)))) (.seq (.seq (.seq (.w4 86205132613159458 314060775581194819 55664333302081038 143626788302424542) (.w4 361776608071197218 314056287440511711 101685105513270430 112248998517483002)) (.seq (.w4 270113529046050858 87893557286479498 94929117430089326 74419132547408390) (.w4 130679424551821825 35967600417510666 74383570200626702 95210609613675330))) (.seq (.seq (.w4 112101595239883270 143766769695526058 112804200110950850 58768340329892914) (.w4 355573636181338018 74390455179315267 57924328012326806 189549252988438150)) (.seq (.w4 73959412241729205 74382668256970286 143767530119832070 342063236496558530) (.seq (.w4 356982432416081786 314167042804885546 57916897468556150 300689722171106167) (.w4 109845981226803550 319407537426735459 216102415547702382 112107870044359838)))))) (.seq (.seq (.seq (.seq (.w4 356991679531257002 342063236499311434 113092159510783866 257764032403810006) (.w4 262974420395429122 117023593411315214 25268162441841882 112107870186441778)) (.seq (.w4 361769139384945834 189541654953535394 336584567729231681 197535448165453078) (.w4 27236077799540422 55099501983498570 121395771300054574 94931333689970226))) (.seq (.seq (.w4 113086826187786898 314205795343607434 98175185007092598 112101595239884282) (.w4 87894948891535226 58759668872448842 263501508502693794 3448302653085290)) (.seq (.w4 346847542522478878 219765962622834530 114071155493510298 108730750049782902) (.seq (.w4 133781833967406214 342769960422936286 277048048804595039 318562077396238666) (.w4 90425848561731358 137151313338500662 90463408004204142 203303116768746081))))) (.seq (.seq (.seq (.w4 17100607746938722 48349922433105922 87757316676323850 110552769672840750) (.w4 317294332081414662 124772757872256742 342073346922581446 114071155381184014)) (.seq (.w4 87894948891535226 112804200110951442 356982432416077066 209498533190674474) (.w4 118721080121688550 342063271076236686 361776565156652558 346042381954787234))) (.seq (.seq (.w4 342776592136867453 295198533562441927 101686260679380082 342073316705373318) (.w4 356983635276277566 240986774540978626 209495566111677234 70431037129638)) (.seq (.w4 114078194979772414 189506470587993206 342073317014569658 139410169617648782) (.seq (.w4 314200675738389666 240873935852080242 61016966208095878 319413082202375726) (.w4 87892328984678390 236335685732214826 129552815986509306 238060822433832882))))))) (.seq (.seq (.seq (.seq (.seq (.w4 113085477490722502 319413318660203014 137159142886549310 87894948891528306) (.w4 57916579673352234 355584145652262818 110559026346698234 345303238704604558)) (.seq (.w4 272120587560750446 90856371777506006 73961344850529598 57915269939137630) (.w4 114071155572680186 356983269962615926 189506470581446698 350375775486846218))) (.seq (.seq (.w4 92538422935882982 59322623124906722 115760155544987454 342068248953162994) (.w4 112241628138776078 112804200363141162 360646821305554187 111816761329917966)) (.seq (.w4 360675369820815902 140808421993813345 110549303867674522 317301762204176002) (.w4 127861672551848798 342766524739948158 101686260679380082 189503610141609094)))) (.seq (.seq (.seq (.w4 55664354785298030 137153069996771986 356982432442419650 355583703271286826) (.w4 350510088772423587 129552816138946042 114071155572674082 19073372183137398)) (.seq (.w4 57924328011666698 95210609613675330 87894747057431046 361776608056641938) (.w4 209769228757275287 122091122196161866 113085396161209798 120551342049266758))) (.seq (.seq (.w4 112107870136765998 112804200135199914 57923915393993802 95210609613675330) (.w4 87894747057431046 361776608056641938 54119347471323042 288979632453915286)) (.seq (.w4 127722949435656774 285636415732352235 57633794684292114 143772696734926382) (.seq (.w4 350508064723144506 54123947682758986 101686260679380082 342068248638852230) (.w4 301392705064478586 361776608157831074 206537307843700238 87189646551353206)))))) (.seq (.seq (.seq (.seq (.w4 261993217778453862 140817054874930986 87751862180188822 95210609593223686) (.w4 137159143113695750 112248998304484466 101685466086051830 58759668943883338)) (.seq (.w4 119667159748388770 268465935488846358 87187877024046190 216103188729757698) (.w4 113648479257175782 112107870186443414 87893987045477546 189506470581438866))) (.seq (.seq (.w4 361776608056641134 110135327909979402 87754950125225654 55663358419076806) (.w4 94929388087742330 306466204144700050 111394162474945694 342767920323170966)) (.seq (.w4 112241559419293498 356983269962616822 189503610141616170 115304297603606010) (.seq (.w4 342776592143294486 112248998304484466 347102651782334914 117166946301452170) (.w4 92537581119938582 243097647887746706 289007977857490418 117024885948484818))))) (.seq (.seq (.seq (.w4 189503610194431218 114071155572680186 361768396128987002 200732627108702114) (.w4 71371655945326 11621651294658774 262413854077689674 230318564098640946)) (.seq (.w4 124772758060731530 57915269757210062 112101595239883694 143766769922542762) (.w4 101693729601555474 55952534067547294 55664466306861538 137013728372525534))) (.seq (.seq (.w4 210166063455080434 12180980632590698 110833020602621310 345727354891209010) (.w4 112108247933193410 87893986818460842 55101705356774418 116602673470179798)) (.seq (.w4 101686406625691622 157136904330749434 306177118240705206 96900391533874998) (.seq (.w4 59330667594850850 356991099905445082 353570283959167018 11618056290110526) (.w4 237778187994473270 6759 0 0))))))))
def a16 : List (Nat × Nat) := [(1680,1138981309593029581456142475403),(722,76473450430187853200064528),(2269,596758131592529354821823766667),(2136,47136237867975431669614636165283586490492260941853),(2403,38884117843108382756073749667506126987),(2562,155659791061867817734823982495071599153704953668935696),(314,188588793867049577674380150453854563869797303879712796),(2141,318540687253349417698305684759086719516700),(1346,72846045759527461414338576),(2283,596754806345517596449282834448),(588,596754806345517596443444363280),(1689,647491147907310260414831110511302795386562852069748615565693026578716221594266995608949842873584441283485687680289681907025220550664)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 176558389851262161 82827411654251074 157134181289888910 117024885922531302) (.w4 342072273114041562 355576745505138190 175714072155720822 113648625293265298)) (.seq (.w4 72981770159196866 55664835674704566 137013728372525534 262520409123262450) (.w4 92824695188556870 127727519190814074 230325706792439330 57915269757215670))) (.seq (.seq (.w4 143766825530363706 101685466105448898 87048853166688962 306177118240705062) (.w4 19076730886623030 189512410532357038 355584158851206262 91454364597429774)) (.seq (.w4 117034060253308665 19076730837994738 113648479022818222 356983742503658018) (.w4 114071155572680186 361768396128987002 339108591275124643 184862382595443910)))) (.seq (.seq (.seq (.w4 96901186288289762 206676323913894818 109144578948141882 110559895018997370) (.w4 19635824113816790 112804565434050466 321806706146872490 113085254228189750)) (.seq (.w4 55522637897470682 137159722902298126 80944199607562 121389986000078338) (.w4 321801449107821702 108863125259494926 87055682273875698 90284879145535938))) (.seq (.seq (.w4 309417095591044750 270710253267913398 113656373414265390 308148173298016810) (.w4 112100890673621034 326551800180450810 298997930055114886 186692180388285994)) (.seq (.w4 109708576767807730 89866798404405238 347275394090606198 173180853220349682) (.seq (.w4 309420913798485206 112241628138776078 342063064697211330 137017348824960134) (.w4 307725496938990750 90284879380811578 106611699084495542 12604266629105198)))))) (.seq (.seq (.seq (.seq (.w4 184904056879261562 124906185491553177 342066273210010990 27243648832742926) (.w4 155026241219268146 96056709822748190 321801449088683894 112241628138776078)) (.seq (.w4 355583703266036162 137017348824960134 307725496938990750 87752768526552890) (.w4 333626477567608366 271836071534432567 161784187781321022 71709240165600410))) (.seq (.seq (.w4 173040635365100614 102671276962941610 111679099265294998 165586711162330010) (.w4 127722975115413006 112107870123401766 19636210454563958 86064416876733946)) (.seq (.w4 96901229046342198 96479733999798998 55522637915032346 155026743718911502) (.w4 37762219286800426 37939261053535686 246508133978020602 1765826738200050)))) (.seq (.seq (.seq (.w4 124061760465472830 109992048834977958 184863421995491878 112241568224051558) (.w4 355583703580213806 137017348824960134 137159722902293662 55522637897468422)) (.seq (.w4 124312029413842446 137017348986311870 55664354684379690 155067709267576362) (.w4 341086548070700913 341112871851197166 151934178228240681 122238903174627534))) (.seq (.seq (.w4 321801449107826142 206675679666447886 90284879145538362 312792390255975998) (.w4 24559076199434666 309417095591044750 270710253267913398 113656373414265390)) (.seq (.w4 308148173298016810 112100890673621034 16368793911895546 70890622756762) (.seq (.w4 144188299258830674 187676762981997906 114780864530680338 19635561938881650) (.w4 308147357231556514 361775104869207862 87049080831938362 270710253267913150))))))) (.seq (.seq (.seq (.seq (.seq (.w4 333628655395472058 9781257597523159 275072222008647174 341081286725142030) (.w4 110556802881887806 139262388369427478 169803230793109350 114071155572679610)) (.seq (.w4 86064416563857858 96901229046342198 361769899549592278 55664354637712054) (.w4 356981023864981034 187683879970996922 80716711830794 172623563959373198))) (.seq (.seq (.w4 339152623275673090 33432345452026041 70383777284106 29907641869468506) (.w4 115060702939256570 71989413757654622 122092904544012970 114071155572674174)) (.seq (.w4 86064416563857858 361768692467436702 109011623980368570 271834680211838267) (.w4 19639195402829826 113649703284575366 55664354684379690 206999842470692394)))) (.seq (.seq (.seq (.w4 155310941754038349 47534608559310150 6969248094817589 78664736246830) (.w4 114352930983576902 347275076279277150 96056709566367734 54542092600937318)) (.seq (.w4 342774526243968314 87893986820557938 86064416563858462 96901229046342198) (.w4 90287284512164566 106611699085150902 12604266629105198 144195996069200570))) (.seq (.seq (.w4 270824462075897898 124907654183455814 186832823331004638 111399449689793958) (.w4 71569743746897030 97603146923837886 55523565634521794 342774414545986090)) (.seq (.w4 361769134886555446 355583703580213806 239189169473824010 75648919181272990) (.seq (.w4 79307999308483578 25125036995578766 102531785202142306 358391654193111366) (.w4 112241568224051974 342063064932487154 62983223716942134 62279235603991026)))))) (.seq (.seq (.seq (.seq (.w4 97182738344249718 55663783389891090 12599417660967570 333629067431585698) (.w4 25273320856389535 342063064914791734 211237386357451 229618050532449134)) (.seq (.w4 25271143232248290 342769118628220262 19636210478943346 12599447768475130) (.w4 68648212823615354 348406207397170629 135886196321617822 342776806609850130))) (.seq (.seq (.w4 87754554976307650 143772696734926382 120510622396655658 70862156729100234) (.w4 342066273055083918 112248998302656014 321068333619816490 120967575761520242)) (.seq (.w4 358393260733432582 355576685590423034 245518307330034806 55664354636925378) (.seq (.w4 361770101411875474 285630414811664186 127863991818982166 112107870186442206) (.w4 182151657998715922 216105885957423106 346990049498568434 294076228555574590))))) (.seq (.seq (.seq (.w4 109996902123245018 245518711002310602 112241628138776078 355583703266036162) (.w4 90284857674107282 306458786490943934 70900695541551094 165581295303464477)) (.seq (.w4 124767569553330966 109002995115036674 95351355736786910 137159143113695750) (.w4 143626032434187378 155024974423330806 102214748887787562 280598324754712554))) (.seq (.seq (.w4 124767462132749789 214559185515285618 25404781121709786 30892791386276398) (.w4 59323013110007202 49900001965182426 224551234663943190 4162353859993570)) (.seq (.w4 216110958207112886 342770299786169046 87893986820557938 108730148690791454) (.seq (.w4 112812137274608018 135928123894858086 156570457988732925 54118832074589010) (.w4 122200103501103662 98174952197039258 261332758 0))))))))
def a17 : List (Nat × Nat) := [(2536,8892339562557899898896),(1358,1718900667203744855039309119225392853512746919339079193519747777167377),(1470,2687542001562698508524195199663534550074777617),(337,47134855216330598924814870453963816132680247230468),(1101,72846045696474315972755502),(690,149673480567256996009157633146276641192782819852795921),(965,4888615377813905112320100583030830),(1112,2832383858312859230430599332761981719026999308),(1989,345760118696533004567980542141715609772061),(1993,856077460083621055993101648591111400638605366004572327092578398199837)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 156574138991054301 108862219043281730 112248998517483002 87753266486118850) (.w4 143772696734926382 122063149994944554 98165624675968650 359517721492786818)) (.seq (.w4 172615335049888610 114071155572672002 355574014138452418 347132744162190842) (.w4 130537832374405862 112107870186439522 30515890896316282 347132822658289005))) (.seq (.seq (.w4 349100269816981310 87893982738587430 12606444144109610 245520359406937978) (.w4 108863567602847522 55384189626552482 342769655758132954 19636210454564010)) (.seq (.w4 96900391731275258 70495782636246 346745429457573886 149854048544034429) (.w4 270428250063701041 160095745646067722 186556107248966118 346711374606831834)))) (.seq (.seq (.seq (.w4 30893427033183018 774182903415634 113652117030109186 12600152021606182) (.w4 361769139158197774 355583703580213806 9609481549975862 275494464532185386)) (.seq (.w4 113085395977568582 120123404177711842 287185631930421146 135890757464034946) (.w4 112241628138776078 19636210709629378 155033194976847778 124062267400163095))) (.seq (.seq (.w4 342069683286117706 86212562956920334 361768692467436702 359239944603996519) (.w4 313918290046026450 321666080325701866 19636304968222358 331789013250935186)) (.seq (.w4 54119278988953578 111818638231538370 87050919100877250 306177118240705206) (.seq (.w4 113648500540510006 356991679553282594 112108260854277626 27236394589333006) (.w4 119285967164350382 71293663379262938 114913810831449926 111819355758994938)))))) (.seq (.seq (.seq (.seq (.w4 108722392066107258 55101705341176990 96478204850801110 137017288698037806) (.w4 361769860894625778 187296594181296438 152387413495975549 321666080515624293)) (.seq (.w4 281694661359011478 157143531426483050 342776591862663142 86212606133341298) (.w4 307444000503042358 55664620927781238 137012091989985758 124872063110680562))) (.seq (.seq (.w4 187253953529062230 97604405403788814 187297452968845858 44685662267966925) (.w4 44826498707689402 29917687769534082 54118832074596574 216068881509059778)) (.seq (.w4 205838672040366670 345730404282076214 24562503556735706 97601832748385794) (.seq (.w4 155026490500648094 361769139386253870 342769573937096570 352158619641338) (.w4 287183437392058898 123497947199245954 24559291185171854 346288577057760762))))) (.seq (.seq (.seq (.w4 137017284590768050 52853430816705650 131663951514112462 141660448167136286) (.w4 112951174142430850 58060598704147502 151794497370131818 110272935541409294)) (.seq (.w4 317154968765271194 114633894851710094 157138424717583302 112107869923117030) (.w4 19635561937177770 155024974254509074 307444021962280094 96477775291024950))) (.seq (.seq (.w4 88877422649084350 143626788143833598 24569585914292266 313925407025730762) (.w4 120965677572854339 148410952204488922 12601719954149954 111819415673710094)) (.seq (.w4 356981238462876098 155024974422025722 100003367923419842 306177118240704582) (.seq (.w4 361770096959098646 234820514362987723 11478512723895874 321660067374371770) (.w4 266628982084144470 285489789996437122 88877422609634506 135891427648277662))))))) (.seq (.seq (.seq (.seq (.seq (.w4 342770883897133458 112241628138770230 109152962514849778 355583703580213806) (.w4 296896419825488183 347278018504097794 96056688125873222 138701044897878686)) (.seq (.w4 342774526086286478 143626032209267826 137017348824960134 87752480516672670) (.w4 96903466703849458 110698296012768814 307725496930603318 342063064932486970))) (.seq (.seq (.w4 355573648830958698 173146546303739810 308154173530904306 87048891823623990) (.w4 333626477567608366 288160778466395771 342066363252024038 112248998302393870)) (.seq (.w4 312827720764821490 312789843379693417 342770402845722234 86064416679332982) (.w4 55946619934941750 96903466703849010 110698296012768814 307725496930603318)))) (.seq (.seq (.seq (.w4 342063064932486970 355573648830958698 40008882319599522 228773612936824082) (.w4 255794063748833022 115063335666787854 156435595134206310 44970710780022974)) (.seq (.w4 211671049897066 347277558643499286 96061644519705738 107174924090283762) (.w4 139263251868093286 112241628138776078 137017348824960134 115055841014647966))) (.seq (.seq (.w4 55522637905990850 87895292487474702 361769899549592278 355576676999823918) (.w4 139305110652128286 127299882451144021 342770403001048958 356985022558571634)) (.seq (.w4 137158073492638794 361769895255017870 333626477567870518 309420029071363959) (.seq (.w4 272401933549240362 267478707261087250 111394471529349530 96477732365602678) (.w4 96900739344307394 55524381652618398 342774414545986090 114071155381178166)))))) (.seq (.seq (.seq (.seq (.w4 361768396128980074 342073359650458654 333622947155879802 252139974518935415) (.w4 114071155572673226 342063064932486262 355573648859009334 236654073563424674)) (.seq (.w4 130537746358937238 97182587985405634 19643919943542286 139263062734218746) (.w4 356991490459896966 288731712765601431 342073071893022222 361769139158197774))) (.seq (.seq (.w4 355573648859009334 358537514715948962 119672991995331278 348441490786551410) (.w4 358539383817965181 114071155572680186 112805828155746170 361776320294226998)) (.seq (.w4 288867681919930230 110551343924317490 176278242111327418 288726859451139698) (.seq (.w4 113935752165266198 347554051489605222 87893986818729486 108724440979538478) (.w4 12599447753787794 95351355942709114 95210609616029286 137159722749600262))))) (.seq (.seq (.seq (.w4 97188038363752087 139262375528834574 288445112795899946 54541023255006586) (.w4 135751961275597522 92401653999012890 55945829857037022 306458786527905326)) (.seq (.w4 112241568032564750 19635561966538738 139262375539451386 355573648834373674) (.w4 236654073796601762 236688589138625278 103096221161301861 112101113995134954))) (.seq (.seq (.w4 58056986504107487 86908339294506314 268459432706509182 97612110651135454) (.w4 342766537612659870 19636304968223858 155033194976847778 112812137259927954)) (.seq (.w4 26951579389961879 273949187121548342 347559940098821666 112241628138776078) (.seq (.w4 356981238698150338 155025721746335226 101968035447541622 263815409157871174) (.w4 112804522257358614 38496858345409630 168568328982036598 0))))))))
def a18 : List (Nat × Nat) := [(1113,5464308735236861205755251411087896578871377937),(1082,2810217883044815202768473041521080035162259514),(384,11952656165132106349675933488936199056436847725038777204580384),(1101,8892339562557899898926),(414,626460531658897758824078377098),(2222,27721238467527905740213418651721260909230549216564793942859808),(989,8892339562557899899018),(2547,15712692671897169401340999117446760320848089030673),(2475,2821372338700196849064177144687244715198201884),(1681,189211951405183264810339325595089669160977),(2469,72846045759527461414338618),(1874,1718880086645976445051205410440344389647951355058926372672676512923677),(1197,385384647167561327767164969021839026123782218051624967)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 252139961541398145 286788201398733854 119001966881607053 168928222495579466) (.w4 146718838088859770 245520231637786590 286760683495297154 12601698325041962)) (.seq (.w4 86205029581523394 24562112683777518 87752579289253478 55663860888046550) (.w4 137153069996771986 356981238568783006 355577514536799350 14428970651952654))) (.seq (.seq (.w4 83989827401098902 277610049468306361 211741322963779586 285494651757071702) (.w4 55663860888045906 113649604498754194 111394518763116734 112101595239884438)) (.seq (.w4 87894948891528362 342073359650465834 139264475737171834 25414152708466327) (.w4 268041583998343746 115055553402568770 306177118240707778 110693013285048118)))) (.seq (.seq (.seq (.w4 109145334661319106 19639681031668070 113648947227731874 139270785264722466) (.w4 342769573937096570 288726682345514490 121395797024902546 97604405339688050)) (.seq (.w4 19642262087473342 342770402864075062 88877422645814778 143626788340965886) (.w4 356991490459904042 268319699289347266 155589190282349898 86211424740252226))) (.seq (.seq (.w4 58058961194027734 252140021633060198 349386520761279358 87894042653294950) (.w4 307444511705860498 112242878202315310 342072926171631478 55664333171656294)) (.seq (.w4 137018551620798942 354412565861044210 71292821677736262 283660292833217878) (.seq (.w4 55943536284737458 306177874186016958 108722340745650722 19637610635136886) (.w4 137018405625341858 112248998304484466 333629256441597938 123921263386077091)))))) (.seq (.seq (.seq (.seq (.w4 111253648232617442 78884193326798338 304776993326434486 310124472422828538) (.w4 10910962943200246 186691424615072462 196266483012668014 59887587419950446)) (.seq (.w4 308435828659783330 111826395209728102 143767727473633146 90568016278391234) (.w4 90285982941383838 85359608210459318 54959670776367602 56085605020928822))) (.seq (.seq (.w4 86063931295338742 55664354714782834 308147529177302570 361775105095831350) (.w4 162727831816965946 122234487948911678 111826395182473214 55946619912391798)) (.seq (.w4 94511212780258866 87892389160356366 107738058562669338 110698407685857938) (.w4 152773341862630106 270710253267913130 86065159861504706 361769134886429238)))) (.seq (.seq (.seq (.w4 355583703271286690 346435997650494730 122092917459979334 25271924734758266) (.w4 96478526933247502 108862124478892410 196269279064949278 169803157948008098)) (.seq (.w4 96900417312197054 112100035975258666 55522637903759918 361775117732617742) (.w4 312834433794248502 197106501074487421 78886757415062850 232991816203700406))) (.seq (.seq (.w4 25405859087720918 120404067599713022 312792720850226530 115056184816771650) (.w4 263962662113055930 315324165929506250 112241559634124406 113225991722831858)) (.seq (.w4 97604916444859526 99996929760627326 100841144232773746 77197594053117470) (.seq (.w4 87050798787003966 169803200722307778 270710253267913150 356984820650936878) (.w4 110694220374024746 333629067699749406 58903898172328759 86071434525477686))))))) (.seq (.seq (.seq (.seq (.seq (.w4 87755005951674894 91698735084799534 307733412601078326 3634171672864810) (.w4 309417756979825321 113648148301286570 99996929767443138 55522637897470682)) (.seq (.w4 137017348830207502 309456733868991018 248648732843514777 166706688202443709) (.w4 127726857861270518 275493648516194906 342767967626133830 97604903580142762))) (.seq (.seq (.w4 87755005966879514 145603783257031214 112097519098338874 137158073438505410) (.w4 55664431951448462 356983403276863018 137018985414331526 215686644484646154)) (.seq (.w4 27092742071721274 127863905972456634 115056197513713394 124064625283769574) (.w4 19641188375398042 342776591810759710 355576676787489906 112804552299842678)))) (.seq (.seq (.seq (.w4 96901229003082126 74523551742495446 55522637897470682 137017348830207502) (.w4 137159722902300578 59889450254312714 209356989278259874 97604130487734634)) (.seq (.w4 74523551709595166 86063931295338742 55664354714782834 308147529177302570) (.w4 333622401878527798 117032634104451435 198089627882923083 26258410038305226))) (.seq (.seq (.w4 24569152218402050 10915050902889978 315326034300833086 115056184859632190) (.w4 308148173274811506 307725475479752502 156861905836904250 356988900914039914)) (.seq (.w4 308471571642001450 177973422490193153 311391650923480874 90568016277479998) (.seq (.w4 87050798818856094 169803200722307778 91692168079935934 137158073475867190) (.w4 111820721543774310 361776608254044026 115730813605455374 342775565484230282)))))) (.seq (.seq (.seq (.seq (.w4 55522637897470682 137017348830207502 137159722902300578 65657720465761546) (.w4 58944283960216930 315325913986567425 96060978792433290 267479862607289918)) (.seq (.w4 308429583740240282 114071155572680186 113648148324486262 71567957119666882) (.w4 55664354714782746 308147529177302570 111397907765464886 361776608147996774))) (.seq (.seq (.w4 308471571653921898 7255142556438749 500894128210614 233139155094017786) (.w4 122090121444655850 87893986820564494 99996929782385810 87050798836157398)) (.seq (.w4 109004605752806082 111820721242702522 274378585102156334 87755006154837022) (.seq (.w4 91698735084799534 307733412601078326 233177015180404778 17108892848691185) (.w4 198096048849616898 24559497074509158 29766668244522495 30331800081863698))))) (.seq (.seq (.seq (.w4 206954491766048262 122230858933011178 112241628353598974 90568016278391234) (.w4 94508202096265774 87050798836157210 96906022153946670 308147357254230570)) (.seq (.w4 3589555529256758 111826975044211050 342071877886741534 233177015269795706) (.w4 166706688202443709 274374848269061110 97604405341260970 87755005966879514))) (.seq (.seq (.w4 91698735084799534 307733412601078326 308429536605579306 198091825663026442) (.w4 274413378632224218 16677416004818609 164175294681654874 348962586080647978)) (.seq (.w4 26107244575139470 115056201814580854 186833549322167526 109142521621056282) (.seq (.w4 3589555570942526 87048814602161174 96899459480226310 86063738026134686) (.w4 80186502 0 0 0))))))))
def a19 : List (Nat × Nat) := [(2037,189218431777060687301759587268165313486865),(2261,5464010645391014195401362949642882479032844316),(2536,1085490669257556140),(1766,96718751605150746771972113),(2322,64306516020451012726320540333726089232),(418,2832537678073434300285428178153088301262037020),(1407,12756615610528210381179368536663872205291871065462148807630860),(611,123714218163042667301252038326864571767493360180736142593757694025393802584109)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 308154121780135465 137018405625339406 111819415673704250 361768396128987002) (.w4 308190096678522002 86211656851459301 90292481221397006 143772696734926382)) (.seq (.w4 353325086484303674 133779106714950022 197526909595225442 323212603475044082) (.w4 27236511588223742 317441782425913518 58762593761698530 122091727673167710))) (.seq (.seq (.w4 342066363391610110 112248998304484466 112803727689714114 55108109132565006) (.w4 90285106733976202 306458786490943914 308152498330079222 138460964899334050)) (.seq (.w4 76776077386782217 266353481444295290 117593475335003658 110130724696033478) (.w4 53836781831527822 60454102266086150 124906477568464366 245520334562200318)))) (.seq (.seq (.seq (.w4 58762821566013050 143626027935663726 90567204525377986 90284960934595118) (.w4 95210609613670826 94929117446211290 95633724012168938 333622401725833734)) (.seq (.w4 59357846259141279 87751634407328985 143772696734926382 86211094059093818) (.w4 53842786180303519 288195773771353194 288873558290933601 317297359851818170))) (.seq (.seq (.w4 288163909553686302 150385657894472886 99011836069611190 161223170473397410) (.w4 112101590679619206 113225991693470890 91693237580007826 61012598208799266)) (.seq (.w4 55664354637711878 137153069996771986 138416095128125982 342777193435308598) (.seq (.w4 305438557017548282 72140587863202 350507047810174158 117167457356816382) (.w4 115477065720467730 95631705397726438 112107848521941714 112803727688804218)))))) (.seq (.seq (.seq (.seq (.w4 90292481221397006 143772696734926382 356990043281231674 183138882215684138) (.w4 113231867213187834 327146355556392739 109989802578478702 29625904980075603)) (.seq (.w4 323345292277779682 250164246363579054 19071572522377214 25413100407426306) (.w4 153759183094882082 59182066238167874 254525558148238390 66783097256479202))) (.seq (.seq (.w4 94507978733193662 55663358175807030 95211807916362390 306459323394361902) (.w4 137018405625340450 355576676785655610 113225991722830966 361775117728556962)) (.seq (.w4 58766205865723755 90567372071177446 96900391481969778 76604146870192854) (.w4 125892000586730298 79168232392163938 258608066241431730 336715263399887158)))) (.seq (.seq (.seq (.w4 124773496610555882 342776591926365582 113506912767773854 53839061125145866) (.w4 120967683135963910 229336116143492603 132086984187904002 336999551678484126)) (.seq (.w4 27093609497041246 216106955521172843 336999547400814594 57354024857836858) (.w4 27099978872851114 113648840028390906 76604391691190994 192883045043997498))) (.seq (.seq (.w4 79168232392163938 258608066241431730 71293813586329910 127863738462309818) (.w4 25263154518629670 110839098126830746 156997347811461902 113085383036443246)) (.seq (.w4 325887470539704926 57915269757211134 114071155381183994 87894948891535226) (.seq (.w4 96901228999019666 57633863522388694 88877422637025974 88595930470221746) (.w4 77197228981815230 254533091474998846 342777047360931690 333629256493502262))))))) (.seq (.seq (.seq (.seq (.seq (.w4 265924147927878119 19075627054075130 10914128478932046 135742082810449102) (.w4 27241940432914034 116182320765017546 112107848476075886 86205029561739130)) (.seq (.w4 185283882069855390 96477775290631710 254533091474736686 342777047360931690) (.w4 89203423592386358 87752544906449177 254533091474736686 137018405368957654))) (.seq (.seq (.w4 86212605935946870 120508513776902710 119242559058289818 58874294040994970) (.w4 89168037284224790 58767846700161858 112107870186440302 111396404344858490)) (.seq (.w4 55664354611891334 137153069996771986 308147361707788846 354701844793337762) (.w4 110137884539160030 117032745757778606 349102838217772194 354879307260961258)))) (.seq (.seq (.seq (.w4 115341173040547442 115766645150908826 342774294249802962 113225991693470834) (.w4 355575302314593374 103514606781277690 95210609613670038 91694659243024902)) (.seq (.w4 356990043124474402 289575398023735338 159530025417251618 108863808289708222) (.w4 349105329215046042 312088878786609902 153765689785781506 59182066238167874))) (.seq (.seq (.w4 89018271963352118 90285776788457970 55100416812845694 94930337234880046) (.w4 112803860813646482 137159143081452038 87894948891528306 361775117728556962)) (.seq (.w4 355575302314593374 272121114627778042 86204393929115270 215653322236168898) (.seq (.w4 53840123256967626 353465777589257574 261428189047098622 70890611475874) (.w4 90567372219422718 112241568224054406 308155625043994666 342073316744692410)))))) (.seq (.seq (.seq (.seq (.w4 124736578118814878 156996050754670074 93382134666697326 162069163137503514) (.w4 342064232881394150 355576745505138190 86212605884042358 96901228980937270)) (.seq (.w4 87047998504504022 306177118240704958 361770096959102214 110837788053112431) (.w4 311953664713359362 115343969118650678 117167281267085082 114071155381182874))) (.seq (.seq (.w4 113225991722830966 342063215023163794 94933090311015106 88595930686367650) (.w4 55664835675883062 137015923100813790 115475910543871986 355575302610945646)) (.seq (.w4 145738769638000491 114070545468425878 92158051811528690 302658006796538137) (.seq (.w4 85359908818979386 55100434022336582 88878427661207086 97607102742340094) (.w4 137018405395172034 143626032434187370 308147361753926082 58062049129113642))))) (.seq (.seq (.seq (.w4 90575227605817066 55663783414008366 137153069996771986 119275371616577219) (.w4 206437171756600686 32725097448151621 342767924690097898 87893986820557938)) (.seq (.w4 308155625043994666 355583703336157742 110554066865526507 354879307136437434) (.w4 62842649601708922 113930014204568238 113226734724521594 91693916181433362))) (.seq (.seq (.w4 86627396628056702 306458786490943914 90567994825838582 248579696644655506) (.w4 275497445239489374 124767475118702918 19636210691935686 11477326382081530)) (.seq (.w4 182186291637426759 182220638339802858 182188383353900433 32728688143830326) (.seq (.w4 136168212342313970 206394170331432874 112241628138776078 19636335008616434) (.w4 55945915537761786 59323507863128726 306458786490943934 192253942))))))))
def a20 : List (Nat × Nat) := [(2189,1085480223561318538),(421,1143929442382357901514152206475),(2047,2609376406328120906484144544412849712740540448),(1808,328071252348245301810767743768784718479376),(894,23203568804010719683087656233621671601279492030510),(633,343037859761207590751872594602659634749499),(2523,272254807450666089373649306240399152996398),(1933,596758131518800926423666270347),(654,13694621875739974407893871959636016377337902413863324618563819080036515979),(674,1085480223561318416),(2480,344405803064003732084102129526952183333003),(490,180358987004112693924218413606147990619215781899403281),(1681,23097162036765535255168374706364710929),(1294,1544930617479193051835820125031990908915302766065364623405),(1466,849337473416956009158456290625157618854281736400949930579820638846993)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 86204509916567273 308147627811088066 355576677018183586 287742199495694059) (.w4 120974709602059890 114071155572674010 19636335008615542 87751634423326202)) (.seq (.w4 143772696734926382 349101970618257210 356990043132595230 206402378012108842) (.w4 135748800143986695 32724908539184754 356984094596336266 355582668497554550))) (.seq (.seq (.w4 342072925944876202 312370216379911955 312091842306572290 136174341297081986) (.w4 86626030870137882 14432393761722130 111394471753486342 112107870192998122)) (.seq (.w4 87893986818460842 19636210536352914 90575425310100106 59324010371287558) (.w4 306458786490943934 86204509916565494 175756979129623094 136026422491420497)))) (.seq (.seq (.seq (.w4 112107870186440306 87893987045477546 308155625043994666 12041822483090058) (.w4 136030099083304930 19636335031166478 112811948470241930 87751634407065142)) (.seq (.w4 143772696734926382 356983269966155578 63976228726049846 211145569351701378) (.w4 350510805950470130 25404759498363962 342776591919680870 109988119046947587))) (.seq (.seq (.w4 348396478233544338 112107869994550178 19636335031291050 112811948470241930) (.w4 86204393879837506 90572577534970302 109989252746906118 95351355773880090)) (.seq (.w4 91694659243024902 136069007413420598 120654224714440673 77380389381414) (.seq (.w4 114777411188233082 109990498339332774 59182066160311106 87752982993245058) (.w4 55663383982049798 342775505269361302 112241628138770234 86205167000686582)))))) (.seq (.seq (.seq (.seq (.w4 342065362421359158 91693237580015482 120933075589080994 119000347539219170) (.w4 96902457364778362 175429646465305302 143766812742320130 112106813625142406)) (.seq (.w4 361768396130684022 356984094833050158 198057528196933498 350932605965896726) (.w4 148974907202537054 59182066202121098 175429629285962006 97611002530430978))) (.seq (.seq (.w4 90567372061740190 112101590944910470 113225991693470890 308147361522722722) (.w4 342065362421360682 125893489849902970 263251115017144847 119003259585364690)) (.seq (.w4 71147596003609786 19636305181215246 90602736794412538 112099181233899933) (.seq (.w4 112102192005416563 85360097833454738 94930766725318174 85925891047098438) (.w4 355576676764157494 88877422637024882 96902143874376190 308147361522721314))))) (.seq (.seq (.seq (.w4 156757417951045538 32725097448152513 114071155572674918 94928035149057142) (.w4 87047908552943098 137017288698037806 108729092200796146 87901455949433234)) (.seq (.w4 295625688284899370 11470906475741186 157098572601036134 229757452403155618) (.w4 156714592957825350 112241628138776078 113655960783228050 85360097840007862))) (.seq (.seq (.w4 94930766725318174 85925891047098438 355576676764157494 88877422637024882) (.w4 96902143874376190 308147361522721314 87936786145290146 87752506251743513)) (.seq (.w4 306177384559609390 308147361522721314 361769139187558306 141944474360450870) (.seq (.w4 40469589400952382 211129862652858 141234370983821618 76353945394970938) (.w4 9927067534819470 217057467107049786 10203723456515802 109004532731679350))))))) (.seq (.seq (.seq (.seq (.seq (.w4 182892822230010950 127438923211017058 342066436258336314 72983428030080526) (.w4 77196206779337222 95499738275712134 137156943824094782 166326708370082322)) (.seq (.w4 147145500170591769 55522637882394650 39023960419278350 200059944177572082) (.w4 37085322516828210 192002723774923878 322651135389011142 102536556795860602))) (.seq (.seq (.w4 128567597705532778 135605069032392150 53129821370650374 492591946859414) (.w4 224266220665242554 70890619607746 342066547854612794 104781656725195890)) (.seq (.w4 170082949093854166 199778550546631042 140952054289081870 32590106699828414) (.w4 95499738277415962 137156943824094782 46559105503790110 9922291433931553)))) (.seq (.seq (.seq (.w4 127860319582357786 277182683031998022 11049312642078746 138561720305255454) (.w4 55522637902455326 147144370846897710 56085605037974022 28403969623399950)) (.seq (.w4 339398153401734709 117449460763001170 43708286844737834 120824781107561498) (.w4 109002050280295826 32581323423027286 361769135077397110 55241154328859362))) (.seq (.seq (.w4 95499738245958790 140952780085724734 307304534391984046 270710253267913302) (.w4 333621598752282158 41879760310272807 304626312995343630 122378670202625598)) (.seq (.w4 11049540267089606 124905515218436578 28362394328173934 199787905038231034) (.seq (.w4 141239447730726414 117270378992438350 132091429560189250 19500455157370534) (.w4 120261831230817182 28362261179075942 342776591910643582 307303748577070194)))))) (.seq (.seq (.seq (.seq (.w4 28403969602555822 128145282114851445 166327567396572406 43706568641682181) (.w4 28191923769378302 28499644196257934 224266216339210534 109711209397290086)) (.seq (.w4 102531750738856986 128567597659130138 342063597181804958 55522637899834894) (.w4 32585030069067278 42436872311907594 131382463520246854 43701492206474318))) (.seq (.seq (.w4 121387730860841738 342068802785054098 55522637883713038 140952054289079822) (.w4 207703529690697646 115478684766118301 302762392948254202 207661855709004090)) (.seq (.w4 342776591962276650 56227541018676338 112805282614543930 166326708370082322) (.seq (.w4 131666429418868849 182896679129910934 53980259265872798 119278691465234714) (.w4 115338003213520230 185563243987275086 72983428030080506 170082949093853782))))) (.seq (.seq (.seq (.w4 199778550546631042 307303748369196558 56227541018676374 140952780285609530) (.w4 127403478154022830 293337185801541094 194467531556855686 227262471464491321)) (.seq (.w4 115056163231960637 82973083958185242 54959670800747938 199778559136828374) (.w4 82407478725813774 227222287746765995 186128779611021458 342770643379230102))) (.seq (.seq (.w4 170082949093854166 112802782743038338 56227541018677274 333619210683352634) (.w4 124206852985757843 293369538711427851 145040442369840298 56085605037974022)) (.seq (.w4 55241154328859362 270710253267913686 41172365300311306 243272177040818194) (.seq (.w4 128291173606818106 82970932098042850 186133680022162970 315608892171033354) (.w4 361776174528791334 170082949093854166 112802782743038338 26452510))))))))
def a21 : List (Nat × Nat) := [(192,12756615656928786981967448800789338387181427975762239155462172),(781,11196447241336421359126367589056651),(1632,2319511638013478135263929498551877269796921361),(412,1138976171067878810633792364683),(2570,132504910102700),(59,214771503162743482555342814995541984115948773901049870),(1045,579425760345682851935712002094),(373,1739073724499086033780496108664668288448060596482807061786151673389061),(330,31583865752079536212918010914044930232577773484504781668205403793319511562209290153615389),(2151,314470925711964420798610251808),(202,2832466894688532776399762199338472932739620880),(1181,694218402793138878426264760203097718390842),(1381,46588208379342641861113092553348959243425406255162),(1614,1272664624234468624505521168398),(1322,1262775918427248830668942614703),(1730,694218402793138877820399780730600124006446),(2084,7040633984895510666990806169295335065931437773371759595472855651525705768),(201,5874006759047650188368695528052152355860852329780163006050494304952370192802847768592)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 306459340624954149 270710270448306842 345124372639715130 129981595544519866) (.w4 342066135618358662 344923439904663054 342770076662042177 200059381337204263)) (.seq (.w4 43706362729399382 11051876533077502 39618734726256394 192039881963840778) (.w4 43706362729403958 120545341821748746 71578097493586 16963357836646714))) (.seq (.seq (.w4 112107848496251434 112811557495711786 95499738245964318 137156943824094782) (.w4 343655943446135710 128567614780544877 211081508872326478 11054226047176317)) (.seq (.w4 173715779802834426 345162368943326398 227220677134058758 343612830666918938) (.w4 306466921426396666 270710270448306842 32590106720407354 333621637284299806)))) (.seq (.seq (.seq (.w4 115337754020455975 355820426058212866 25694979323531654 36944924356969662) (.w4 121389809701422590 28509827667791250 306459340594292218 270710270448306842)) (.seq (.w4 344878209630932794 342772249881676934 11058077597148426 120967511342386654) (.w4 112107848714233382 307303748559377966 115063271561537063 312233687820080914))) (.seq (.seq (.w4 124486274862876966 120263901213167142 361769135078057466 85640456080657366) (.w4 114920420663166502 242004443276092682 128424618457105114 123472711208347130)) (.seq (.w4 34137776716194258 39623798498725946 227223318502116374 147146217465122662) (.seq (.w4 112107869936623854 183596479622613418 361767408233810638 217939424599542978) (.w4 115060324877010066 85643952208944826 307303748291593766 95499738245965306)))))) (.seq (.seq (.seq (.seq (.w4 137156943824094782 138701967024956682 352196756716195046 170084508219539770) (.w4 199778550546631042 306460307143730702 183593765156358810 270710253267913422)) (.seq (.w4 37087835359350586 304629928197596426 45252963261811974 120407855512749158) (.w4 276764761339268122 82404052193051838 39058310290672994 55382815313831418))) (.seq (.seq (.w4 306466341472634402 270710270448306842 32590106720407354 272363417577522206) (.w4 124774544518223150 342063597207883070 39090831807161870 70890753959465)) (.seq (.w4 110552748210854202 169519964768637014 122093402611848270 253964321870908782) (.seq (.w4 207799895877946750 342063331203550402 106610874474112526 85643952183903790) (.w4 307303748291593766 56227541018677274 333622401844053562 199782549275051095))))) (.seq (.seq (.seq (.w4 180533089972556975 177719826215407142 272294984538464729 181904498631972405) (.w4 272403918046042170 141234371008865562 218249993704637342 82264388513238394)) (.seq (.w4 271139153116335206 127019128851729970 90706176846405178 55804121486796282) (.w4 55663860703364942 361771398392645162 145320834893030926 95499738245959706))) (.seq (.seq (.w4 137156943824094782 192039903234598154 39759614055095890 215558069357986) (.w4 272407796251955818 334182499726861806 116323457697908222 361769134886561274)) (.seq (.w4 140952054503249454 341676569108877230 111678523663261245 147142704391587034) (.seq (.w4 73820710444277374 65798197066798090 95499738192086574 137156943824094782) (.w4 32590106699960238 173711837014328350 110832419239568842 215972123498319102))))))) (.seq (.seq (.seq (.seq (.seq (.w4 112812137449465338 95499738245964318 137156943824094782 216007041503661990) (.w4 215965208659955141 306457558129780206 137150393999100570 343613350386404486)) (.seq (.w4 55663684827944110 342777193354954282 180499532469478666 90856474879659218) (.w4 55663684659127846 361771398458705450 126075786700465678 293089734468640897))) (.seq (.seq (.w4 75649911226440450 261850543240845974 82970511252988386 116323410387869842) (.w4 32586662224924538 315608892367511702 342065968077931302 104781510420664118)) (.seq (.w4 61715083060251606 85643952183379486 361771398258034214 145039359916320270) (.w4 56085605037974022 333622062417255950 273674794374169383 304629915604329998)))) (.seq (.seq (.seq (.w4 146164817515318710 333621727601305082 119143580458721427 207521101197153618) (.w4 493833395183762 45251726236779458 109008118955967590 276764761346214898)) (.seq (.w4 342776591884159026 55241154328859362 306459340776082566 270710270448306842) (.w4 333619348001460026 54402424638836063 119278829198050010 112107870186442078))) (.seq (.seq (.w4 17105216374476127 147144370739281922 54396136716438670 118999127872309298) (.w4 253964502259142030 112381579871718750 112107848429410066 55664930164639770)) (.seq (.w4 55382815313823274 361771398392645154 145039359916320270 56085605037974022) (.seq (.w4 126033927790730766 122760974989329190 273101618108765342 238479676269463810) (.w4 109003016746376954 65798957275353174 55100610085979694 56227541018674714)))))) (.seq (.seq (.seq (.seq (.w4 112805282614543930 342769943282650162 333627594266707574 242002735096825515) (.w4 60173791148448662 182891739870465102 82966409430108574 124204752665773686)) (.seq (.w4 342070817119866394 199779521225624690 56085605037974022 183595899809762438) (.w4 32584914090525478 307303005295416250 270710253267912526 333628676876080302))) (.seq (.seq (.w4 124062610944330447 55663684860974090 56227541018674730 90850234431112762) (.w4 212835870934639134 33426568720750702 45248491928223758 107597377090684058)) (.seq (.w4 54396343029664982 115760155514046502 97325576090756990 88456283998192542) (.seq (.w4 342066311697859366 170082949093853006 186267751664519554 307303748559382570) (.w4 56227541018676374 140952780285609530 19493560667579658 277191723977477198))))) (.seq (.seq (.seq (.w4 119841761762935098 342066376270220522 342777193276315182 307304152096640134) (.w4 118434717713204523 48063482262259146 46234350151074962 126457544582955802)) (.seq (.w4 341501815675883114 104077801549925374 80999752524178054 124482645639629082) (.w4 130115525387423270 85079997284027738 55522637913327850 123610128474639494))) (.seq (.seq (.w4 178109942391971970 33847381011924110 75369548726343586 79590560901302370) (.w4 80999752745028494 137018405625334042 55664874322464570 54959670748186154)) (.seq (.w4 39621105649126550 37091262406395142 32265322367222686 178110651149780242) (.seq (.w4 41028879944844798 109008118955967590 306466341355327574 270710270448306842) (.w4 41069540393815866 0 0 0))))))))
def a22 : List (Nat × Nat) := [(2450,2832537682061787716120605690243429435391557711),(1499,345768759530498045423770878428228054679583),(202,1557188343060457374023488951557143255103287543365370503184),(2441,12756615656929335413103638845512829699724562945760379638497296),(1476,12806832479791803519333082561298237934703473282592757802025006),(1323,72542928586151848172912704),(1282,1020129091371829399445304483985),(1262,4594280218527764707485537215234961630611062800),(1934,751385674282302591766568977266793350676637),(1550,190087288872420370936493256912899226066093599529099278),(2427,1557204059683756764294877788758884901861605865852093325328),(2502,2810174320919795912293324106285495210604068928),(2084,83235282664370496828258252610049630380436976365397107472308293335847963066399),(855,859451978554645598250377507905479924295210452521110888795854602616863),(895,21376758701785011771883397884725508731795761643536),(330,12756621786911498876659075602254886454903939028970755657678864),(1729,5874008615113866091901746526850568808962789272484052763778130122126581650510982791184),(291,142241086165498622166955284777559012704217199333160219134292622487057184481292159876610102380356836900895)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 333619347900531853 195275835687208079 176844992960074678 80292599294266822) (.w4 55663860690914210 137715830938338858 307304564414025534 225076274325163198)) (.seq (.w4 272398394529611790 36944924515173262 122234140132967934 60449003997171798) (.w4 95499738326436978 112805282414659134 243406480499740590 137575157752333610))) (.seq (.seq (.w4 270717937029943106 333628676876080302 60447621087266487 361771398249913094) (.w4 56227541018682894 112805282614543930 139545482587475778 46559105779699198)) (.seq (.w4 342767572557175561 170082949093854166 145031667576408450 56085605037974022) (.w4 139123265827053070 46559105779699198 343616919511967513 55664930186659114)))) (.seq (.seq (.seq (.w4 55382815313823274 342777193276311074 306460307143724166 270710270448306842) (.w4 46559105610878778 65800580533135229 333626477567608366 124209498817595747)) (.seq (.w4 104219621341597210 114780379197671230 104781068314677046 170082949093854166) (.w4 199778550546631042 95499738275456526 137156943824094782 139686159946288962))) (.seq (.seq (.w4 307304152096640894 137756997991074866 121530345383595385 127018115239545187) (.w4 84523287963702110 139545465322803018 65805236316344130 170082949093854166)) (.seq (.w4 307301991650101634 56227541018677274 333622401844053562 9791655912050175) (.seq (.w4 76352452034471383 56226982505158070 85643952190064186 62180966752388646) (.w4 231870541876237001 49751662108678050 492605038461882 10769847609655302)))))) (.seq (.seq (.seq (.seq (.w4 32863412573765930 27936393595135446 109707279560023542 129268519123488286) (.w4 234968410551848322 118149789373497482 46233117539372454 128989762960692590)) (.seq (.w4 108026444121180254 137576223063870350 53975234197129430 80997553552561306) (.w4 137011447544223206 80293333518847802 106611488634112930 170082931913459670))) (.seq (.seq (.w4 138557743112063362 11052318935026822 116464152294526290 121669253099620174) (.w4 132792315456627978 76787603935202 231307235720236174 42714925103910490)) (.seq (.w4 138559998229284362 147144417782598682 190631180857970002 116464152395581722) (.seq (.w4 126034327214951810 72974395713857018 170082949093854166 199778550546631042) (.w4 112811557646570670 95499738275455518 137156943824094782 11057132501705994))))) (.seq (.seq (.seq (.w4 273667703391322658 273709691190447674 14711399334747709 217094420049235674) (.w4 8234352102278074 205693283102425378 28080258094533678 120264154615578938)) (.seq (.w4 55804121486796282 140952037190213134 186267197646639022 333618308807338026) (.w4 241583434487073299 37087706223674142 248162912954286166 224413280345719930))) (.seq (.seq (.w4 175859027332497722 227220677134058758 90706305570898466 112107848427569238) (.w4 112811557646570670 131942432765938195 254109113949028370 32582070749431294)) (.seq (.w4 342776591920860562 172441737696317350 174590272587893082 80292599083765286) (.seq (.w4 139686155630087074 259176396771790718 246923960057793894 32439993213583378) (.w4 32586915666264978 342065233658318718 95499738245958770 176840839616333374))))))) (.seq (.seq (.seq (.seq (.seq (.w4 71568391074940574 141238330985874990 273667174993429534 186275444004425214) (.w4 273709412035929614 120545642368803229 273674571163828770 102528392176805370)) (.seq (.w4 186275444004425214 127833176755611690 246927847099274250 177682073545146370) (.w4 37084420778297878 65798197066140514 186272162596062766 307303748559382570))) (.seq (.seq (.w4 56227541018676374 126034606519944762 40328863769797898 11054741385708486) (.w4 45252469104772126 224442451749831582 34026945158253897 3032704374217017)) (.seq (.w4 121357748763821086 33994951876351462 112107870186443382 242431384338278442) (.w4 248050607315553478 127441762118338846 342776591919418938 85643952469118066)))) (.seq (.seq (.seq (.w4 141238330985612838 120514045668560066 37091898301028586 248088428859041274) (.w4 122094944541678733 248053540633644410 55664930400830406 55382815313823274)) (.seq (.w4 361771398458705442 333621723092166158 111686181613241287 63689247620140090) (.w4 112100959383783030 90849401030117198 139406285849862294 63689733035461862))) (.seq (.seq (.w4 55664930143544074 333621723239220778 128428784366290707 71749739939602) (.w4 37084420762966330 84513856083264034 273665083426149306 80292745322500006)) (.seq (.w4 55241154328859362 112811557646570670 306459340624962078 137150393999100570) (.seq (.w4 71568859074993750 333626477567608366 212872024722415191 45253233713286830) (.w4 236790826334094438 37225922556795750 19214088222344702 342073505980288590)))))) (.seq (.seq (.seq (.seq (.w4 246646388131332410 119986240155096550 121671112887047466 126038759620415054) (.w4 306459323445087382 65798961570325022 95492080265530326 85643952184428094)) (.seq (.w4 199785126141429286 333628676876080302 181632227891121303 128145372356355606) (.w4 342776591919418994 344071443179703410 128567597759532509 119702776612556287))) (.seq (.seq (.w4 199780711121751374 207521108558056606 362042157899438 141095841304747582) (.w4 35543475571494830 120541673848505698 53974160629766422 132505339890705914)) (.seq (.w4 54400861396966999 207525765516299622 37094827259530750 55664127027783162) (.seq (.w4 113655982425835050 139967828173200946 270710244677716354 51300353497998602) (.w4 35959212423447906 225957763439068350 32582375714919466 122234213158554934))))) (.seq (.seq (.seq (.w4 238912385644170622 64389851305813498 199785126141691438 113655982576702638) (.w4 344078156007022130 313355194021906649 91271222894593850 78042448529788094)) (.seq (.w4 81981753946605930 58197028126918706 116745657277156818 104781510420662642) (.w4 270710253267913742 84839702428456494 65093521533766541 339538753478264802))) (.seq (.seq (.w4 127863820008490894 80292745123663106 270710253267913634 293510817358220338) (.w4 190180489678883526 313355894139331766 204568001868270678 70379497521586)) (.seq (.w4 212734413856769162 131663947011260430 43707303253970582 97047455425570074) (.seq (.w4 112101590944255166 270710253267912526 141234375375131822 342777193181809714) (.w4 45676574813168906 35537549520476438 54396343089038690 42569286))))))))
def a23 : List (Nat × Nat) := [(600,4594252995771973566808800423627551206231228432),(2421,14433756048380550897032000905984803602613798125582),(728,42207857139703960719601186457770123294),(1594,280411447757339722974363059006669290987549),(805,38884097560703010270921939782149292048),(2444,23203959110615647041855729391506001772260490690606),(602,23204014901951397931205300745121867649547933958160),(2085,12756621787660883841200492750209880174815985959462050287837200),(324,1557204058770251321020322083871948816868233696453346197549)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 199787303680937537 108404445226673678 54400564893780138 124912954147014706) (.w4 108581568682987058 199785126141691438 78042245525120266 81981663662773286)) (.seq (.w4 85079619308292146 237882324783926286 32582032121988082 25688488279114970) (.w4 204568001774683490 70379497521586 499073348338826 131663947011266478))) (.seq (.seq (.w4 43707303253970582 45670412385723674 55665097904562326 113651206422201898) (.w4 139967828173200946 270710244677716354 344035378133929898 333628676876078230)) (.seq (.w4 79730095795118231 97048859890229962 78042246672222754 81981753946608678) (.w4 68048222815062066 122234213158553206 84803294001564882 65797372434254898)))) (.seq (.seq (.seq (.w4 55664990309386474 186272162796471850 333621676061698090 127444772996024683) (.w4 127022560530702487 172054094333249819 185882291257808034 71040900329966909)) (.seq (.w4 79766676147604845 343056061085062445 342069756220740770 114920459372267302) (.w4 144047252465189790 55241154328858506 270710253267913686 173992392868046350))) (.seq (.seq (.w4 293799352242638014 174163864045426002 74100862452440614 58198428468844822) (.w4 170649382502731222 312229401526606170 178813956205119774 76070727802227058)) (.seq (.w4 95492063085136690 56226982452594774 161499736232232506 109848042794845086) (.seq (.w4 185849164357633546 81982428273908778 186269486886755890 139967828147380374) (.w4 113365732696459650 270710253267913686 228673415744530474 170790802856813521)))))) (.seq (.seq (.seq (.seq (.w4 356276962612806766 85079232850892930 95492080265530326 270710270448306114) (.w4 170689570257440682 273532742767287829 11339214209491410 72413331305604546)) (.seq (.w4 73826328355081202 124062172693465382 276339718603476198 81982020239037266) (.w4 84797843848233886 106610874448940146 77196644884089498 186271256358487614))) (.seq (.seq (.w4 253684251341301802 93108309125963314 144048253209740846 55382815261003658) (.w4 84839702578267682 36943683358627133 130115525598184690 347456135088639322)) (.seq (.w4 199780522143190597 492746815217351 225960787294625342 28087327531800670) (.w4 110694344722548222 220219571207996318 6832345976869833 224406262657000626)))) (.seq (.seq (.seq (.w4 37084420728491366 361769135078057466 221205489530113962 45248694104687873) (.w4 110127086950360734 226946405076631718 6263215553583414 131241721661292698)) (.seq (.w4 248339611112636434 132505434265164054 102528907421228086 221172671768497462) (.w4 347411484331016738 64391582391802502 161499736410756270 55804121465299582))) (.seq (.seq (.w4 342772249848781866 112521316356524630 85642221390729214 141097593497257510) (.w4 347455855676166062 178395755389066813 118438926550633594 184158351615659206)) (.seq (.w4 97044303185519306 104781068084644386 141238330985874990 36944950169111602) (.seq (.w4 58195043897901854 178430132191168398 241435507120608549 112382498925383178) (.w4 123220857511810070 14570936546823246 348256553666289214 68049043244650094))))))) (.seq (.seq (.seq (.seq (.seq (.w4 36944447542068854 116745657277154546 55109165730303366 65796637753673242) (.w4 112530082669860014 85642221390729214 141234375320733222 59604914139370402)) (.seq (.w4 347418751426430510 634543878546698 130396910292374866 184162457604394182) (.w4 91271222894600906 127863991807182734 220191649704381698 104781068082152478))) (.seq (.seq (.w4 199785126141691438 186267060225510558 19212009657018410 96022054792668666) (.w4 272964832001461318 213572529631598474 91271222894600906 496307216384734)) (.seq (.w4 254108431035080254 58197028101882906 121530345329331578 43981051465764402) (.w4 347413842268586910 98589554854274554 139973892899148974 176840964223732894)))) (.seq (.seq (.seq (.w4 55663495642156106 96520914111759914 129977811496539785 14566529762266310) (.w4 343047720374443350 121812206857945402 106612068689186138 186274327259579950)) (.seq (.w4 333621684651632682 215541076342374815 11058362126500034 43981459527375082) (.w4 120513323806163998 224409582458707286 342776591841959054 220325652896061675))) (.seq (.seq (.w4 79450038164593806 228351825744825542 253964502257312414 238902331221282174) (.w4 64389851305813498 361771398364990422 55382815289576606 139971732429932066)) (.seq (.w4 55664518084630062 114916465198958122 643490267505930 272960932053847162) (.seq (.w4 13449396075040038 179936738177909526 182751105520180774 110833033458688622) (.w4 115056180445647574 80856193464344254 58197028213691354 116745657277153366)))))) (.seq (.seq (.seq (.seq (.w4 106611097787239814 55101804106024882 77196644884088346 186271256358487614) (.w4 55382815305836586 139971732429932066 176839495558567470 55522637871254602)) (.seq (.w4 14569682373778958 333621675821435574 118010452188366963 225954052624160082) (.w4 188945071135984838 81278684901876426 116323410453268086 55522637913327438))) (.seq (.seq (.w4 32584080882079278 235951210783147038 276909321317322166 80855463254364218) (.w4 127722842249434074 37092177352659794 170084508219549178 253681008586721666)) (.seq (.w4 93103945383484978 141238330985874990 96475992898997322 361771398236933270) (.seq (.w4 84796658204878350 80862136405435658 115478813844244086 109847931204344882) (.w4 84797714815713694 129094050091050510 238902223807259922 64389851519978834))))) (.seq (.seq (.seq (.w4 271983457667974702 333628676652470154 104077685539248775 91271222894600906) (.w4 181483372894555326 58197028126921754 129269030396824626 85079232721003610)) (.seq (.w4 106611961094014798 170082966274247322 186267751664519554 199781136318667818) (.w4 270710253267913302 361776174330220086 247772382398752010 37225403045451342))) (.seq (.seq (.w4 313357466243340875 119980484855269922 45257159276829258 129126896850371686) (.w4 113790350331412482 28078467089504118 112101354452747298 113647216263366478)) (.seq (.w4 85643033143348350 116468533035075110 361776174330216994 65059339203061242) (.seq (.w4 334044635687618290 257341089628751546 58197028126921802 228350515718720850) (.w4 178809485359652182 299142928230452418 116499010189986830 0))))))))
def a24 : List (Nat × Nat) := [(324,345768759530498045422184426912691843072064),(344,48232386569601856506224062160697848126817654341677),(2085,84743457340019569255461431255608279086),(582,84743457327634123680071182361668567086),(504,84743457327634123679909052774680477724),(1236,116972982026732876288499869),(1969,345760119386177017125054507120324292116511),(1564,2832521337540462302478202303983413405336051743),(602,34231779280658337673898147478694739984),(1682,144820673033069274237208845996088698350282317461796900244365238301),(827,10536709372991786142956230015903889203592539571831214850523574624495876908695761231770385257921227542459263765663281869742096)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 128004677810195841 271979592381958506 112107848498614154 80292745060747634) (.w4 55664930137770582 54959670735341098 55241154328859362 361771398392651278)) (.seq (.w4 8341147848353294 132088899741093626 183736117669337262 24840503884054718) (.w4 130115525398040018 72975808972262746 186274327259579950 141093633805199402))) (.seq (.seq (.w4 222584649679742218 119841895045342490 222615832524957178 221879434295582269) (.w4 181801960605810878 82264388599090501 120690778064487186 222581884891630910)) (.seq (.w4 361769135078057466 111401996419139610 112802791333234674 95499738275717662) (.w4 137156943824094782 251858047454651658 183733549211130018 121530551486582070)))) (.seq (.seq (.seq (.w4 112805531480823990 307309658367660370 72975808781428218 55522637907560434) (.w4 270710270448306842 111404182763017390 11093258559490282 343057714599368949)) (.seq (.w4 342776591919418758 224796624735767666 343093281528807502 272399004338165677) (.w4 27665114902370398 37094797276808702 141093633805198842 212833950803890094))) (.seq (.seq (.w4 159954832175338566 8656388506458358 225964772825701950 118995193565086402) (.w4 218076408368532882 112107848403324062 270710244677716354 80301197836489902)) (.seq (.w4 11093258559492006 23433081741054029 355191657530854 338547994672436046) (.seq (.w4 342770179622639522 55522637877028906 141093633589714446 44125284991569030) (.w4 333619721850913194 242142278387795323 342906892631213158 44157733548136470)))))) (.seq (.seq (.seq (.seq (.w4 84657810683139525 65092434943740818 173883651631681414 65796637753674942) (.w4 55664333137316770 55100459767891498 90849401207457306 61758754299250294)) (.seq (.w4 24982542752753537 272408483342388846 342066547828000122 112805407102536818) (.w4 27660600885584414 128143559818415730 23821120524724266 178529341555016242))) (.seq (.seq (.w4 24277515252075814 272397419462983974 42579599456018918 183735301557784074) (.w4 274650984557774898 116745657274401554 72974395928022642 109849919792418726)) (.seq (.w4 71567463211277850 55522637907562834 11057270981594246 56227541018677282) (.w4 37088513879377466 333628676876080302 336015106709032459 41589308840680314)))) (.seq (.seq (.seq (.w4 132088641878033510 216955151209008806 53973671056573658 37088638312714150) (.w4 54683507817808798 202456325286595890 24704735818092422 216249922033880702)) (.seq (.w4 65805236517539494 109849915497319330 185389655247490182 130537647621998858) (.w4 54678174241459834 43565629476768966 128564689932062426 23821489609573230))) (.seq (.seq (.w4 178531390254416434 24277515252075826 14854541678018854 104787372996494866) (.w4 227220677130781798 111677707519856150 274650984557778022 334185089661472222)) (.seq (.w4 342063597289276318 72974395688684658 140959055154189870 271134123670048682) (.seq (.w4 156009689907530846 55522637907568682 11057270981594246 56227541018677282) (.w4 333622401844053562 213297866610216459 41589308865977030 77285822628966))))))) (.seq (.seq (.seq (.seq (.seq (.w4 183736199306480666 274650855679788250 115478839487300510 145315315868437886) (.w4 306464155293518982 72975808781427230 55522637907560434 270710270448306842)) (.seq (.w4 342777193276315182 141093633560743006 77901289051759882 304630255940081250) (.w4 177121743623888154 142919217933910338 5277967247803854 53692836036542470))) (.seq (.seq (.w4 190208968343618246 124483152465561486 342066436253617722 55663684646145850) (.w4 101545175281763882 140953785107023390 55945868477399354 85645417023997490)) (.seq (.w4 137016206334952998 361771398241127518 141232520127784462 310723371228269726) (.w4 334187864147297741 141090979221931226 39161051200029726 302096645959778626)))) (.seq (.seq (.seq (.w4 242983868613599698 24988289520441422 73820796455421450 124906296947709214) (.w4 32581572635069698 112107848427577982 55663684592928286 361771398392645162)) (.seq (.w4 141234375400564238 330666197087226930 55382815247243318 111397903436023330) (.w4 338659063879764202 122097337050269030 122231503098676734 310681722951765202))) (.seq (.seq (.w4 98590078982104246 112101590944252218 85640456080656206 199785126141429286) (.w4 111404182763017390 333622521982290154 55670058558587195 56085605037966890)) (.seq (.w4 125722144486530574 118432145030844882 216253881833817074 112107848515002582) (.seq (.w4 342770119423102886 289431284563159082 216671859694174210 130961565431961398) (.w4 68056988768208202 120270274932049526 139966900558569702 129975032626749054)))))) (.seq (.seq (.seq (.seq (.w4 276763782222908402 128145282334525734 137152863871503606 55664930143538290) (.w4 56085605037966890 55241154328859362 342777193276317198 141093633560743006)) (.seq (.w4 116787112193100994 115338011865320797 112805523049876814 137159121606484486) (.w4 55522637915032690 170082966274247322 270710244677716354 333619210750465582))) (.seq (.seq (.w4 338689389457607887 247909848319988582 276763769213881542 309695358105228006) (.w4 343055369656274238 115338643158014006 93101269616240122 95492080265530326)) (.seq (.w4 85643952184428094 199785126141429286 11052198671878378 186269628543992862) (.seq (.w4 115379737618491434 118008729735336337 147144791535984210 10349834051977770) (.w4 33706630608912870 55102753421206346 186267197693429274 56227541018683434))))) (.seq (.seq (.seq (.w4 112805282614543930 133781443190268446 33751994371736758 111538284208390821) (.w4 309556024855958770 151504642908554762 32159725232390150 32017780850884930)) (.seq (.w4 31742881591394582 272408483291660366 133772311988077502 64389408947381754) (.w4 89018155801185238 85643952184165942 141236166322095654 186267060157746370))) (.seq (.seq (.w4 307303078327560234 126174566421303322 306459280636578114 270710270448306842) (.w4 333628676654829370 19500476635578795 273146741237025870 32585352391759949)) (.seq (.w4 353228885006254 45427330202671234 217371041586025725 45391351181025886) (.seq (.w4 4858804270079570 24278739316048150 272397419451711782 14997860640036994) (.w4 15027135016144386 0 0 0))))))))
def a25 : List (Nat × Nat) := [(570,4178683994220988485583268949213200),(1291,234137199916668090960408613720109439246365),(854,34065524299808331417179050223912738875),(2437,2150175602233787595491480902557725),(350,49533917025950108701114338381047812919544609280961477253497988133589247705093),(313,12700069360490732475367038760519303976493479692910969845950170068167245835),(438,258735028089258995430805870571886220087027527373908646386083997788553633872954676633728794635),(2374,23204014886966012049006902592235697821695338717215),(196,23204014886966012049029187628563018992244578689055),(78,345761116570954137216462499298155197480976),(1951,579424854167876516274880258186),(829,2297255820223718213423708346552334362890985488),(819,2297255820223718213429149471971292027073847312),(322,304914270701268179738036886604163968466992),(106,1019087343443320023774797110359885691862570831965976970715444942141665985230290392887713107416357396502622450566685210064946166489423125188823611511482740903276520304508934)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 124209885171351977 112101590944255210 64389408870958622 89018155801185238) (.seq (.w4 85643952184165942 111399818790766118 141234375400556778 186267197572451522) (.w4 109849172655941674 115343749852892294 56227541018677274 333622401844053562))) (.seq (.w4 276903523298216471 184439861107689078 317859021212156390 111397907601758370) (.seq (.w4 133780360847887410 124729895379862710 309555427871494990 115054556917866170) (.w4 218482941427746 32159458871417538 31742881396359170 42440665655083086)))) (.seq (.seq (.w4 112101590750266582 55664930142226254 55804121465292330 55241154328859362) (.seq (.w4 11051399808223466 186269628543992862 307303825868793898 56227541018677274) (.w4 90850234431112762 82410180111607050 114634938588497111 304630101080743638))) (.seq (.w4 15841417902098698 19492659805753910 45394520948935758 112107848534137558) (.seq (.w4 106610655377557022 55241154328859362 32581860385166894 342777193276312822) (.w4 95499738275449906 2753699006711358 1341316337704510 220746761259910574))))) (.seq (.seq (.seq (.w4 71311620902822 307303748364736526 176840173907543670 111394059272783062) (.seq (.w4 55663495690914026 112846462760977962 54404486191844825 68047905017236678) (.w4 64389408947373686 89018155801185238 85643952184165942 361771398258034214))) (.seq (.w4 11051399780443662 145039359918673142 56085605037974022 305332753516011022) (.seq (.w4 333622526220766938 275780715619847899 145315882775285466 137159143080533530) (.w4 55522637882394650 270710270448306842 71610378495528030 111535062984367273)))) (.seq (.seq (.w4 67770858107506154 126175073352092954 197668347270335458 170224777471132774) (.seq (.w4 317859536608240394 131663947011267462 106610655644946074 342772249647187502) (.w4 32581860409544614 95499836978826290 137156943824094782 111536449287726346))) (.seq (.seq (.w4 9787889120253182 352159423595914 141093633589713026 2748691306974258) (.w4 118008386312635059 32584089429285042 67804595268550734 20337299408486981)) (.seq (.w4 111538284208390822 65241045101774546 134338027949595266 128282961641150542) (.w4 111677741877759490 315609012484773362 54959670786854078 55664930142226254)))))) (.seq (.seq (.seq (.seq (.w4 37087835153827370 309694619379239986 270710270448306842 131527495791087418) (.seq (.w4 186269465432499382 342066775766542378 196689858110137610 352159410097210) (.w4 182470772995201154 27381045724775842 19495889762323970 242002734963170042))) (.seq (.w4 54959670786854710 56085605020928086 141093633589712430 305333333239202846) (.seq (.w4 141238382476329382 342770072086840006 64391320130889210 116323324488519322) (.w4 342777193276317198 333621615740527798 304632557869894891 192045255830733282)))) (.seq (.seq (.w4 146155883841389830 132089698702399390 342066470627249830 141234375400564238) (.seq (.w4 115055149471171614 85643952208944826 333626477567346214 270999467905945235) (.w4 85085108351868510 69878454385182254 170082966274246802 270710244677716354))) (.seq (.seq (.w4 22035768937653514 118715939056321482 212839517085704614 242003443744313554) (.w4 285772682152190374 137858355036751818 107597814969737610 228352899302624454)) (.seq (.w4 309695357987266234 85079232779978802 106610466415773382 95492063085135438) (.w4 56085605020928086 37087835153699554 109856650048242590 253683594255862942))))) (.seq (.seq (.seq (.w4 55664518084630062 85645417023997482 111397903235352102 68048351840899922) (.seq (.w4 19499556426851594 202314763157051470 247910745766042334 109851006403944150) (.w4 112107848447231886 65796637725623838 141234375400556190 361771398236931102))) (.seq (.w4 174025303945585846 342772249831738602 144046513748118102 113652177029108206) (.seq (.w4 85643952206974198 11050076878210598 137053310758096078 114634066867586313) (.w4 54400217045075974 117032672719739782 174026085758864602 161500664023026922)))) (.seq (.seq (.w4 71569284279506998 342063597280234702 93100075591995194 95492080265530326) (.seq (.w4 85643952184428094 199785126141429286 80301197836489902 11051399808094118) (.w4 52852494335845642 174735927826651150 114638249873573054 115056171919019406))) (.seq (.seq (.w4 276764542301575222 120973322393683158 114915876649503954 112101595239219514) (.w4 95492080265530326 85643952184428094 186274327259317798 80294136892565546)) (.seq (.w4 333663581869772710 19212314479499809 128145406630495458 110694340615415290) (.w4 6692587898833995 3026695700287402 527780626464855 0)))))))
def a26 : List (Nat × Nat) := [(309,5172593873785454515087266215501962),(172,169498018071793180143477625572199997252906318999779313374235713547),(2370,34231779280658337673898147478694641680),(786,2832521344520227783047451883736348221059186702),(21,22931150516638851473881440895325429789),(3,4333863)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 36).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 56 then (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d24fa09f393e627ca413c8270ef41ac033c45420a7d14ee29b053588720cc818c02b5853c0a761448260045107de0f281c48363066c0b4415581ee03d8064409c012e00c6006800c0014 else (if page < 2 then 0x28825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402 else 0x29045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a219442)) else (if page < 5 then (if page < 4 then 0x29845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a421483 else 0x2a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c3) else (if page < 6 then 0x2a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a821503 else 0x2b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa29544))) else (if page < 10 then (if page < 8 then 0x2b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac29584 else (if page < 9 then 0x2c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c4 else 0x2c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b029604)) else (if page < 12 then (if page < 11 then 0x2d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b229644 else 0x2d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b429684) else (if page < 13 then 0x2e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c4 else 0x2e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b829704)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x2f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba29744 else (if page < 16 then 0x2f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc31785 else 0x300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f2cbe517c92f905f1cbe317c5)) else (if page < 19 then (if page < 18 then 0x308e6118c22984430866108c209840307e60f8c1e983c307660e4c1c1837306c60d4c1a1833306460c4c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806 else 0x310e6218c42988431066208c40988030fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c30966128c249848) else (if page < 20 then 0x318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c31166228c449888 else 0x320e6418c82990432066408c80990031fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8))) else (if page < 24 then (if page < 22 then 0x32926520ca39946328a6510ca19942328264fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc849908 else (if page < 23 then 0x33166628cc49988330e6618cc2998433066608cc0998032fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8196f32dc65b4cb6196b32d465a4cb4196732cc6594cb2196332c46584cb0195f32bc6574cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a else 0x33966728ce499c8338e6718ce299c433866708ce099c0337e66f8cde99bc337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c33366668ccc9998332e6658cca999433266648cc89990331e6638cc6998c)) else (if page < 26 then (if page < 25 then 0x34166828d049a08340e6818d029a0434066808d009a0033fe67f8cfe99fc33f667e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b8cf699ec33d667a8cf499e833ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0339e6738ce699cc else 0x3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346668c8d189a30345e68b8d169a2c345668a8d149a28344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18342e6858d0a9a1434266848d089a10341e6838d069a0c) else (if page < 27 then 0x35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d else 0x35986b2cd651ac935906b1cd631ac535886b0cd611ac135806afcd5f1abd35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a9535286a4cd491a9135206a3cd471a8d))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then 0x36186c2cd851b0936106c1cd831b0536086c0cd811b0136006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd else (if page < 30 then 0x36986d2cda51b4936906d1cda31b4536886d0cda11b4136806cfcd9f1b3d36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d else 0x37186e2cdc51b8937106e1cdc31b8537086e0cdc11b8137006dfcdbf1b7d36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4d)) else (if page < 33 then (if page < 32 then 0x379a6f30de59bca37926f20de39bc6378a6f10de19bc237826f00ddf9bbe377a6ef0ddd9bba37726ee0ddb9bb6376a6ed0dd99bb237626ec0dd79bae375a6eb0dd59baa37526ea0dd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e3cdc71b8d else 0x381a7030e059c0a38127020e039c06380a7010e019c0238027000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda37b26f60deb9bd637aa6f50de99bd237a26f40de79bce) else (if page < 34 then 0x389a7130e259c4a38927120e239c46388a7110e219c4238827100e1f9c3e387a70f0e1d9c3a387270e0e1b9c36386a70d0e199c32386270c0e179c2e385a70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a38327060e0b9c16382a7050e099c1238227040e079c0e else 0x391a7230e459c8a39127220e439c86390a7210e419c8239027200e3f9c7e38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d271a0e339c6638ca7190e319c6238c27180e2f9c5e38ba7170e2d9c5a38b27160e2b9c5638aa7150e299c5238a27140e279c4e))) else (if page < 38 then (if page < 36 then 0x399a7330e659cca39927320e639cc6398a7310e619cc239827300e5f9cbe397a72f0e5d9cba397272e0e5b9cb6396a72d0e599cb2396272c0e579cae395a72b0e559caa395272a0e539ca6394a7290e519ca239427280e4f9c9e393a7270e4d9c9a39327260e4b9c96392a7250e499c9239227240e479c8e else (if page < 37 then 0x3a1e7438e869d0c3a167428e849d083a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cef39dc73b4e761ceb39d473a4e741ce739cc7394e721ce339c47384e701cdf39bc7374e6e1cdb39b47364e6c1cd739ac7350e699cd239a27340e679cce else 0x3a9e7538ea69d4c3a967528ea49d483a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d143a267448e889d10)) else (if page < 40 then (if page < 39 then 0x3b20763cec71d8d3b187628ec49d883b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d50 else 0x3ba27740ee79dce3b9a7730ee59dca3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b50769ced31da53b48768ced11da13b40767cecf1d9d3b38766cecd1d993b30765cecb1d953b28764cec91d91) else (if page < 41 then 0x3c227840f079e0e3c1a7830f059e0a3c127820f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd63baa7750ee99dd2 else 0x3ca27940f279e4e3c9a7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f119e223c427880f0f9e1e3c3a7870f0d9e1a3c327860f0b9e163c2a7850f099e12)))) else (if page < 49 then (if page < 45 then (if page < 43 then 0x3d227a40f479e8e3d1a7a30f459e8a3d127a20f439e863d0a7a10f419e823d027a00f3f9e7e3cfa79f0f3d9e7a3cf279e0f3b9e763cea79d0f399e723ce279c0f379e6e3cda79b0f359e6a3cd279a0f339e663cca7990f319e623cc27980f2f9e5e3cba7970f2d9e5a3cb27960f2b9e563caa7950f299e52 else (if page < 44 then 0x3da27b40f679ece3d9a7b30f659eca3d927b20f639ec63d8a7b10f619ec23d827b00f5f9ebe3d7a7af0f5d9eba3d727ae0f5b9eb63d6a7ad0f599eb23d627ac0f579eae3d5a7ab0f559eaa3d527aa0f539ea63d4a7a90f519ea23d427a80f4f9e9e3d3a7a70f4d9e9a3d327a60f4b9e963d2a7a50f499e92 else 0x3e227c40f879f0e3e1a7c30f859f0a3e127c20f839f063e0a7c10f819f023e027c00f7f9efe3dfa7bf0f7d9efa3df27be0f7b9ef63dea7bd0f799ef23de27bc0f779eee3dda7bb0f759eea3dd27ba0f739ee63dca7b90f719ee23dc27b80f6f9ede3dba7b70f6d9eda3db27b60f6b9ed63daa7b50f699ed2)) else (if page < 47 then (if page < 46 then 0x3ea67d48fa89f503e9e7d38fa69f4c3e947d24fa41f473e8c7d14fa21f433e847d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f273e4c7c90f919f223e427c80f8f9f1e3e3a7c70f8d9f1a3e327c60f8b9f163e2a7c50f899f12 else 0x3f267e48fc89f903f1e7e38fc69f8c3f167e28fc49f883f0e7e18fc29f843f067e08fc09f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f683ece7d98fb29f643ec67d88fb09f603ebe7d78fae9f5c3eb67d68fac9f583eae7d58faa9f54) else (if page < 48 then 0x3fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb93f707edcfda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa03f3e7e78fce9f9c3f367e68fcc9f983f2e7e58fca9f94 else 0x402a8051009a01240228041007a00e401a8031005a00a40128021003a006400a8011001a00240028000fff9ffe3ffa7ff0ffd9ffa3ff27fe0ffb9ff63fea7fd0ff99ff23fe27fc0ff79fee3fda7fb0ff59fea3fd27fa0ff39fe63fca7f90ff19fe23fc27f80fef9fde3fba7f70fed9fda3fb27f60feb1fd5))) else (if page < 52 then (if page < 50 then 0x40b0815d02b205540a68149028a050409e8139026a04c409481250242047408c8115022204340848105020203f407c80f501e203b407480e501c2036406a80d1019a032406280c1017a02e405a80b1015a02a405280a1013a026404a8091011a0224042808100fa01e403a807100da01a4032806100ba016 else (if page < 51 then 0x4130825d04b20954128824d04920914120823d047208d4118822d04520894110821d04320854108820d0412081410081fd03f207d40f881ed03d207940f081dd03b207540e881cd039207140e081bd037206d40d881ad035206940d0819d033206540c8818d031206140c0817d02f205d40b8816d02d2059 else 0x41b0835d06b20d541a8834d06920d141a0833d06720cd4198832d06520c94190831d06320c54188830d06120c1418082fd05f20bd417882ed05d20b9417082dd05b20b5416882cd05920b1416082bd05720ad415882ad05520a94150829d05320a54148828d05120a14140827d04f209d4138826d04d2099)) else (if page < 54 then (if page < 53 then 0x4230845d08b21154228844d08921114220843d087210d4218842d08521094210841d08321054208840d0812101420083fd07f20fd41f883ed07d20f941f083dd07b20f541e883cd07920f141e083bd07720ed41d883ad07520e941d0839d07320e541c8838d07120e141c0837d06f20dd41b8836d06d20d9 else 0x42b0855d0ab215542a8854d0a9215142a0853d0a7214d4298852d0a521494290851d0a321454288850d0a12141428084fd09f213d427884ed09d2139427084dd09b2135426884cd0992131426084bd097212d425884ad09521294250849d09321254248848d09121214240847d08f211d4238846d08d2119) else (if page < 55 then 0x4330865d0cb21954328864d0c921914320863d0c7218d4318862d0c521894310861d0c321854308860d0c12181430085fd0bf217d42f885ed0bd217942f085dd0bb217542e885cd0b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0af215d42b8856d0ad2159 else 0x43b287610eba1d643aa87510e9a1d243a287410e7a1ce439a87310e5a1ca439287210e3a1c6438a87110e1a1c2438287010dfa1be437a86f10dda1ba437286e10dba1b6436a86d10d9a1b2436286c10d7a1ae435a86b10d5a1aa435286a10d3a1a54348868d0d121a14340867d0cf219d4338866d0cd2199)))))) else (if page < 84 then (if page < 70 then (if page < 63 then (if page < 59 then (if page < 57 then 0x4432886110ba216442a8851109a21244228841107a20e441a8831105a20a44128821103a206440a8811101a202440288010ffa1fe43fa87f10fda1fa43f287e10fba1f643ea87d10f9a1f243e287c10f7a1ee43da87b10f5a1ea43d287a10f3a1e643ca87910f1a1e243c287810efa1de43ba87710eda1da else (if page < 58 then 0x44b6896912ca25844ae895512a225344a48945128224f449c8935126224b449489251242247448c8915122224344848905120223f447c88f511e223b447488e511c2237446c88d511a2233446488c5118222f445c88b5116222b445488a51142226444a8891111a2224442888110fa21e443a887110da21a else 0x45368a6914ca298452e8a5914aa29445268a49148a290451e8a39146a28c45168a29144a288450e8a19142a28445068a09140a28044fe89f913ea27c44f689e913ca27844ee89d913aa27444e689c9138a27044de89b9136a26c44d689a9134a26844ce8999132a26444c68989130a26044be897912ea25c)) else (if page < 61 then (if page < 60 then 0x45b68b6916ca2d845ae8b5916aa2d445a68b49168a2d0459e8b39166a2cc45968b29164a2c8458e8b19162a2c445868b09160a2c0457e8af915ea2bc45768ae915ca2b8456e8ad915aa2b445668ac9158a2b0455e8ab9156a2ac45568aa9154a2a8454e8a99152a2a445468a89150a2a0453e8a7914ea29c else 0x46388c6d18d231946308c5d18b231546288c4d189231146208c3d187230d46188c2d185230946108c1d183230546088c0d181230146008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ed45d88bad17522e945d08b9d17322e545c88b8d17122e145be8b7916ea2dc) else (if page < 62 then 0x46bc8d751ae235b46b48d651ac235746ac8d551aa235346a48d451a8234f469c8d351a6234b46948d251a42347468c8d151a2234346848d051a0233d46788ced19d233946708cdd19b233546688ccd199233146608cbd197232d46588cad195232946508c9d193232546488c8d191232146408c7d18f231d else 0x47408e7d1cf239d47388e6d1cd239947308e5d1cb239547288e4d1c9239147208e3d1c6a38c47168e291c4a388470e8e191c2a38447068e091c0a38046fe8df91bea37b46f48de51bc237746ec8dd51ba237346e48dc51b8236f46dc8db51b6236b46d48da51b4236746cc8d951b2236346c48d851b0235f))) else (if page < 66 then (if page < 64 then 0x47c68f891f0a3e047be8f791eea3dc47b68f691eca3d847ae8f591eaa3d447a68f491e8a3d0479e8f391e6a3cc47968f291e4a3c8478e8f151e223c347848f051e023bf477c8ef51de23bb47748ee51dc23b7476c8ed51da23b347648ec51d823af475c8eb51d623ab47548ea51d423a7474c8e911d123a1 else (if page < 65 then 0x484c9091211a4224842907d20f241d4836906920ca418482e905920aa41448269049208a410481e9039206a40c48169029204a408480e9019202a40448069009200a40047fe8ff91fea3fc47f68fe91fca3f847ee8fd91faa3f447e68fc91f8a3f047de8fb91f6a3ec47d68fa91f4a3e847ce8f991f2a3e4 else 0x48d491a5234246748cc9195232246348c49185230245f48bc917522e245b48b4916522c245748ac915522a245348a49145228244f489c9135226244b489491252242447488c911522224434884910121fa43e487a90f121da43a487290e121b2435486890cd218a430485e90b9216a42c485690a9214a427)) else (if page < 68 then (if page < 67 then 0x495692a925424a7494c929525224a349449285250249f493c927524e249b4934926524c2497492c925524a249349249245248248f491c9235246248b491492252442487490c9215242248349049205240247f48fc91f523e247b48f491e523c247748ec91d523a247348e491c5238246f48dc91b5236246b else 0x49dc93b527624eb49d493a527424e749cc939527224e349c4938527024df49bc937526e24db49b4936526c24d749ac934d26924d149a0933d26724cd49989329264a4c8498e9319262a4c449869309260a4c0497e92f925ea4bc497692e925ca4b8496e92d925aa4b4496692c9258a4b0495e92b9256a4ac) else (if page < 69 then 0x4a5e94b9296a52c4a5694a9294a5284a4e9499292a5244a469489290a5204a3e947928ea51c4a36946928c25174a2c945528a25134a249445288250f4a1c9435286250b4a14942528425074a0c941528225034a04940528024ff49fc93f527e24fb49f493e527c24f749ec93d527a24f349e493c527824ef else 0x4aee95d92baa5744ae695c52b8256f4adc95b52b6256b4ad495a52b425674acc95952b225634ac495852b0255f4abc95752ae255b4ab495652ac25574aac95552aa25524aa295412a7a54e4a9a95312a5a54a4a9295212a3a5454a88950d2a125404a7e94f929ea53c4a7494e529c25374a6894cd298a530)))) else (if page < 77 then (if page < 73 then (if page < 71 then 0x4b6e96d92daa5b44b6696c92d8a5b04b5e96b92d6a5ac4b5696a92d4a5a84b4e96992d2a5a44b4696892d0a5a04b3e96792cea59c4b3696692cca5984b2e96592caa5944b2696492c8a5904b1e96392c6a58c4b1696292c4a5884b0e96192c2a5844b0696092c0a5804afe95f92bea57c4af695e92bca578 else (if page < 72 then 0x4bee97d92faa5f44be697c92f8a5f04bde97b92f6a5ec4bd697a92f4a5e84bce97992f2a5e44bc697892f0a5e04bbe97792eea5dc4bb697692eca5d84bae97592eaa5d44ba697492e8a5d04b9e97392e6a5cc4b9697292e4a5c84b8e97192e2a5c44b8697092e0a5c04b7e96f92dea5bc4b7696e92dca5b8 else 0x4c7098dd31b26354c6898cd31926314c6098bd317262d4c5898ad31526294c50989d31326254c48988d31126214c40987d30f261d4c38986d30d26194c30985d30b26154c28984d30926114c20983d307260d4c18982d30526094c0e9819302a6044c069809300a6004bfe97f92fea5fc4bf697e92fca5f8)) else (if page < 75 then (if page < 74 then 0x4cf299e133ba6764cea99d1339a6724ce299c1337a66e4cda99b1335a66a4cd299a1333a6664cca999133126614cc0997d32f265d4cb8996d32d26594cb0995d32b26554ca8994d32926514ca0993d327264d4c98992d32526494c90991d32326454c88990d32126414c8098fd31f263d4c7898ed31d2639 else 0x4d7a9af135da6ba4d729ae135ba6b64d6a9ad1359a6b24d629ac1357a6ae4d5a9ab1355a6aa4d529aa1353a6a64d4a9a91351a6a24d429a8134fa69e4d3a9a7134da69a4d309a5d34b26954d289a4d34926914d209a3d347268d4d189a2d34526894d109a1534226834d049a0133fa67e4cfa99f133da67a) else (if page < 76 then 0x4e0a9c11381a7024e029c0137fa6fe4dfa9bf137da6fa4df29be137ba6f64dea9bd137826ef4dda9bb1375a6ea4dd29ba1373a6e64dca9b91371a6e24dc29b8136fa6de4dba9b7136d26d94db09b5d36b26d54da89b4d36926d14da09b3d36726cd4d989b29364a6c84d8e9b19361a6c24d829b0135fa6be else 0x4e9c9d353a6274b4e949d193a2a7444e869d093a0a7404e7e9cf939ea73c4e769ce939ca7384e6e9cd939aa7344e669cc9398a7304e5e9cb9396a72c4e569ca9394a7284e4e9c99392a7244e469c89390a7204e3e9c7938ea71c4e369c6938c27174e2c9c5538a27134e249c45388270b4e149c253842707))) else (if page < 80 then (if page < 78 then 0x4f249e453c8278f4f1c9e353c6278b4f149e253c427874f0c9e153c227834f049e053c0277f4efc9df53be277b4ef49de53bc27774eec9dd53ba27734ee49dc53b8276f4edc9db53b6276b4ed49da53b427674ecc9d953b227634ec49d853aea75c4eb49d653ac27574eac9d553aa27534ea49d453a8274f else (if page < 79 then 0x4fae9f593eaa7d44fa69f493e8a7d04f9e9f393e627ca4f929f213e3a7c64f8a9f113e1a7c24f829f013dfa7be4f7a9ef13dda7ba4f709edd3db27b44f669ec93d8a7af4f5c9eb53d627ab4f549ea53d427a74f4c9e953d227a34f449e853d0279f4f3c9e753ce279b4f349e653cc27974f2c9e553ca2793 else 0x503aa07140da81a5032a06140ba816502aa051409a8125022a041407a80e501aa031404a808500ea019402a8045006a009400a8004ffe9ff93fea7fc4ff69fe93fca7f84fee9fd93faa7f44fe69fc93f8a7f04fde9fb93f6a7ec4fd69fa93f4a7e84fca9f913f127e14fc09f7d3ef27dd4fb89f6d3ed27d8)) else (if page < 82 then (if page < 81 then 0x50baa17142da85a50b2a16142ba85650aaa151429a85250a2a141427a84e509aa131425a84a5092a121423a846508aa111421a8425082a10141fa83e507aa0f141da83a5072a0e141ba836506aa0d1419a8325062a0c1417a82e505aa0b1415a82a5052a0a1413a826504aa091411a8225042a08140fa81e else 0x513aa27144da89a5132a26144ba896512aa251449a8925122a241447a88e511aa231445a88a5112a221443a886510aa211441a8825102a20143fa87e50faa1f143da87a50f2a1e143ba87650eaa1d1439a87250e2a1c1437a86e50daa1b1435a86a50d2a1a1433a86650caa191431a86250c2a18142fa85e) else (if page < 83 then 0x51baa37146da8da51b2a36146ba8d651aaa351469a8d251a2a341467a8ce519aa331465a8ca5192a321463a8c6518aa311461a8c25182a30145fa8be517aa2f145da8ba5172a2e145ba8b6516aa2d1459a8b25162a2c1457a8ae515aa2b1455a8aa5152a2a1453a8a6514aa291451a8a25142a28144fa89e else 0x523aa47148da91a5232a46148ba916522aa451489a9125222a441487a90e521aa431485a90a5212a421483a906520aa411481a9025202a40147fa8fe51faa3f147da8fa51f2a3e147ba8f651eaa3d1479a8f251e2a3c1477a8ee51daa3b1475a8ea51d2a3a1473a8e651caa391471a8e251c2a38146fa8de))))) else (if page < 98 then (if page < 91 then (if page < 87 then (if page < 85 then 0x52d0a59d4b3296552c6a5854b0295f52baa5714ada95a52b2a5614aba95652aaa5514a9a95252a2a5414a7294d5298a52d4a52949528ca5114a1a9425282a50149fa93e5278a4ed49d29395270a4dd49aa9345266a4c9498a930525ea4b9496a92c5256a4a9494a928524ea499492a9245244a485490291f else (if page < 86 then 0x535aa6b14d5a9aa5352a6a14d3a9a6534aa6914d1a9a25342a6814cfa99e533aa6714cda99a5332a6614cba996532aa6514c929915320a63d4c6a98b5314a6254c42987530ca6154c229835304a6054c0297f52fca5f54be297b52f4a5e54bc297752eca5d54ba297352e4a5c54b8296f52dca5b54b6296b else 0x53e4a7c54f829ef53dca7b54f629eb53d4a7a54f429e753cca7954f229e353c4a7854f029df53baa7714eda9da53b2a7614eba9d653aaa7514e9a9d253a2a7414e7a9cd5398a72d4e529c95390a71d4e329c55388a70d4e129c15380a6fd4df29bd5378a6e54dc29b7536ca6d14d9a9b25362a6c14d7a9ae)) else (if page < 89 then (if page < 88 then 0x546aa8d1519aa325462a8c1517aa2e545aa8b1515aa2a5452a8a1513aa26544aa891511aa225442a88150faa1d5438a86d50d2a195430a85d50b2a155428a84d5092a115420a83d5072a0d5418a82d5052a095410a81d5032a055408a80d5012a015400a7fd4ff29fd53f8a7ed4fd29f953f0a7dd4fb29f4 else 0x54eaa9d1539aa7254e2a9c1537aa6e54daa9b1535aa6a54d2a9a1533aa6654caa991531aa6254c2a98152faa5e54baa97152daa5a54b2a96152baa5654aaa951529aa5254a2a941527aa4e549aa931525aa4a5492a921523aa46548aa911521aa425482a90151faa3e547aa8f151daa3a5472a8e151baa36) else (if page < 90 then 0x556caad555a2ab35564aac55582aaf555caab55562aab5554aaa55542aa7554aaa91551aaa25542aa8154faa9e553aaa7154daa9a5532aa6154baa96552aaa51549aa925522aa41547aa8e551aaa31545aa8a5512aa21543aa86550aaa11541aa825502aa0153faa7e54faa9f153daa7a54f2a9e153baa76 else 0x55f0abdd57b2af555e8abcd5792af155e0abbd5772aed55d8abad5752ae955d0ab9d5732ae555c8ab8d5712ae155c0ab7d56f2add55b8ab6d56d2ad955b0ab5d56b2ad555a8ab4d5692ad155a0ab3d5672acd5598ab2d5652ac9558eab19562aac45586ab09560aac0557eaaf955eaabc5576aae555c2ab7))) else (if page < 94 then (if page < 92 then 0x5678aced59d2b395670acdd59b2b355668accd5992b315660acbd5972b2d5658acad5952b295650ac9d5932b255648ac89590ab1f563cac7558e2b1b5632ac6158bab16562aac51589ab125622ac41587ab0e561aac31585ab0a5612ac21583ab06560aac11581ab025602ac0157faafe55faabed57d2af9 else (if page < 93 then 0x56fcadf55be2b7b56f4ade55bc2b7756ecadd55ba2b7356e4adc55b82b6f56dcadb55b62b6b56d4ada55b42b6756ccad955b22b6256c2ad815afab5e56baad715adab5a56b2ad615abab5656a8ad4d5a92b5156a0ad3d5a72b4d5698ad2d5a52b495690ad1d5a32b455688ad0d5a12b415680acfd59f2b3d else 0x5786af095e0abc0577eaef95deabbc5776aee95dcabb8576caed55da2bb35764aec55d82baf575caeb55d5abaa5752aea15d3aba6574aae915d1aba25742ae815cfab9e573aae715cdab9a5732ae615cbab965726ae495c8ab90571eae395c6ab8c5716ae295c4ab88570eae195c2ab845706ae095c0ab80)) else (if page < 96 then (if page < 95 then 0x580eb019602ac045806b009600ac0057feaff95fe2bfb57f4afe55fc2bf757ecafd55fa2bf357e4afc55f82bef57dcafb55f62beb57d4afa55f3abe657c8af8d5f12be157c0af7d5ef2bdd57b8af6d5ed2bd957b0af5d5eb2bd557a8af4d5e92bd157a0af3d5e72bcd5798af2d5e52bc9578eaf195e2abc4 else 0x589eb139626ac4c5896b129624ac48588eb119622ac445886b109620ac40587eb0f961eac3c5876b0e961c2c37586cb0d561a2c335864b0c16172c2d5856b0a9614ac27584cb0956122c235844b0856102c1f5838b06d60d2c195830b05d60b2c155828b04d6092c115820b039606ac0c5816b029604ac08) else (if page < 97 then 0x5920b23d6472c8d5918b22d6452c895910b21d6432c855908b20d6412c815900b1fd63f2c7d58f8b1ed63d2c7958f0b1dd63b2c7558e8b1cd6392c7158e0b1bd636ac6c58d6b1a9634ac6858ceb199632ac6458c6b189630ac6058beb17962eac5c58b6b16962cac5858aeb15962aac5458a6b149628ac50 else 0x59a0b33d6672ccd5998b32d6652cc95990b31d6632cc55988b30d6612cc15980b2fd65f2cbd5978b2ed65d2cb95970b2dd65b2cb55968b2cd6592cb15960b2bd6572cad5958b2ad6552ca95950b29d6532ca55948b28d6512ca15940b27d64f2c9d5938b26d64d2c995930b25d64b2c955928b24d6492c91)))) else (if page < 105 then (if page < 101 then (if page < 99 then 0x5a22b441687ad0e5a1ab431685ad0a5a12b421683ad065a0ab411681ad025a02b40167facfe59fab3f167dacfa59f2b3e167bacf659eab3d1679acf259e2b3c1677acee59d8b3ad6752ce959d0b39d6732ce559c8b38d6712ce159c0b37d66f2cdd59b8b36d66d2cd959b0b35d66b2cd559a8b34d6692cd1 else (if page < 100 then 0x5aa6b5496a8ad505a9eb5316a5ad4a5a92b5216a3ad465a8ab5116a1ad425a82b50169fad3e5a7ab4f169dad3a5a72b4e169bad365a6ab4d1699ad325a62b4c1697ad2e5a5ab4b1695ad2a5a52b4a1693ad265a4ab491691ad225a42b48168fad1e5a3ab47168dad1a5a32b46168bad165a2ab451689ad12 else 0x5b2ab6516c9ad925b22b6416c7ad8e5b1ab6316c5ad8a5b12b6216c3ad865b0ab6116c1ad825b02b5fd6bf2d7d5af8b5ed6bd2d795af0b5dd6baad745ae6b5c96b8ad705adeb5b96b6ad6c5ad6b5a96b4ad685aceb5996b2ad645ac6b5896b0ad605abeb5796aead5c5ab6b5696acad585aaeb5596aaad54)) else (if page < 103 then (if page < 102 then 0x5baeb7596eaadd45ba6b7496e8add05b9eb7396e6adcb5b94b7256e42dc75b8cb7156e22dc35b84b7056e02dbf5b7cb6f56de2dbb5b74b6e56dc2db75b6ab6d16d9adb25b62b6c16d7adae5b5ab6b16d5adaa5b52b6a16d3ada65b4ab6916d1ada25b42b6816cfad9e5b3ab6716cdad9a5b32b6616cbad96 else 0x5c38b86d70d2e195c30b85970aae145c26b849708ae105c1eb839706ae0b5c14b8257042e075c0cb8157022e015c00b7fd6ff2dfd5bf8b7ed6fd2df95bf0b7dd6fb2df55be8b7cd6f92df15be0b7bd6f72ded5bd8b7ad6f52de95bd0b79d6f32de55bc8b78d6f12de15bbeb7796eeaddc5bb6b7696ecadd8) else (if page < 104 then 0x5cb8b96d72d2e595cb0b95d72b2e555ca8b94d7292e515ca0b93d7272e4d5c98b92d7252e495c90b91d7232e455c88b90d7212e415c80b8fd71f2e3d5c78b8ed71d2e395c70b8dd71b2e355c68b8cd7192e315c60b8bd7172e2d5c58b8ad7152e295c50b89d7132e255c48b88d7112e215c40b87d70f2e1d else 0x5d38ba6d74d2e995d30ba5d74b2e955d28ba4d7492e915d20ba3d7472e8d5d18ba2d7452e895d10ba1d7432e855d08ba0d7412e815d00b9fd73f2e7d5cf8b9ed73d2e795cf0b9dd73b2e755ce8b9cd7392e715ce0b9bd7372e6d5cd8b9ad7352e695cd0b99d7332e655cc8b98d7312e615cc0b97d72f2e5d))) else (if page < 109 then (if page < 107 then (if page < 106 then 0x5dbebb7576daeda5db2bb6176baed65daabb4d7692ed15da0bb3d7672ecd5d98bb2d7652ec95d90bb1d7632ec55d88bb0d7612ec15d80bafd75f2ebd5d78baed75d2eb95d70badd75b2eb55d68bacd7592eb15d60babd7572ead5d58baad7552ea95d50ba9d7532ea55d48ba8d7512ea15d40ba7d74f2e9d else 0x5e4abc91791af225e42bc8178faf1e5e34bc6578c2f175e2cbc51789af125e22bc41787af0e5e1abc31785af0a5e12bc21783af065e0abc0d7812f015e00bbfd77f2efd5df8bbed77d2ef95df0bbdd77b2ef55de8bbcd7792ef15de0bbb9776aeec5dd6bba9774aee85dcebb99772aee45dc6bb89770aee0) else (if page < 108 then 0x5ee8bdc97b8af705edebdb57b62f6b5ed4bda57b42f675eccbd957b22f615ebebd797ae2f5b5eb4bd657ac2f575eaabd517a92f515ea0bd317a5af4a5e92bd217a3af465e8abd117a1af425e82bd0179faf3e5e7abcf179daf395e70bcdd79b2f355e68bcc9798af2f5e5cbcb57962f2b5e54bca57942f26 else 0x5f82bf017df2fbd5f76bee97dcafb75f6cbed57d92fb15f60bebd7d72fad5f58bead7d52fa85f4ebe957d22fa35f44be857d02f9f5f3cbe757ce2f995f30be597caaf945f26be497c8af905f1ebe397c6af8b5f14be257c3af865f0abe117c1af825f02be017bfaf7d5ef8bded7bd2f795ef0bddd7bb2f75)) else (if page < 111 then (if page < 110 then 0x601ec039806b00b6014c02180330046006c009800afff5ffcbff57fe2ffb5ff4bfe57fbaff65feabfd17f9aff25fe2bfc17f7afee5fdabfb17f5afea5fd2bfa17f3afe65fcabf917f12fe15fc0bf7d7ef2fdd5fb8bf6d7ed2fd95fb0bf5d7eb2fd55fa6bf497e8afd05f9cbf317e5afc85f8cbf157e22fc3 else 0x648ce6d9b14b1696caad8a9bdeba3361dce68dc4238d566e8cbb1b36b75c71c2d661bc9b86a6d0ae6958c137da6e2addd5d4139cc64cedb15b8e38567356dae584c3a8e6adae925866348a713cdeedb4db6c97066db0dcdbb1d467cecae9c13384b7190e1f984eb17772fed0c5c39ba956030c055809b012) else (if page < 112 then 0x701ed6b1b2e35ab6d9ed479c7431f6692cea2d90eb6e1671cc505ac7b712701ce97197d37917100c899b0032237326dd9dc3b3a74643ec805a5db84669b2c749c6f31bb7506e791c6cb95e6e22e1edbba395273acdac1b81b87d6a96d2ddc12b8b86a8cc94d918374074a4d579cc5383c6616c5e99abb5f0 else 0xc21184b33937386c4b58db31c37040c515ce3b2376374c77dd0333d76b18caedb89b69d7064d55593cb2c7714cc7658e2ba0d66b2e7d996cba47)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<12417 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-12417)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg101 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg102 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg103 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg104 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg105 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg106 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg107 : ∀ i : Fin 64, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg108 : ∀ i : Fin 64, wantedMask (6912+i.val)=outRhs (6912+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg109 : ∀ i : Fin 64, wantedMask (6976+i.val)=outRhs (6976+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg110 : ∀ i : Fin 64, wantedMask (7040+i.val)=outRhs (7040+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg111 : ∀ i : Fin 64, wantedMask (7104+i.val)=outRhs (7104+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg112 : ∀ i : Fin 31, wantedMask (7168+i.val)=outRhs (7168+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<7199) : wantedMask i=outRhs i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1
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
