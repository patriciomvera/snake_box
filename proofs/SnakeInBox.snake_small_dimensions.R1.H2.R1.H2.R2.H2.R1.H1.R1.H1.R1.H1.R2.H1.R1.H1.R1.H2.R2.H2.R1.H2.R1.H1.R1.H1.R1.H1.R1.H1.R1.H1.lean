import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 39).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x40c10104000ff03d40e8038c0dd03700db03680d903600d703580d503500cf03380c502fc0ba02d40af02b80a702940a1028009a024c09202440900228089022008601e4061017805c0168052012c04a01240470118044010403f00f803c00ec02e00ac024006c01a00640180058014 else 0x7f01fb072c1ca07241c8071c1c607041c006fc1be06c41ac06a81a6069419f067819a06581950650190063418c062c185060816c058415e0568157054414f053814d0524147051813c04d813304c813104bc12e04b412b049c1260494124048c121047c10d043010b04281090420104) else (if page < 3 then 0xc182e10b802df0b742d90b582d30b402cf0b042c00af02b60ad42b30ab02ab0aa82a90aa02a20a8429f0a7829d0a702980a5c2950a502930a3428709c426d099c266098425b096825909602570948250093c24e08e023708d023008bc2260880217084420e083020b082420808081ff else (if page < 4 then 0x10b042b107841c106c416103040b102840910203fb0f603d70f583d30f483cf0f383cd0f303c20f003bc0ee43b40ecc3af0eb83ad0eb03ab0ea83a90e743990e5838b0e283890e203870e1836d0d9c3660d883610d8035f0d783520d443500d3c34e0d3433d0ccc3320cc43300cbc325 else 0x13984e4138c4e013604d5132c4c613084c113004bf12f84bd12f04bb12e84b912e04b512cc4b212c04af12b04a6128049a1238488121c484120c47c11ec47a11e447811d447411c84671190463118445a1164454114844e112c449112044410fc43b10e843810dc43510cc43110c042f))) else (if page < 7 then (if page < 6 then 0x16a85a91654593164459016245851610582160457f15f457b15e457815dc57615a856715945641584560157c55d1534546150454014fc53e14f453c14ec53a14e453814dc52c149451a1450511144050d143050b142850914205071418505141050213b84ed13b04eb13a84e913a04e7 else 0x1948651193c64d193064b1928649190c64218fc63318c863018bc62e18a862918a06271894624186860d183060618005ff17f85fc17ec5fa17e45f817dc5f617d45f417cc5f217b45ec177c5de17745d917545d217445cf17285c317085c116ec5b616d45b416cc5b216c45ad16b05ab) else (if page < 8 then 0x1bec6f61bc86f01bbc6ee1bb46ec1ba46e81b9c6e61b906e31b7c6de1b606d51b306cb1b186bf1af86bd1ae46b81adc6b41acc6b11aac6aa1aa06a71a7469a1a606961a546941a4c6921a3868b1a246851a1068319f067419c467019a866919a0666198065f197465a19586551950653 else (if page < 9 then 0x1e547941e4478f1e3878b1e287891e207851e107831e087811de47771dd07731da47681d8c7621d8075f1d7075a1d607561d5474f1d2c7441d0c7401cf473c1ce07341cac7201c7c71e1c7471c1c6c71a1c647181c5c7161c547141c4c7121c4470c1c2c70a1c247081c1c7041bfc6fd else 0x20a4828209c8262094824208c8222084820207c81c2064818205c8162054811204080d201c8011ff47fa1fdc7f41fc87f11fb87eb1f9c7e61f947e21f787dc1f687d81f5c7d61f547d41f4c7d21f447d01f307cb1f287c91f207c61f147c41f0c7be1eec7ba1ee47b71ec07ab1e5c796)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2448911244090e243490b241c905240490023ec8fa23e48f823dc8f223b48ec23ac8ea23a08e623948e4238c8e223848da23508d323388cd232c8bd22f08bb22e88ad22b08ab22a88a922a0899224c890222c88a2214884220c8812188860215c8562120847211883620d483420ac82a else 0x26e09b626d49b326c89ad26b09ab26a89a826949a0267c99e267499c266c99a265c996265098f262c97d25f097325c897125bc96e25b09662590962258095e256c95825589542544950253c94d24f493824bc92e24b492c24ac92a247891d247091b2468919246091724589152450913) else (if page < 13 then 0x2968a592960a51293ca4d2920a472914a442908a4028f8a3c28e8a3728cca3228c4a3028bca2e28aca2a28a4a28288ca202844a10283ca0e2834a0c2828a092820a072818a0427e89f827d09ed27b09e827949e4278c9e227849e027789db27649d8275c9d627549d427489cd27009b9 else (if page < 14 then 0x2b7cadb2b5cad32b44ace2b30ac52b0cac02af4ab82adcab52abcaab2a9caa52a8ca9b2a54a932a44a8f2a38a8d2a30a8b2a28a892a1ca862a14a8429fca7e29f4a7c29eca7929e0a7629cca7229c4a7029bca6e29b0a6b29a8a6929a0a672998a64298ca622984a60297ca5e2970a5b else 0x2facbe52f84bdd2f6cbd92f0cbc12ec4bad2eacba32e84b9b2e5cb932e3cb8b2e1cb852e04b7f2de4b752dc4b6f2db4b6b2d94b632d80b5e2d70b572d4cb4f2d34b4b2d14b412cfcb312cc0b2f2cb0b222c84b202c74b1b2c54b132c40b0e2c2cb052c0caf82bd8af12bbcaed2bacae3))) else (if page < 17 then (if page < 16 then 0x3548d49351cd3f34f4d3a34e0d3634d0d3234b8d2a3498d243488d1a3460d15344cd113414d043400cf133bcceb33a4ce63390cd63350cc132eccad32acca5327cc933244c8131fcc7d31e4c673194c63317cc5b315cc55313cc4b3114c4330f4c3930d4c333098c223044c0d302cbed else 0x3964e553944e4f391ce4338fce3d38ece1e3870e163848e0e3830e0a3808e0037c8df037b8de73770ddb3768dd73734dcc372cdc83718dc036f4dbb36e0db636ccdb136a0da6368cda1367cd9d366cd97364cd8f362cd89360cd8135d0d7335c8d6f3594d64358cd603578d59355cd54) else (if page < 18 then 0x3e8cf9f3e74f983e58f923e40f443d0cf423cfcf353cd0f333cc0f2e3ca8f283c94f233c80f193c20f073c0cef93be0ef43bc8eee3bb0ee93b5ced53b4ced13b3cec73b14ec33ad4eb33ac4ead3a6ce993a5ce933a3ce8b3a24e8739fce7b39e4e7739d4e7139b4e69399ce65398ce5d else (if page < 19 then 0x42d90b342c50b042b90ad42ad0aa42a50a742990a542890a14281087421908541f907d41f1058415d056413d04e4135044410d04240fd028409d026408d019406101740510124015004400d0003fd8ff53fd0ff13fbcfeb3fa4fdf3f68fd03f3cfcb3f24fc53f0cfc03eccfb23eb8fa4 else 0x4549151453d14d45251454511143450513b44e113544cd13144b512944a11264491121446d119445d10e443510c442910644050ff43f90f743d90f543d10f343c90ee43a90e8439d0e643910e243810de43710da434d0d1433d0cd43290c843190c543110c343050bf42f50ba42e50b8))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x484520f483920d482d208480920148011fe47f11fa47d91f347c51f047bd1ee47b11eb47a11e1477d1dd476d1d4474d1d1473d1ce472d1c747151c347091b946dd1b546cd1a9469d1a5468d19b4665197465918d463118b4625185460117e45f517c45ed17545b916c45ad160457915c else 0x4b412cb4b192c54b112c34b092c14afd2b94ad92b44ac92b04a9d2a44a8d2a24a8529a4a612964a552934a352884a192854a1128349f127449c927049912634989261498125f49612534949251494124e4931246490d242490524048e923948e1237488d221488121f4879219484d212) else (if page < 23 then 0x4d8d35c4d613574d593554d513534d3934a4d253484d193454d113424cfd33d4ced3394ce13374cd53304cb932c4cad32a4ca53274c953224c8131f4c7931d4c613164c513124c2d30a4c253084c1d3064c152ff4bf52fb4be92f94be12f64bd52ef4ba52e74b952e14b652d74b592d5 else (if page < 24 then 0x5161457514d4525145450513544350dd43550cd43150ad42a50a54275099425508d41c505d4165055414504d411504140f5015404500d3fe4ff53fc4fed3fa4fe53f84fdd3f64fd53f14fb13eb4fa93a84e9139c4e5d3944e4d38d4e293824dfd37d4dcd3724dc536a4d9d3664d95364 else 0x53914e353894d8535d4d653554d4534d4d253354cc532d4ca52dd4b452cd4b252c54af52b94a952a14a752954a4528d4a252854a0527d49e527549c526d4955249491524148f523548c522d48a522548752194855211483520948051f947c51ed47951e14675191463517545c516d45a))) else (if page < 27 then (if page < 26 then 0x56d95af56b95a75669599565d5955645587560957e55f557c55e956d559d563558155d556554854fd53954d953454c952854995245489521548151f547951d547151b544d511544150f543950d5431509541d5065411503540950153fd4fd53e54f753bd4ee53b54ec53ad4ea53a14e7 else 0x5c0d6fe5bbd6e55b7d6dc5b596d45b4d6d25b1d6c35afd6b25ac16a55a896a15a8169f5a7569c5a656985a596935a4168d5a0d67c59c967059b966c59a9666599165c59696575959655591d64258ed63a58cd62e581d5f957b95ec57995e057715da575d5d657495c657155bf56f55ba) else (if page < 28 then 0x60e583560d183160958216081818604580e60317fd5fdd7f55fcd7f05fb57e95f8d7e15f717d75f597cc5f2d7c95f117c15ef17ba5ec97965e557935e4578c5e2d7875e157745dcd76f5d8d7615d8175d5d6d7545d497515d357485d1973c5ce172b5ca97265c957245c8d71e5c7170e else (if page < 29 then 0x653d94d653194b652594064f993c64e993464cd93164b19246485920647991164058ff63f98f463bd8ec63a98e663958dc63598c262fd8a3627d8976249891624188f623188a621d88161fd87e61e587861dd87661d587461c586d61a9867619986061798596161856614184d610d83f else 0x6b31acb6b29ac96b21ac76b0dac26b05ac06af9abd6ae9ab26ac1aac6aa1aa76a89a9c6a59a816a01a7669a9a696981a5a6909a4168d9a3568cda3268b5a2367fd9f967d99ed67919e366e99a9667d98f66259856611983660997c65ed97965e196f6599965658d96265759546549950)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x6f2dbca6f25bc66f15bc46efdbbc6ee9bb86ecdbb06eb5bac6ea9ba96ea1ba66e8dba06e7db9e6e71b9b6e61b976e3db886e1db816dfdb7e6dadb696d5db516d35b476d19b436cf9b2d6cb1b2a6c9db246c45b0f6c29b026bfdaf66bc9aef6bb5aec6badaea6ba5ad96b4dad16b39acd else 0x7345cce7335ccb7329cae72b5ca77295ca1727dc9e7269c98724dc8a7221c84720dc817201c7c71d9c7571c5c66718dc62716dc5a715dc56714dc527145c4f7135c4b7125c467109c3b70b1c2a70a1c217081c1f706dbfc6fe1bf16fadbe76f99be56f91be36f81bdc6f69bd96f59bd1) else (if page < 33 then 0x772ddca76fddbe76f1dbb76e5db576d1dab764dd8e762dd897615d847605d7c75e9d7775cdd7275c1d697571d597555d4a7521d4374f9d3c748dd207471d167449d117441d0f7439d0b7429d097421d077401cfd73e9cf973e1cf573d1cf073bdcee73adce4736dcd77359cd5734dcd2 else (if page < 34 then 0x7b31ec07aedeb17abdead7aa9ea97a91e9a7a45e907a3de8c7a1de867a15e847a05e7a79e5e7879dde7679d5e7479c9e7179b9e6c79ade6a7991e637989e5f7975e5c7961e4f7935e3e78d9e3478c9e28784de127839e0d782de087815e037805e0077fddfe77f5dfc77eddf77789dd9 else 0x7eddfb07e79f9d7e61f947e49f917e41f8d7dedf777dd9f717db9f6d7dadf667d91f617d81f5e7d75f5c7d65f517d3df4d7d21f477d19f457d11f417d01f387cb9f2d7cb1f297c79f1a7c61f137c39f0b7c21f007bfdefa7bb9eea7ba5ee67b95ee37b85ee07b79edd7b71ed87b4ded2))) else (if page < 37 then (if page < 36 then 0x83020ba82da0b082b60ab82960a48276090823e0868216084820a07c81ee07781d607481c206d81b206b81aa04080ea03580ce02e809e023808a020807a01d80720178056013804200f8022004800e0018001ffc7fe1ff57fc5ff07fb5fe77f99fe47f89fe17f7dfde7f75fca7f05fbd else 0x87ea1f987e21f6877e1db87561c386fe1be86f61b986d61b486ca1b186be1ab86a61a8869e1a686921a2867e198865a195864618c860a17f85fa17d85f217885ca16e85b6169859a161858215c856e1588552153854a151853e14785121438506138849a121843e10a84220fa83b60c3) else (if page < 38 then 0x89ba26d89a62688992263898a260897e25c896e2578952252894224c892a249891a243890a24088fe23e88f623c88ee23a88e223588d223388ca23188be22e88ae22a88a62278892223887e21e887621b886a219885a2158852213884a20d8832209881e2068816203880a20187f61fb else (if page < 39 then 0x8b7e2de8b6a2d98b522d28b462d08b362ca8b262c88b162c38b062c08afe2be8aee2b88ade2b68ad22b38aca2b08abe2ae8ab62ac8aae2aa8aa62a88a9a2a58a8e2a28a8629e8a7229a8a662988a5a2958a522938a462908a3e28d8a3228b8a262858a1228189fe27b89ea27989e226f else 0x237a8db63298c563128c463108c3e30e8c3230b8c2a3098c223048c0a3018c022ff8bf62fb8be62f78bda2f48bce2f28bc62f08bbe2ee8bb62ec8baa2e98ba22e78b9a2e48b8e2e0))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2537 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 41, refAt (2496+i.val)<9083 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2537) : refAt i<9083 := by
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
      · by_cases he35_37 : i<2368
        · by_cases he35_36 : i<2304
          · have h := inPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · have h := inPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
        · by_cases he37_38 : i<2432
          · have h := inPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases he38_39 : i<2496
            · have h := inPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := inPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4029, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet) j))) (i : Nat) (iok : i<2537) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4029, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 227503938868815777 217372798213752290 40321820101021038 243968889198413078) (.w4 240595609094915106 165721212281364186 32580795458192062 356849413262479366)) (.seq (.w4 283942888581172298 94788624803497534 94086058343206126 49329986521335226) (.w4 120965372378023274 296892636073501422 298018106413096058 96626441255457066))) (.seq (.seq (.w4 122798524835106946 53948533489739674 240880550252709882 120122270299793278) (.w4 37658138262310450 154609225749043078 166002816059513154 169243682576600478)) (.seq (.w4 233276924636239758 162870106804919418 165860841683098766 104078909760150730) (.w4 33849013223754306 30328939509908806 120966656802234898 332775408383498274)))) (.seq (.seq (.seq (.w4 224409668578773690 212027501028123186 58340754981197702 54018901377093762) (.w4 56790400539887109 220757610565144114 148692104991807610 159642357263176394)) (.seq (.w4 248895813791065262 93953133519248850 148696984138747114 122798524715962666) (.w4 355896398499351966 37225815462585065 277893672066682418 355859796716495610))) (.seq (.seq (.w4 86625631555228214 108862343529040290 105906886332582906 54819117970951410) (.w4 240034901049279858 169103919891154430 227649830373368086 148692105252373986)) (.seq (.w4 356702911750154106 356845066631318942 244114178313262990 291401842548215102) (.seq (.w4 92538800879108166 93945312278813030 73679131131841770 120971196551988602) (.w4 256497789856196494 227505824548457786 96626441255459142 356702911926702210)))))) (.seq (.seq (.seq (.seq (.w4 224553511105138078 212172653742858802 166004585734018954 62111290570510342) (.w4 49331133275899650 120974383397409334 30048508464144814 25123009660649474)) (.seq (.w4 245802896172057634 104084987243339482 32591601418308162 224415324768768006) (.w4 212169591605891786 154609225749043078 332775408483375426 166010718888463034))) (.seq (.seq (.w4 280113677494717858 78604105664628654 219770330586483694 108164497449092834) (.w4 73678001511533750 49189270497068426 227505785892706590 104500237295491398)) (.seq (.w4 159676763093895087 92115471732121338 63262997858032098 154601911458399998) (.w4 166001484782311746 69177640503937946 356844972266032326 355577802240232122)))) (.seq (.seq (.seq (.w4 212169591583478470 217376401933379027 52994607457967226 212166928474770106) (.w4 119284133273315223 215968270871371514 73678881973935142 144337175831577978)) (.seq (.w4 299703992652867026 356844972014767002 119142111625291674 227511244717232838) (.w4 96626441255459142 246899625946845314 311383142823429334 21321735928611674))) (.seq (.seq (.w4 48063104512098906 161501329526817310 162905350334652278 62420741920984334) (.w4 212027492335159014 227506868145558214 166143502071563746 164031035224950334)) (.seq (.w4 49189257625018246 306853194498116282 352765035617130 274649854937858054) (.seq (.w4 41029906350670366 56651900936717654 55950373872666198 120122094268125718) (.w4 122377952774260462 169102558436723466 122513600880383886 164034612975439214))))))) (.seq (.seq (.seq (.seq (.seq (.w4 56686561158045574 92538800582762493 162912282228759802 47499935302877918) (.w4 37648203700831182 224554593613849146 154606601523894506 148692104991804766)) (.seq (.w4 40322743518859890 310256886390785026 36522527157846450 33855270080321490) (.w4 14856009814874918 9088019806359994 140392896698062762 246924711597645678))) (.seq (.seq (.w4 9218719967422358 211108411802946 211890684977291838 166145323163522954) (.w4 119983113318498366 144326666141992447 21603786686375431 342488962406224406)) (.seq (.w4 274688930609566190 14848356959322581 9218823286624698 308426212173218394) (.w4 53974156098347666 166145323222505350 144326511206278458 286900801635323218)))) (.seq (.seq (.seq (.w4 264664812101246930 274653110589398778 219627557279440554 52991338768172770) (.w4 164033947499433370 94931973618605958 313325581428133230 311389155492037954)) (.seq (.w4 53981208453519626 166145323222505350 250592630944466431 19069931824808534) (.w4 35255404555871542 336862610966382958 264664812101242130 53976728848244474))) (.seq (.seq (.w4 219627557427154258 52992382584821638 94938326097530266 7110917619128354) (.w4 96624951005220870 286614543034682710 356530852122923626 212147806215018)) (.seq (.w4 212027492597834386 56937069557350559 228631952057506670 122379675086292478) (.seq (.w4 62420664582865054 286615560871025582 115480171146846874 337000320408554914) (.w4 76492541024997942 112381777197860610 51582662539283222 49330012280129038)))))) (.seq (.seq (.seq (.seq (.w4 220753491481924210 49189270496680062 340802461742074506 226242983946691310) (.w4 212166924337750262 227505824414900502 148692105252373986 337041985947641722)) (.seq (.w4 164033208719836457 154606601590998758 47503972667295202 120973236445839370) (.w4 119284235212527494 326441517192122810 294775784106692146 306879023219671174))) (.seq (.seq (.w4 212166928602828142 17948845829756806 261002545108034918 111123137032299886) (.w4 94086058332852790 48768428394087950 56648761119409522 227651982246874530)) (.seq (.w4 217375903475107298 94931973583735330 166149600847528974 306879023219671534) (.seq (.w4 212166928602828142 100560274006710150 81284547744041766 18225876403687318) (.w4 154601043910270974 22978735582417610 24418411894080030 92545187336486990))))) (.seq (.seq (.seq (.w4 165862856012795442 48071260672430614 56651844959275426 154606601590998758) (.w4 94929242138543586 217376169878689914 37648392891079802 17381498725933242)) (.seq (.w4 336574427132133390 30328939509908418 169243678269973010 96619977392461710) (.w4 355584150238204034 234825560130561266 251013958510252566 68473605021435926))) (.seq (.seq (.w4 159670320540877146 127869970618851326 267756806182345062 99855500786469638) (.w4 49048502944205442 283939804813264646 34271027997517150 30328943773286534)) (.seq (.w4 306879207937868642 91270067320594618 154606597142547822 96626441255456094) (.seq (.w4 224416811108339842 166147079980520138 162907308752282975 157839182925858838) (.w4 283976707262448578 0 0 0))))))))
def a0 : List (Nat × Nat) := [(491,190836309744010024203824422549321161166238998519136286),(2534,188590164225544005107367451071607733698997938488410176),(2420,21375888866540876573856909978156536510430006304774),(2533,1287481447761640333862636085494218626246760608103747846362054416121862),(2433,25944475379148939764396208295246926994453666340876),(39,7012962958111158426350713679572776999897380261214345111883193176478015494),(2394,175120142840520614340355811098898260026867713032388672),(2391,104501291503755108488573436931721591642884728593702495810723774493),(2017,29394369263939765463377469266872001915126458338908942906108984790819334361531926675002659501490110494)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 34271028203298693 228777680368108662 127860023203532130 248895178045072122) (.w4 306879207937873946 211883924683301378 96626441255456094 169243678403793026)) (.seq (.w4 73681145560507754 336581028514433822 256501019914737986 356702688411717026) (.w4 310538657522032519 25826443692279090 271839464749728986 212028853985937038))) (.seq (.seq (.w4 169243682576601386 291792646877812622 222304120935877970 169243682565068678) (.w4 212550634018702 36522527421170994 164030876272368146 283376829143386526)) (.seq (.w4 140394284112872590 159670320535242650 29906791715512318 148696984144388714) (.w4 169243682576601386 283411107320240014 41588376658183349 17945105674862990)))) (.seq (.seq (.seq (.w4 336860149950121102 261002544907886450 92545187419594082 115480171078950774) (.w4 332775408385723030 356710015609932474 337001080773353774 54819431565039502)) (.seq (.w4 240029291834837790 336580818060774006 227509097313541242 27514198591315847) (.w4 258190088563000334 161497601481970198 119981300988452718 12182857505247126))) (.seq (.seq (.w4 298583375640071486 127869467864137798 224410643342630010 220894220532519626) (.w4 16967072026821530 35818788150641026 303367758631338410 112100014483907282)) (.seq (.w4 43699215642861462 212027492478160206 37084411963706778 86625725879323763) (.seq (.w4 337141526099989046 220612749871876678 110980174996382818 71427717815404930) (.w4 256504344165418362 227506868225513350 96626441255459142 224416811108339842)))))) (.seq (.seq (.seq (.seq (.w4 144332769285444298 115624927632003698 127833906670799758 72840165107638566) (.w4 63128501112084478 240879536432810030 114923027859056218 144336565803617178)) (.seq (.w4 227649830340336762 297594476541314530 148698251372864874 293342382902552442) (.w4 306879242290791602 169243678269972666 47225580538140558 309984280478154874))) (.seq (.seq (.w4 166145323222502962 92536455749344683 56226334096297222 293370986218194290) (.w4 162908648593891898 62420741920983454 212027492519446246 227649830341513926)) (.seq (.w4 224412747828102626 58342163744102638 165723110877500018 159677531912478986) (.w4 95219195281483206 122803614317749598 62463146159837802 60306157689185341)))) (.seq (.seq (.seq (.w4 94506153394503694 233135341070000658 62981522891934338 227508616238532334) (.w4 169243678162622790 58344770785974158 340237751070560386 336576609260997914)) (.seq (.w4 62462416185403290 92544993981310537 30469681265714238 211888116602053138) (.w4 212166928602833174 110980192101114943 120971196354071686 298019459250988094))) (.seq (.seq (.w4 95212649690765634 326482735811864458 120972042733424177 49048503115123478) (.w4 326442500526900986 340946948772923118 336577304786176658 337001080842162790)) (.seq (.w4 298018106494494618 52994611687264554 355577802052674802 340691604545775515) (.seq (.w4 291538418187446165 311381699460400450 272261677121086930 212027492485105302) (.w4 120967545729912962 207382986901262962 213153156156954310 199923776409900682))))))) (.seq (.seq (.seq (.seq (.seq (.w4 201894058298906214 203160635565741610 203864292944582146 225397931841230402) (.w4 206714510553716430 244542267338728137 195701471368517362 192886635699180970)) (.seq (.w4 222722888738477394 186553268329583894 183879157263307938 181205071967884378) (.w4 179093940920849426 34130286348145614 311387085317804970 7117639294457566))) (.seq (.seq (.w4 39447989542262662 18093647393784878 159673116743631902 206678007665862154) (.w4 208790422867879274 107600198825875254 208653726857630322 227507606858831170)) (.seq (.w4 63828735289006406 244819597855752262 112807563192505798 49752224800246326) (.w4 296889423522237830 175012433443626106 248055104050238298 169664228544025338)))) (.seq (.seq (.seq (.w4 288169518819775186 245943479056928034 226237013668201922 52989608036078278) (.w4 122802553468691698 98874027748559606 356701116418294610 272224501175750786)) (.seq (.w4 28221579440622938 342206933115149978 121813014347844842 166000995058393102) (.w4 65797209149315979 232714253951764022 165865832560532710 248052475475729742))) (.seq (.seq (.w4 288730579069376770 27093051024802990 32581856269762566 122796475896500846) (.w4 332775408483243910 220465350801296058 91975507248617606 67907339268458242)) (.seq (.w4 324190296973313598 226236996487808406 311664080702870214 154608925216151438) (.seq (.w4 127861951777934626 355577802294888218 256503167397334382 14858264432577886) (.w4 342484946496853930 2467624265253126 248089412093939026 36522226498470905)))))) (.seq (.seq (.seq (.seq (.w4 34552151042628986 109850615676731394 292249802123054486 212024765293726346) (.w4 220615073343148330 49331932312836226 212166924309562742 119284202020706403)) (.seq (.w4 321796535874297226 28218723457767270 71434718553374982 49189257614531406) (.w4 4442325633931550 36944585264791558 288169518640469894 127860083476731790))) (.seq (.seq (.w4 118853506054721542 71169823146650 55943433052948666 7107997204811022) (.w4 110274528870603222 104501053395635606 26678934690662822 32581856269762566)) (.seq (.w4 311666181086974574 211883924436623358 332775408483242282 63828735309187770) (.seq (.w4 144328246490103878 355577802294888210 244819593631829358 114491873138515066) (.w4 49048730577077626 212166924309562734 34410613421351190 210473418502242802))))) (.seq (.seq (.seq (.w4 25131153156282210 165869139595035682 119277312894895006 240599216910961886) (.w4 343472660074145338 49331721723384422 256500976915514742 298018106413098226)) (.seq (.w4 140389254666588458 63969090437580566 148700042101329926 244114045210961786) (.w4 24700195926643254 45672400947053946 30337984679450742 119144091736411454))) (.seq (.seq (.w4 127861625438017414 104081847459584234 330919502591493022 81811008449872082) (.w4 164032186551568502 332500869868100278 82686081273241146 343473532079113594)) (.seq (.w4 348545424573927918 299705547521335858 211888116411206870 227649830506928010) (.seq (.w4 92394236357182946 169245623847160718 127864412803766158 348546897859225267) (.w4 324642350 0 0 0))))))))
def a1 : List (Nat × Nat) := [(2114,2821372337204571957454194386317948034946785376),(2534,21376970561586989055219215222033370910898063474752),(2420,2609361433903753335640119023411020261557886982),(1762,386140152794702086785495240966245502806706825046663179),(701,21376970561586989055219215221221714171654843203648),(1709,174245343363374655781201185052691294945287),(2476,2019420737323418042690078397003555643941569761339092473790376751560579440574898110769986355331097)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 165721212281366193 140388657711620094 63967136359583282 256504958232364818) (.w4 332775408415348622 356745199982021306 18085220610022129 122379636492272670)) (.seq (.w4 62139267155305510 52991338821917618 59746184197771394 226237013668202242) (.w4 144326369498174150 212169694643032690 47359382742040578 121392554364698630))) (.seq (.seq (.w4 75614229809533226 353182941194422102 119136927509322650 112803345429366242) (.w4 246643949479725162 90430762106558526 348578289510712682 21604147245679781)) (.seq (.w4 335167275596580010 244539248165191682 218501610215905158 119980857692488846) (.w4 159675586249557918 291687904482102590 55946744673540334 7392383974052374)))) (.seq (.seq (.seq (.w4 62142114456995034 348541395928681206 115478616190816882 212027492519447962) (.w4 121393026633240874 48907774051944430 51869270027734434 246646350454915142)) (.seq (.w4 238624000180164962 48768299442968610 59753949606380902 148692105252373986) (.w4 49189257625020282 298018106413095198 12182432200170111 118573350726207314))) (.seq (.seq (.w4 68901778837933374 212166924209818014 96617903023132970 63123012252666774) (.w4 49893473334789498 48773066764387718 220053914416907622 166116058387916698)) (.seq (.w4 164037155839613990 71229911279282 154608061902693018 59746768526050786) (.seq (.w4 217370551901816578 2463818810988850 48626290662641202 298018106413095198) (.w4 356705879749103746 348572701847389086 311670630737321997 253574897270593422)))))) (.seq (.seq (.seq (.seq (.w4 86910271763719989 291689175880895806 32591365239544870 120405639531795054) (.w4 332776976047475386 122794959727037682 144326369498172806 48626290662641202)) (.seq (.w4 298018106413095198 356705879749103746 119277037938711167 86631511210264590) (.w4 122519966041051702 218501614432488762 32581856009297163 121809157556081262))) (.seq (.seq (.w4 127864412662072146 72835290457349387 313352312140267534 114915820856475898) (.w4 7255718188490446 308432766492017562 261560624288040250 120266963612145810)) (.seq (.w4 288164291890979482 238624021485914874 211883924543176774 52991338854291338) (.w4 332776976047475386 75789944345528366 90430761948874106 246646350348357026)))) (.seq (.seq (.seq (.w4 169102996464141674 355577802240235406 159638779690031214 119275573352269726) (.w4 352481855410113850 159668774664603710 264804016080225310 104358464782797562)) (.seq (.w4 218496451808659502 127860070689866578 32722327322041186 48768299442968638) (.w4 32868669809165670 121390802015289346 35262447108723306 225251017999189150))) (.seq (.seq (.w4 271560605444018070 86766540911088150 165864200266255702 256497811404164290) (.w4 298016792305536314 355577802192390842 48626290517154098 120411154161932398)) (.seq (.w4 13869117508231834 47359451199504986 121392554364698630 13904293192345498) (.seq (.w4 353182863839010229 315186477876059030 264798784980064962 122238044268595962) (.w4 166144155122599106 61153623457995898 110974629970511918 246646350366311802))))))) (.seq (.seq (.seq (.seq (.seq (.w4 121811055899383842 63691201969196314 148692104987739498 166004873315293294) (.w4 165825147286134798 115054062906186490 288724157918546342 13867708551339046)) (.seq (.w4 39900523473870370 70431054300230 311391105697251334 211883924647648474) (.w4 52991338854291338 61160594237754746 63122586789283886 49612818696832378))) (.seq (.seq (.w4 90430762105505150 246646350348357026 169102996464141674 356705879695497102) (.w4 148696438623767834 22166580960143226 68617185794392090 283094589681373626)) (.seq (.w4 25831846877791006 47084551806065858 40040680873066506 254250160421536874) (.w4 213429313909886266 226101662177625306 21322311473208499 65231836610499054)))) (.seq (.seq (.seq (.w4 162905801036604726 102810829119365214 159671497456814498 119275573301414650) (.w4 225820195846692018 311670630470451986 148695627012970382 122518497044271402)) (.seq (.w4 225994292176163434 22593338323440109 157840759025895230 119275577671485402) (.w4 60450322623692914 102810829119364534 15699997548682110 351850185425026))) (.seq (.seq (.w4 224553223265911770 225960851728176974 282817053211690202 212024662004665538) (.w4 96617902923256106 71434430887693690 49330416029992650 226945863818347894)) (.seq (.w4 127860920965728778 220044547000179554 148691100030019482 253510297742550906) (.seq (.w4 29913191228964922 164037426367993679 351635267047852794 225959103502817102) (.w4 238622355247798194 154606601440002898 104360552074120542 116603257574728946)))))) (.seq (.seq (.seq (.seq (.w4 226940701109978882 48773066764388874 212166924309562726 220053914416914710) (.w4 266458533133887386 296323917774395234 75085728664719802 164032186557861182)) (.seq (.w4 4433512219353322 308435716935974914 211886763624178322 121387700905645962) (.w4 296362370623537222 44825330317722889 22167290458210702 74666054527025178))) (.seq (.seq (.w4 166000861911124054 296437138668198158 257624978218877190 288452209176938910) (.w4 212027501160766246 121387700873793834 213432805610160198 166004937999975614)) (.seq (.w4 119277665260838919 288448824936305206 144330578540568806 165862740006078230) (.w4 115619383682208366 238625469109570114 52992382626237858 100136971470185714)))) (.seq (.seq (.seq (.w4 127861509307828790 218224327068293986 48768299442968638 212166924309562726) (.w4 92018018811846934 72833864341063781 86626026700737274 75686641806150970)) (.seq (.w4 98872902376292457 258187893893307358 109566726852121070 275779981186635942) (.w4 28640935839466526 8796387227926662 23442204262204178 164029759804997634))) (.seq (.seq (.w4 122520416893339750 73679779707292986 49189257636809862 90430762106558526) (.w4 165725107765052778 75826223963635782 210764209335503609 28226913790005814)) (.seq (.w4 127860083476726022 321835856015852570 47924132080456305 225820187315078246) (.seq (.w4 321796269304125406 75792203427684362 165718467968705178 120544478556786582) (.w4 236935171625518870 218220139422354186 92014660153839154 0))))))))
def a2 : List (Nat × Nat) := [(2534,2609493476756224249904689357951194992782934080),(1801,1250637595831779133241726981702010888566146939354490175494),(702,39280510611845300571147765193912435776279953154065),(1491,152665722147433976225796750696046177254189588012998662),(653,2477247305536843241525451015746108707121743859996120357021292197998033544251081851604863053904675120171204612)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 73679131107461685 49189236137330026 212166924296329502 96617902955110678) (.w4 121392799218995330 92017288794672022 111114143485331409 49612140287952646)) (.seq (.w4 98870329758778738 91412183543514594 159669818123814826 213992534597209175) (.w4 41034386024891698 86767305275150902 115480170917989718 298018102157970850))) (.seq (.seq (.w4 224553511134759610 303360719154644294 294775659638883154 298574656817007994) (.w4 169241548037229858 22838049590810510 7398126536691026 86625421031574654)) (.seq (.w4 99441809541631318 102819479258991702 159674237645163810 117314156487712766) (.w4 169102562824490298 104367698988829370 224416080697036026 218219950515755246)))) (.seq (.seq (.seq (.w4 120971432734824510 220052157875689794 34832539119977122 294775659494187438) (.w4 218259545774688822 246650963160795697 63692622546438842 73538776087306347)) (.seq (.w4 161503717569267958 119979462612947510 86910468421946682 44828637444777778) (.w4 36953076328110874 12178858803662742 218217115696696610 32440066505908222))) (.seq (.seq (.w4 29911589187817478 69033355250967610 218642162980821226 227511145848052610) (.w4 4575362365987962 154609388792774666 91416525736054138 356705879515138614)) (.seq (.w4 218258815848353922 86628990220702261 236933784406133974 119275096636065846) (.seq (.w4 352199969143588234 118291802520881726 165721212460670522 247775875298826298) (.w4 169238936703274350 121389268510378534 52990613193037934 332777427144874306)))))) (.seq (.seq (.seq (.seq (.w4 298022482965763982 15278106315952426 68335564846964079 1767308328114994) (.w4 119275573284901306 39908443161690978 311110785776681902 166149922970338318)) (.seq (.w4 119142111585045698 27380272913258374 101402986073753582 29628958639326602) (.w4 154606970984005722 51869270048707170 316314409284339066 117313791335011014))) (.seq (.seq (.w4 267894923828562487 223990183112410082 236658266589403195 77054730575610798) (.w4 286335348605783446 8940492079562890 31886406295421178 218213490736300898)) (.seq (.w4 121113072168409222 62700498922835862 144329101371182370 355577802160022770) (.w4 100135558578641114 48768299304029366 49752224770753894 49470741219974838)))) (.seq (.seq (.seq (.w4 2044432589070374 92821091800654490 49331326607887622 169105745408623990) (.w4 165578559418210190 119284471468631962 61856009509346926 166148888132256822)) (.seq (.w4 121248307852938658 118010327705133246 3166655851465270 355577802272607494) (.w4 61155156920705690 92959037444785602 93528502816146810 289574286497088898))) (.seq (.seq (.w4 256500547348275998 165578559254110486 119002094548789146 119282157698089486) (.w4 214977628253520994 119134861598458998 229896287217194890 37089199994804606)) (.seq (.w4 164036103470129794 33153194227467474 31886406295421850 37936829798220642) (.seq (.w4 119138031358775922 223990544060454790 49330609303520010 298016792206312822) (.w4 311663234653946698 229617930470889698 246369655909031267 303785577415378914))))))) (.seq (.seq (.seq (.seq (.seq (.w4 229621289161919166 217234938466867534 119142111605103462 73684912331887202) (.w4 110974672904850566 49049787139032442 356708817386276206 121817390962381510)) (.seq (.w4 127861608105708954 332784642589526582 39480505485663587 32722580888034666) (.w4 34974492100204510 492591964291886 211889653923513182 162869466756224906))) (.seq (.seq (.w4 166144270838864638 233984705388381091 274093214553016390 289571018219789906) (.w4 69455876864804554 49049787139032442 52429875026265454 212221067172347)) (.seq (.w4 32722911568527794 166141762527888302 122796982717715050 223847693448056122) (.w4 122512887729428702 305585101051204150 273666642697588094 86914081582030794)))) (.seq (.seq (.seq (.w4 95216051336192030 127861960479935770 148699312011676214 224133961693603706) (.w4 100138165525090914 49189257669577602 49470741219974838 169105745467611422)) (.seq (.w4 298019459502512014 103380877586435462 140385865826507570 63833816146710970) (.w4 30469668487496194 28219071306337038 244398338780889102 346291249694579826))) (.seq (.seq (.w4 144333800086635422 117308414132950918 310403091165413466 27380272665002042) (.w4 212025744383476554 99545783244757214 218221161651703158 25235272575025990)) (.seq (.w4 39480526961967618 244398338709718274 45819417665930438 264656861908370274) (.seq (.w4 211889482206349074 214977666664435078 223844102659973750 154605196899844874) (.w4 301288831434299274 122794929890595433 301222398022851706 29628958702242382)))))) (.seq (.seq (.seq (.seq (.w4 119282517453410914 229622388486115894 227924755416160646 256220055761786846) (.w4 32590222868944926 256498477246382142 223990544060452154 154606970984006410)) (.seq (.w4 90847549870377006 29628958638540146 165585607456261146 212166924368550174) (.w4 52433809300201906 274058572277550642 2324820848871494 214985844568298098))) (.seq (.seq (.w4 27380277134038922 63125481757680282 316314409284339066 29634336089641670) (.w4 25580638418309730 121809376392847001 33150105953148959 29063389028221946)) (.seq (.w4 313215010783297538 212027492435299562 27380277134037290 166000994971618694) (.seq (.w4 274333437315318834 274091264425787826 29064943578062722 165584495075729842) (.w4 63124321976389930 90847549870376886 169102996464403826 29099075652360078))))) (.seq (.seq (.seq (.w4 35818255588463157 274087360477858206 119275036430894186 312658408550498306) (.w4 311664003444974098 29628958790588642 37791917650019354 211886759295656646)) (.seq (.w4 97078735830716714 86631408070627893 244362949365927254 119276226407896922) (.w4 32300265270746734 211885359219542726 27380277134038922 63125481757680282))) (.seq (.seq (.w4 29628958638802298 226243464937407514 303506868458954790 37789615776277278) (.w4 97078735741190870 97041150453424397 52432211301565242 294502387880101658)) (.seq (.w4 148699311983235694 311671120377489274 71428993516116194 95774697744958914) (.seq (.w4 276621034499410818 226237022258399842 212166924393455654 92016227844433818) (.w4 117448996921476701 8655478221901718 130783842 0))))))))
def a3 : List (Nat × Nat) := [(1752,39549157821126466916512519942164439185),(2074,39050636458147151959036369673827532939),(2534,306288528141342345010320051336696583225408),(1883,5395462658363793904303332659413003),(1550,10668829736005284670548471961493515),(234,49760045600588446862212951461897845250384773826716238927185348125594633764875),(232,34896184058173319444275120539456145535782382796864),(1662,12706288482415029406749186338446654898959417749621784461754372),(1880,3224729817178996139275919627858345126851757629719445643275),(2055,10466040304406263044162028923650125),(653,306288029599694471142917925584467032342592),(997,228473377822051212834186384838759494146689077377442791391800835958222871857364676009976420073846215917580)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 16255671935635349 32443699804966294 310828271708733646 212166924337745926) (.w4 122512819279044886 2040790245641478 352988333932814 634253138789342)) (.seq (.w4 212025744429089766 211885341956446430 61856009542999711 273671002059250054) (.w4 264805652547705198 121675974781504146 332777427180127150 73677941648461954))) (.seq (.seq (.w4 49331545586076806 48626290486478198 276621025909213718 226237022258399842) (.w4 256499233225383974 91977006071882006 2040790245641478 76843616117402)) (.seq (.w4 634253138789334 212025744429089766 356704217474078942 96765584444725126) (.w4 159636567604398502 121113072264223570 265082759584353034 212021079921073406)))) (.seq (.seq (.seq (.w4 29769507128283434 7257495305814106 30479031435986130 144333799992918030) (.w4 117305532123780998 61716594904570707 303788884657899230 229058614074482210)) (.seq (.w4 246083099808046426 303504029629750942 112803345389127662 90427222943270338) (.w4 49049787138508138 49612818908644718 122660548949247358 49189257672856178))) (.seq (.seq (.w4 260580620387686686 332784642589532438 117307503459634390 165584495075721274) (.w4 275815011023529882 312516554357277733 637027406119978 34833600251756554)) (.seq (.w4 2045411800192990 67590324524486662 104926521450502534 8382249557492178) (.seq (.w4 121105701800185238 323626316216345586 119279838204071222 28641180812909962) (.w4 1759362502033946 112801932570598522 101403432727545210 115619585499268490)))))) (.seq (.seq (.seq (.seq (.w4 2040790245642854 154605184196092570 324190748033617186 48767075275179798) (.w4 169105745408623974 311777683879696270 306879104864026830 38078452049838946)) (.seq (.w4 275777052039382058 211883924436484186 27380277134041126 166145323233780378) (.w4 49331983710098022 169105745408623990 212172649444482286 332784642589532438))) (.seq (.seq (.w4 92685520132345242 115624262791399194 148695631268093050 356708817453131642) (.w4 164002775453864550 144335659745745458 213156454528648038 310403400368193554)) (.seq (.w4 214985354685383654 212027857644487434 29772814371592070 37541787450015834) (.w4 118861104874723445 256497674149632846 27380277083049274 271876118002344602)))) (.seq (.seq (.seq (.w4 36249268428276581 15277707658855318 271838863508443702 74662382216741906) (.w4 3166656089100730 289576644497310542 71431115366007562 53270722114947118)) (.seq (.w4 49894534191711610 169105745408624006 223852533956417422 223988430936414090) (.w4 225111039775969890 46831651347438734 306879079084661297 47358171302134658))) (.seq (.seq (.w4 162908648710145330 86767305237794014 92684000805457238 127861960282277986) (.w4 280283774265266618 165723462861528734 63124150215707190 311664673374407454)) (.seq (.w4 223990552695604598 303509230744180954 154611016847528546 332781618932556054) (.seq (.w4 212166924296329094 219763483359684474 220750180075506806 48768436716509310) (.w4 314628239483675730 122514932347246878 62003971245252887 298576507949744646))))))) (.seq (.seq (.seq (.seq (.seq (.w4 233136028225701234 256504541826980518 29909664982571330 4583926495251822) (.w4 247352696379473930 169240409811654538 64107543108854038 355577802272606610)) (.seq (.w4 143457155260289734 49056126521780070 247779122268147006 104358954589693054) (.w4 227507310568478830 115759532727011730 4583926495251822 247352696379473930))) (.seq (.seq (.w4 169240409811654538 119277243096995726 143489997881939962 104507676407302190) (.w4 339677253531796858 351983611220266 214984444152319342 227508620405578874)) (.seq (.w4 224554211185203526 52991197253931722 148699311977858846 154641790151108474) (.w4 88739790404259717 119275577590745582 62848400592143722 339821044480282606)))) (.seq (.seq (.seq (.w4 117307645151872658 339675093074117458 115765678909492602 148691787174577634) (.w4 332780266036864890 18234612366747067 16505738744496642 292241401124028902)) (.seq (.w4 14988622079524990 143486265565979706 324331433978175782 49329986569701122) (.w4 220757120907418082 36532246959298686 169245903009680762 169103920114375542))) (.seq (.seq (.w4 227649830560536462 332775408331065746 117309234284923578 16540350988456235) (.w4 136172202274004630 86208903863930194 217935533442926366 220050826322317018)) (.seq (.w4 135462407681516987 71359021360131 134203230353695298 2748463705819214) (.seq (.w4 340067327747755762 134231959662822298 308566945396761149 331085394490360290) (.w4 220753482971162042 254387118361608270 22729690656843195 136167263054398090)))))) (.seq (.seq (.seq (.seq (.w4 292245129121696838 74064585362550 211624063468278 214554762944119254) (.w4 24844262103786938 2745512763663362 220049795610384518 226942582385086110)) (.seq (.w4 112380381484754782 89440531495586314 314620551491815166 216531263909596890) (.w4 29911434498480102 169102562738117754 64108556944480142 122514932418282978))) (.seq (.seq (.w4 339639463007292634 96618242325422822 308293346578894042 107421318789797766) (.w4 104507642026069390 239610558339158686 63124257583729686 220472012210767218)) (.seq (.w4 256504941165877730 247349084491553090 164456920050505962 115765679042666754) (.seq (.w4 212166924179146210 212875485355280158 119277304434463122 220046247826106162) (.w4 313640744983268346 17249935282078390 352567431725186 120964861238248414))))) (.seq (.seq (.seq (.w4 247352602132292014 297598492398916298 86203328780640534 2464862601417414) (.w4 80996892232295143 264379012007659994 94086058557513110 494069431601646)) (.seq (.w4 306879989615232762 211883980298455690 169243678180443934 14989287720949646) (.w4 298438672805630406 35785799691600378 78677391904130 335738171217218914))) (.seq (.seq (.w4 61996760049847290 43841233054402306 327573829430870798 240873334468054946) (.w4 356146580388909510 256494147982265722 96623233077417862 297312962977536234)) (.seq (.w4 52991197253935370 212166924430018962 154610286546978590 90575403728020199) (.seq (.w4 62986741266056902 144750287277205074 169105187129336550 64108556944480142) (.w4 115759532977227234 262097981716893826 321488234 0))))))))
def a4 : List (Nat × Nat) := [(1180,694216907168202699579482303196020561477696),(1931,490979139041061760823176673287641087435089992383121610964680112402531030276260431194799448076),(332,7748197419633002167586808146673719),(1056,37388675488243953996938213990823690304),(2117,1569464771477438666595213853587096849802266068803528687646),(993,3334901878416597128445297434580928610053570109299352805393),(2304,8843757058603861270666861896859700),(953,4137893843628893238569218594709511),(1098,189337630768475637928032777421908906073233397901688849),(2233,189337630768475637928032777431580349523638578718441489),(2452,10932852674513967461337863523008624)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 314621474934564433 314343749596680006 355579739150422314 96626441255454494) (.w4 344565275099729114 84663965213199254 52989620803668034 215546727572409562)) (.seq (.w4 313916473220466198 227649830468262566 96617902870825362 90285037176326726) (.w4 59188285086567214 52989620803674842 241689624235018938 126736816316287226))) (.seq (.seq (.w4 335737411238432062 17383809351224086 30471583932286314 294784034594292138) (.w4 211883980298455690 169243678180443934 126875590931715982 8803345086064211)) (.seq (.w4 140846642810519922 119275569267412497 35819101901594915 493618477343390) (.w4 329959559008813058 27515517133727046 352907007820202 49048941042405282)))) (.seq (.seq (.seq (.w4 233132639457445242 24428487942019750 227505824468238414 115759532727015750) (.w4 212166928602831734 345197746511089194 84796258836880937 345162502029253782)) (.seq (.w4 256504941144513978 297312662262192454 52991197253935846 169106943574083358) (.w4 297353284111374222 117868636490108833 89018357729135954 61012447892809574))) (.seq (.seq (.w4 49048537341830650 100701312972685718 351845961501478 126882407348381490) (.w4 246646139899544534 91411105642783150 297314659445050262 154603079665261690)) (.seq (.w4 314342345218136950 64107543108854038 212166924430018962 246616338472702082) (.seq (.w4 267759786874571302 298020713577647678 86212563050107590 115766739671779102) (.w4 238031360107024514 51583195264523018 48772688771483150 216387666063067718)))))) (.seq (.seq (.seq (.seq (.w4 115761302470989798 86212563050107590 332775408409839390 23714972380269242) (.w4 163466603479892702 214978581550793694 168115957250593174 212027530965622798)) (.seq (.w4 158402248672715019 39061003440559890 206116303214156482 202879315210213066) (.w4 200486674825811570 203865714580592902 212027342225610502 206433057071369566))) (.seq (.seq (.w4 291124391711806025 206392654138118826 196968160304895526 194012574262171082) (.w4 191057001104872830 188945870087853350 185286579392943322 182893964779000958)) (.seq (.w4 180501350165189690 177686523086443518 175293912767599530 172619814586880866) (.seq (.w4 8803345077834518 13445908645877282 39900523213816194 308426212173218802) (.w4 211886763548680850 117871321020438410 29909346992326374 2466533215374646))))) (.seq (.seq (.seq (.w4 23398018699173082 288019963598538046 155730787684648130 118722827266791298) (.w4 32589810418919203 311381699465780442 297631069770159086 168119814004352021)) (.seq (.w4 356427939355730967 325073892262216730 164738253118580041 297596671471723542) (.w4 214977576467497634 79875662878950 208790422961455486 230181378637632270))) (.seq (.seq (.w4 335312252374553322 211888219567887062 222440773791192970 74380675388479374) (.w4 117871273764651078 206007129296930534 36388519858078377 67767108573663782)) (.seq (.w4 162064051861914838 212444233113866826 45529222835700750 258184174390018718) (.seq (.w4 118576322561639014 158401372499412814 168116051742364158 19070644805341695) (.w4 65796156790472706 162204793651922822 36526856790934730 71749617881603))))))) (.seq (.seq (.seq (.seq (.seq (.w4 162204987202405562 36526856492880382 168121325962167307 164881782607745535) (.w4 311668113648067974 36381197228251370 179516952281678862 212027500872798978)) (.seq (.w4 117869538540195166 96617902870824678 74383303910689170 71748694281522) (.w4 36944898829526478 144049249725386742 84096935109529626 70581995858102726))) (.seq (.seq (.w4 220753491619158862 120972575263103102 296893203095296034 306458511758530346) (.w4 67907412303219974 230881350783928066 48768647216963370 64107543091028718)) (.seq (.w4 227652037950643158 49752224800250178 256500547348273438 72799574403648822) (.w4 74382870101821342 73677692289486138 169102996464665978 356422067000153998)))) (.seq (.seq (.seq (.w4 151227325501477330 89301598058486179 311664385639251974 349100544696458490) (.w4 119136506651679078 64108556810786702 18085680024192482 162069973704867914)) (.seq (.w4 14857355037577622 118573346242897298 39900282800375822 119143795335299078) (.w4 227649362235430794 117315075645702994 2604195728005350 211604291136752990))) (.seq (.seq (.w4 24422980652604494 254777819939668682 144898755790184854 143204738896039966) (.w4 224271473448524878 2614022613178630 220755299832758786 120972575264677950)) (.seq (.w4 256503132989102114 117308371086153606 73678946422956362 49752224761579446) (.seq (.w4 314620143517507370 63122659865200354 169102996464665978 96617902870828942) (.w4 29910257590405522 355577802057524562 254776325197604082 291683248827605002)))))) (.seq (.seq (.seq (.seq (.w4 249465897677162574 73679710953734214 226237013668202146 121386996584616646) (.w4 288729517087232202 70383808742518 42864956919710998 285347828326797738)) (.seq (.w4 160237410959427246 212025641299022290 49189257625011998 122799933410711838) (.w4 121396342263712994 39486801926069327 26670928754049774 211886763672141830))) (.seq (.seq (.w4 121394014475720586 152208669854696183 26674506569552054 120410428406962434) (.w4 2604195750937426 212165859237209307 211323796264363047 17100461706912806)) (.seq (.w4 32447749924520742 273526957502437298 81701730754824018 72552458104671638) (.seq (.w4 119840073986546598 119142111580593074 102248033917537630 66640701873260194) (.w4 169102996465190282 336152403731617678 331964630131870614 155871460645208709))))) (.seq (.seq (.seq (.w4 23442204429193546 119979213497368578 249460310062861618 217372755283879726) (.w4 118574982575457063 72552458136257270 68899700238127054 224266053241734782)) (.seq (.w4 227646561870226070 102248033754876306 49189257669576354 226237030848595814) (.w4 336152403814847174 28393867749428118 267615961319277013 121396853569293138))) (.seq (.seq (.w4 330387659099314210 338405075441881114 213436159949472230 18084847019688742) (.w4 218642321940487246 226942346249439978 220046767550044990 101832259709507294)) (.seq (.w4 117309414677879930 65374137503261002 102248944322807970 99861814403729058) (.seq (.w4 63122660048438634 169102996464665978 96617902870828942 122803614120486778) (.w4 264202558636100834 22738469553635878 591640855726 0))))))))
def a5 : List (Nat × Nat) := [(2233,23112503755917436270588570770451273058171438760000),(2230,21376970576559911741371045181642348435197515620382),(1902,23112604133771658618328334808199650446755222347806),(1000,713258427573541839999506982234554766589964),(1098,2821350556142265169740211627213780266022142016),(1275,2832537678073718147553106692649573252090535962),(2504,12455265654447359034133604155269523360616162382008983016980486),(1640,2832537678073718293653909163027053979338604588),(189,17363322047683962594725928823546357340272823837852921811731695010649742942335109657266507520195969054),(2313,33898599925155630282127843471189483530),(201,1039030297213009479639112830792637732798883259764707081614083394866052260833705341656945290919928188925970298370674360337),(723,12907100568856220857468338709740899733132981698777908387512337),(137,982034527405292301744183443509916266701244653499320714176887861885337570371649548)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 211821372572197 45952175075033106 161919715396879622 32582874001115478) (.w4 70580604216868934 220892506777787214 337281082633558142 211888116573346606)) (.seq (.w4 49189257625013510 167554454707706142 353147689134787894 70305090712045470) (.w4 226237468969076802 72798612459295430 17384793123786046 70384063816374))) (.seq (.seq (.w4 32588916951549206 292105074716250690 119143344238960554 63123011992095122) (.w4 226237013668202422 37229809658958534 325743476552864198 212160676037806)) (.seq (.w4 45952175075033106 161919715197781254 267613641948072282 212027492512895554) (.w4 167549116061782338 308576977378711586 273390918689427962 81699106546848146)))) (.seq (.seq (.seq (.w4 144752146827905490 45389624818998182 228631058661447746 245382736678292834) (.w4 285211235446492054 284646455758618698 155449673497905102 122796999885394586)) (.seq (.w4 117309414676700282 51582147121848650 103515182274250562 280702743833544750) (.w4 117877247942396694 49189257625011942 64112400766540062 86212562942494178))) (.seq (.seq (.w4 55911127409829106 88737204831585878 241683194670681402 239607964147459078) (.w4 280140184737351506 228770529000491074 220049791315417770 240740572992053310)) (.seq (.w4 61998022861464658 63122883155789374 94086058346088494 49330012280130030) (.seq (.w4 49189270496675178 119142111681389294 227513001358856902 148691112885295430) (.w4 103550555862402530 163434787532115017 158401475749676174 28083693826151082)))))) (.seq (.seq (.seq (.seq (.w4 275637749023706482 33851027727519106 94649343486920754 40181946674251078) (.w4 49610520870192118 311522445507233138 30470591853037318 306879989695841294)) (.seq (.w4 91270067503440058 211888116499287406 224407542318042462 74386237416610030) (.w4 315014899265243034 62142582778963090 71426523814503926 64108556825336954))) (.seq (.seq (.w4 68472419569698274 353237479498491 30338487220634302 167693134902395922) (.w4 301961277361164954 315042373292985710 332781619112125854 355578424930408326)) (.seq (.w4 96618242325551426 224553511226642730 122799933349630666 301992003378810086) (.w4 263399115183426025 168115957247189074 289147061956450190 140073820402945302)))) (.seq (.seq (.seq (.w4 24707415848192242 45107732983647570 18225876456247702 298583375521587874) (.w4 169243678302994502 636838537664398 34832539147895782 70832681235980314)) (.seq (.w4 119983096265377598 242421309664074826 144049245430681622 116041578989033418) (.w4 353065681620278 62142179120579550 24700796280473374 144753525734441886))) (.seq (.seq (.w4 121533399093285534 120550483115318258 89446162177787654 45671490467335246) (.w4 49048502943942018 73678328136269834 120964934314297382 91417994778319914)) (.seq (.w4 301958996560776086 211888116366116762 86208654763431818 96626441255454494) (.seq (.w4 224553511226642730 122799933349630666 301992003378810086 89300176293267949) (.w4 159106013435725846 254805834811904378 313212266071786746 336156385201426890))))))) (.seq (.seq (.seq (.seq (.seq (.w4 211883924436624442 224553511105533834 25130568895730123 37235865407001154) (.w4 167693603192374166 40039955172758170 120964934246139154 104358954571473326)) (.seq (.w4 227508620491951482 224413473636944274 160271289685448942 159143341046567373) (.w4 160515484190711797 56401461287134382 233135027537388389 257481156989619278))) (.seq (.seq (.w4 256504855095477882 52994611687264966 247349702864079546 260964209188606666) (.w4 261706163730712826 311526070476277782 120966772569482690 99855500909287458)) (.seq (.w4 51728141667207794 49048502944206078 62981943800833918 56367166094378914) (.w4 227505824381869178 52989620803672390 169243678181886650 119277243243141006)))) (.seq (.seq (.seq (.w4 236369116552564098 63121860907697894 49328491816486958 27521504082330902) (.w4 345027317991941962 119135033657459114 224407542449772866 169243296018014770)) (.seq (.w4 236404932314077070 73260844423650553 227646523172396302 96617902870825362) (.w4 120545251759526267 119284829157785958 351987614421370 306879023247458318))) (.seq (.seq (.w4 120966772601719106 73818842225252386 233134378999941910 49048502944204222) (.w4 62981943800833918 164453557151270818 167412127926393406 160239137558696606)) (.seq (.w4 116182316471099782 169102558571072930 86208658939127674 332775408409839390) (.seq (.w4 224409505181797050 301993940398052042 104365843537143601 212166924303797626) (.w4 80996870593745355 284930026737048278 73819520937691170 48767053774392086)))))) (.seq (.seq (.seq (.seq (.w4 59182010140002054 49330514833513126 160240499200694298 119142111539955610) (.w4 86208658939122374 223705186285192990 143449566053077706 58342859649384522)) (.seq (.w4 63551284664536418 4575482431605306 328692414884678446 160233322049375550) (.w4 91411105642783150 52994379660200854 169244378261555898 324477655225964430))) (.seq (.seq (.w4 65942825549236410 228771010034731086 58343679802416474 108862339233814522) (.w4 100136649319320182 233133154892318766 227505785855089318 220471900545026450)) (.seq (.w4 96623233197217922 110699763853920030 117030130119681658 119142111741937686) (.seq (.w4 49050397026748962 62840776840120062 62137531742881842 96617902870824594) (.w4 117734714139969938 43146449144056462 215690983472433526 119981077598767010))))) (.seq (.seq (.seq (.w4 294779829846215130 49049623941285426 48768857660655358 64107732037469946) (.w4 160372998738347490 492725199905850 224409616992764770 353363123708958598)) (.seq (.w4 117026122927512677 298722489615712614 326310649378317230 220471900604924754) (.w4 4721653301188738 352241033740302 224409616992764766 49048876612130694))) (.seq (.seq (.w4 94225554545510142 223711452681020054 212166924242850506 96617902870825854) (.w4 148699311977867130 95070641080926579 266489034950905114 77620351991879666)) (.seq (.w4 88878431974657362 49049623941285426 62840776840120062 52989620778501862) (.seq (.w4 108900517220518586 95070366175666261 234964915541188154 36662195274845502) (.w4 101421510 0 0 0))))))))
def a6 : List (Nat × Nat) := [(405,184318106138909148954252663108288501106970528122315923491757539392),(735,168383899072901247797321243400583694569290782495735825),(786,152938488262285146101465274),(2238,410083660366317004166972297319235425209955259196899358),(1130,23020925736226446188291560978470915927957173313543),(1679,31335037185766717270804712851270819654679079187277516383875682956704598205203699451805708),(1118,13252943807009350596588281580898753592015607826988738105120686542498611264),(2145,192330786121729327104513923968983297147893928566456337),(1138,12856945068264235212750192414052798578493727400086039079682125),(670,105323591720739859754187571747693451961364324870604361495508156446),(2213,57902533018557745961654968587167902768039036962415475771838077494384291725329),(669,862821971888045567186523140423546496769668143854968418505218228273182),(92,168383899072901247797321243393330102758114860028395537),(773,24553314356719143996481348437222847641594414365864693178366496717784456608924059532780417724319372960207784025442830067536156268129616083589454874419207)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 99853645373969049 48765683612714430 62981943742367090 294784034594292578) (.w4 94227440063284882 311533299091446462 224415140366453370 117307855650232534)) (.seq (.w4 212166924296199290 86208658939127674 332775408409839390 337667579102694074) (.w4 124905914691166234 73825722552354178 128286148496131038 353611935584295978))) (.seq (.seq (.w4 212166924211915670 96617902870825362 127552259874691958 128286148499810194) (.w4 120972759723871814 338835117545691814 116182316634940906 169103919900592762)) (.seq (.w4 227649830560536462 148691113114929554 247349294876920506 25130568877247099) (.w4 45679238534991402 352971179893298 128567610595151382 303367183192753118)))) (.seq (.seq (.seq (.w4 121389268509860026 212027492519450734 96617902870829378 122799933410843510) (.w4 236342355591367910 58339582427463758 49330416019251226 128567623479791126)) (.seq (.w4 227509977796647590 52989620803672390 116041578989030074 262408939572797562) (.w4 41035188338527814 145039389919749446 211885419213689418 246471649617581962))) (.seq (.seq (.w4 262410078726849226 291967184731181730 121107609017978242 247349513991293566) (.w4 116041578989033710 493111912237602 353293314884450 224409616992764766)) (.seq (.w4 230921500289864394 81426917242767185 227647691423685882 120970504908375838) (.seq (.w4 86204007345883718 144862026091267554 26392705165631222 82123986026303394) (.w4 261001368178205174 117030130353245570 119840069653963358 91271952831679802)))))) (.seq (.seq (.seq (.seq (.w4 26810742989725270 76351665880368454 62981522923260202 48768587082041838) (.w4 49611994086049530 108164411359168262 59182010140525962 86204660162037534)) (.seq (.w4 309595117799414086 160093911786265889 110697080573334170 122800285598032478) (.w4 91271802506382566 273250829662755518 217376169878820986 45676262319792250))) (.seq (.seq (.w4 62981522938333826 52989620778501862 352889576950162 120970337600471902) (.w4 154603289994664510 120411772832780418 96622760576751850 36953729081580223)) (.seq (.w4 128286148494559310 83388518922784326 95071551641028514 73818842238755686) (.w4 110833501619161878 49048502944204486 62137523165267718 217372742374196882)))) (.seq (.seq (.seq (.w4 116182316635462206 355579739150425210 52992202058434962 103517140796908786) (.w4 124878264794422134 62139279802704642 90285909895224890 100701596489024898)) (.seq (.w4 294783927391947554 121389268509860990 355578424820701294 52992202058434962) (.w4 103517140796908786 212166928602176374 85190989047466618 88878431985010846))) (.seq (.seq (.w4 124914766678624631 85220189253996054 334464691984704839 75231229207447586) (.w4 244675694981876294 86208658838194082 91271828218119966 36666038323349138)) (.seq (.w4 244674724421109850 223704194178683590 26222565467296458 14989240463196706) (.seq (.w4 110693928093549242 19249775099186554 89024602569901905 68752808134641678) (.w4 228771611380744738 95077534511467270 66508670347584358 50316523365664818))))))) (.seq (.seq (.seq (.seq (.seq (.w4 82545146216253934 61011245290948730 17381803521540858 353340562408834) (.w4 62981943800823822 62143939816260446 91270067506717202 292532492623220078)) (.seq (.w4 169243656806795898 211883924647644410 227653738847212230 52992202058434962) (.w4 103517140796908786 104358941740927611 356421581902944366 126034335801216586))) (.seq (.seq (.w4 92543429744889414 217372742343794810 74390541092726130 52989620803673210) (.w4 49189257625012922 315364001852889374 214983366291954725 212021109989516406)) (.seq (.w4 40189364251034363 45810054607602646 127157628863710470 60173984396545578) (.w4 120551917330697694 126878773619531674 99575696581398078 218361808947317986)))) (.seq (.seq (.seq (.w4 314064147136190534 212028854061702010 63123712082120030 49612818696832378) (.w4 212166924309562750 292525693747897055 217372742343788182 62139198437663454)) (.seq (.w4 94086058303627050 49330154025059770 226245113976391018 169099251295265098) (.w4 64108556944480142 96626441255456898 78887503741817130 45247104675552426))) (.seq (.seq (.w4 356426478950351058 116040745779534806 216390835667799246 78919300486600718) (.w4 45958042000883989 356426479031615698 269303402447052706 78886070292519270)) (.seq (.w4 24706492358397706 346714308020994974 133777929902296734 51583019000205134) (.seq (.w4 49611994086050458 49893859936765702 99861814428501770 337285935807793218) (.w4 226945915298323578 215267589884283402 110837410149372614 216526522121389426)))))) (.seq (.seq (.seq (.seq (.w4 355576212874135326 217936538661095826 135713105798957950 45247104893913278) (.w4 272257979317946374 137997310191406410 70728574503029482 122796978423800974)) (.seq (.w4 118016903132291378 120408748975135078 216671967047260482 89440845099765582) (.w4 92115059146032834 79308875429512578 220753482905617802 49049808788985990))) (.seq (.seq (.w4 86208319482693374 337281546293677366 48768299442968686 212166924299346670) (.w4 148691112854358714 103522578338097018 273525716073879911 346716146495982058)) (.seq (.w4 92543516712701598 337281546437463486 216671962779158594 71147518513584178) (.seq (.w4 77759319940467182 79308875459529330 216526522121782666 220894224834824594) (.w4 137577532823509298 314620143517507370 96622760576620518 355577802022389218))))) (.seq (.seq (.seq (.w4 269128134463268082 4440465766950370 312939196500213766 36950056789935006) (.w4 2604195465727238 133775091125654222 14848308857116558 119981253878419230)) (.seq (.w4 131669045070990706 2612330263682530 117314779007746562 216531195188549518) (.w4 269199739022282458 118581614168573777 268460382154564967 268496025973887686))) (.seq (.seq (.w4 57212497094187989 268460352043296102 47931592618608674 238202410517863178) (.w4 92537194468547918 36946462129589694 220753491564632662 108159180220078202)) (.seq (.w4 110833024852101690 280703035872971306 49048528714275122 51582044060584726) (.seq (.w4 89440209351411394 48767461771904778 217936207931705062 216531229548681254) (.w4 103550766207277030 0 0 0))))))))
def a7 : List (Nat × Nat) := [(1854,32812716266037573441445441010340809630091850368776909994290684047428078384404673297775233217688240166),(605,4995971308494918680654826003814696953947848768),(2385,12369425853914416015941392200325761569910852595597787821116951878829604880),(1738,32812499287073249043161501732478287055326187490168141662708734698861228062412960435097727509442592806),(2509,4315514098729317605421521209057135845430263904),(2078,2832537684720142260975261857731820261634277392),(190,849322248883577115365381150302494968426965324155299340549577970524186),(2393,180203942974307692501280687232774233020574250364972141810591842438),(735,256696624565098106413670605265500121856070401432126875094689128247050449307512916593089036318)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 52990613004815229 119142111550965534 355579739150427378 53029796059353218) (.w4 115344802237458225 68471058213964698 116883397027735027 353075249270952650)) (.seq (.w4 92397706905592565 341785549907497098 212166924337749266 74383819328788802) (.w4 141516099664023682 147256586543105506 18230063979505134 310124167408714074))) (.seq (.seq (.w4 169240409738910842 32580803765409678 148973807828772335 220748144243975662) (.w4 30336047649200250 306881797802230986 327291662859968698 227649353726886590)) (.seq (.w4 332775404114872386 32587203375077610 52998515739660214 139262203734041687) (.w4 89439045634563342 48775003962410258 148975190670770186 115337912940169254)))) (.seq (.seq (.seq (.w4 303370090887318758 83249928868663754 211890276803618206 132931026822567818) (.w4 169240409741002818 332775880766986126 149256425020784710 344007594982057850)) (.seq (.w4 104078918439872046 132934385468246594 231980580020881474 85922871741587446) (.w4 146441675528142918 29913191096323322 149262261989483630 77028605341804410))) (.seq (.seq (.w4 49895951557920574 87613615601295622 218642356401276178 362278669198598) (.w4 149113389763074946 120964856968843414 303363175983678834 104366934646268090)) (.seq (.w4 84514427477888378 256498627646006698 227649830426972870 355574881508724802) (.seq (.w4 68470400983566402 49894889860080882 218360881213546614 294778361115387006) (.w4 115766950280760698 148699312136463470 355574881508727106 113652202761135215)))))) (.seq (.seq (.seq (.seq (.w4 149396033009821158 120966806989776786 353189787575326754 114492216803662970) (.w4 49331545799200906 48626290571412854 132933032572295454 341395579764286706)) (.seq (.w4 121395290168173217 45959850428792850 288025783349747814 356419151719235794) (.w4 232010270145053890 120122072763795862 256494147719865830 29911185386444678))) (.seq (.seq (.w4 100143289415828506 48770077393880442 169106106185876838 355583419903711118) (.w4 80435985700849122 45254878861660250 342204510753588330 337281941474054266)) (.seq (.w4 353188713627459830 29911185427865342 253261669447828506 89730514861885794) (.w4 100143289415829570 48770077393880442 169106106185876838 149262261974800270)))) (.seq (.seq (.seq (.w4 271385985838819194 311631435873199950 67589349705187486 18229097619334142) (.w4 5569578516808038 72569918914922 220472016778503242 226942891586951278)) (.seq (.w4 148408989393558394 47930037691419018 273953249986285718 149262472436189538) (.w4 118998015430040698 89722328631674946 50315475348948682 148971544188880778))) (.seq (.seq (.w4 49189257659490090 226236996487811202 132933032572298350 339706729904022770) (.w4 115759167852979629 169106106185885110 52991721100875662 282397408216196986)) (.seq (.w4 71285399775808014 331650513432546670 91419789843046586 68478973834759546) (.seq (.w4 227649362235432058 333796961996703810 121394834815263101 291828242595913082) (.w4 43699215643118958 148130735868937554 86063596287236546 256495067130432854))))))) (.seq (.seq (.seq (.seq (.seq (.w4 93524530123052934 238201770352772482 280705466833765910 90432454251973406) (.w4 71426141548905834 333765857840399738 332778329154719206 52991721159987910)) (.seq (.w4 354739195957454714 282393341968191634 51864524037495410 71425948287043630) (.w4 49752207565063562 333765857840399718 332783805049014854 132931095582151366))) (.seq (.seq (.w4 352874082800043490 110838694216017502 105767471687469574 102678015856282286) (.w4 52849196852781282 147818587074529858 149119716225917150 86068264898730566)) (.seq (.w4 333488025018108342 77759800988214774 48768295262687382 218642321940482742) (.w4 233282538198076230 343901108832770166 119142111609692386 74383819404415686)))) (.seq (.seq (.seq (.w4 2464875418421046 104078192348562910 212166928662204554 118294327935963062) (.w4 232962400965823974 49049190177115262 84656741253319614 148973451167078470)) (.seq (.w4 212166928457605118 118292128963694658 64250982084054502 47927628338993223) (.w4 148971544373045138 86349529425185638 285066005447510450 104358941623396090))) (.seq (.seq (.w4 120404557182733690 118292128963694658 125190314483975990 90426892206147566) (.w4 51869269959574890 169102996464665978 218637648936376206 27796509803775790)) (.seq (.w4 70384063808302 311672215320068370 148971544373036058 120970603879403642) (.seq (.w4 87336671986001266 74384231748141982 141511619763703074 105906933641447202) (.w4 218642592365741434 87366852690776774 87332166667937197 332783805136050462)))))) (.seq (.seq (.seq (.seq (.w4 132931095582151366 105176103294666210 106050248304167754 49611422855399266) (.w4 100280019672834458 271000060578565494 92396461168468206 211883924547503170)) (.seq (.w4 227646561916753802 212166928602957278 120971432595622806 132934385541390522) (.w4 34832539141347438 296643910107472302 85931032064626613 308005455840216314))) (.seq (.seq (.w4 92544925333922842 45678366922575334 32300316812705802 121395079798001006) (.w4 212027492519450734 132931026876961478 212166928532833314 343902551046325726)) (.seq (.w4 148973451167075558 13134270959656058 45960185435979794 329828227527278802) (.seq (.w4 32581495208482694 92256492477916319 91274942279912606 115342646054165778) (.w4 256498631732693686 52850983685918046 20900321339345478 265226331900806454))))) (.seq (.seq (.seq (.w4 47087133080100218 70388096238550 307864623766504730 122662120682235038) (.w4 2745147704937022 212027492391522230 125192848721380386 148698208411395246)) (.seq (.w4 149262120254514418 52994139186597954 104500962107828090 58901540386966142) (.w4 91834902761245358 48768428183853538 238059130198623602 227649830276900162))) (.seq (.seq (.w4 148382739608045022 85922871819445406 125196237373377086 169245881711273134) (.w4 212166924408790138 147567313273557122 52998515739665518 285064235920957679)) (.seq (.w4 147281783781006066 288588733427819070 2604556505390118 212165399693165058) (.seq (.w4 147564392695797642 259033906892737914 45247104685901114 281688653618816462) (.w4 121249875590841538 238205687582366474 228558938 0))))))))
def a8 : List (Nat × Nat) := [(376,306288528141342335943265723762535515619392),(2428,859440870695811506601501429442380750287716107506424226243784221655104),(2508,277693509320088088231544042209219946192913),(803,308332456780424093349603901261489877078231072819609612),(2104,2854838430251811583195756407719005912543936651),(2331,306288528141342339267922408167208003371072),(2444,1434584210149544872676361221697930918968585346431668781086),(2343,8035646593556553411000005000967260341492161153265536403111943),(2384,188590895076740524780951144082460742175873427150299270),(2107,23021159903584254838124083651244393433106651611200),(655,796703405670045960122447887953608186351247808754388539790915820664660044349161489),(1743,1853675556729335403731412896596326922025794857295095244885570507813139460628271942416072684726984423735183518433527391884927194247825187546758662524639522340894)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 92257244076514109 116044692865093774 327151217431088334 220046767550048002) (.w4 146441031175703866 54821755126613026 59744646570903242 100143289415830026)) (.seq (.w4 48626290478744954 132933032572295454 28077131100628739 312930267263738430) (.w4 92289744031253406 329541341164277901 60595294896195114 86345968937539686))) (.seq (.seq (.w4 46096086584331162 70392685208126 14848309695939062 95076864388563642) (.w4 284651081489649590 330381805819855698 149253242556058886 114491529529462882)) (.seq (.w4 280705466848839214 48767040852134686 212166924309562726 96197765017702082) (.w4 312649771655798687 115334919428837526 147291958576352674 280148237938009158)))) (.seq (.seq (.seq (.w4 238208401963028602 125187600148531290 96200801562730398 351360200140590446) (.w4 69455984431796362 54819500178082590 49752207565063562 296611160914593126)) (.seq (.w4 332781618933072930 227647425245287110 328133957497458754 140781725494093690) (.w4 24418179926265094 148407765252774466 354879719585029066 61011279658028158))) (.seq (.seq (.w4 100000649321710962 34842559494815754 69040734129818990 256500787822004774) (.w4 146444299645948614 355583278183419586 296607789433554402 332775404085252226)) (.seq (.w4 141521635883518503 146440936516816614 296614270562537154 91419497931936458) (.seq (.w4 332784642589525474 8803345086063799 211125571879190 14989635869672454) (.w4 34841786417218318 32440216682823690 308286213421728798 224412778000226186)))))) (.seq (.seq (.seq (.seq (.w4 184693144859120330 186975373418108054 189086401385403490 222863359937942594) (.w4 191197386403812374 193167676882621434 194293533841101778 195841603264779178)) (.seq (.w4 197811893743195018 226663035908068190 181058927108363802 215684450996786746) (.w4 333905775125534302 212449717817252466 54959713769295170 268880064603555378))) (.seq (.seq (.w4 49048528751893910 13722435576726478 354895388543790 30470591886852110) (.w4 14989691503184522 339960399236506130 191478513508098618 146442813554888030)) (.seq (.w4 227508998435051730 171916097079546690 170790171291097294 222440773791847142) (.w4 217093560895087110 202597779915609990 206538537151698582 37091060735612686)))) (.seq (.seq (.seq (.w4 230041787904763442 169243682557466410 147564001929402254 326591604684694638) (.w4 330666549350435366 148698208198790850 355574881623811314 111397216094954839)) (.seq (.w4 334047753770567034 96478183551737370 227505824410045338 52850459611830598) (.w4 148410303859952539 75234154094863702 91419089829038662 52991721272319098))) (.seq (.seq (.w4 148698208198797178 308434308219832871 76852029490174 14848309695947330) (.w4 122375066515219494 275494765291702854 148411343069055750 149396535503161994)) (.seq (.w4 296896093551927082 2747823532484054 48772255101950082 48634786010039674) (.seq (.w4 91415903154144630 256503124285263066 212166924296332530 147567313273557122) (.w4 296641058467292270 4855669064277465 17240757088354554 351845877219774))))))) (.seq (.seq (.seq (.seq (.seq (.w4 294783927194682326 32581495240595338 224412748016454906 103625521183003338) (.w4 253400934018385274 121395139965294710 120544834974849906 52856863575576714)) (.seq (.w4 256497639776260810 146444303940914490 147563336127156150 4442728359891090) (.w4 312939196500213766 211880840650105894 32581495240589386 243968438253560463))) (.seq (.seq (.w4 149112036824390818 333480105248493682 221454967010041142 104363773577207718) (.w4 227646561870223470 253400147824808082 299564303377436810 66648699195164766)) (.seq (.w4 73679131121879562 49752207565063562 247212302501872998 169100647106413470) (.w4 147567313273558926 247244832670158310 49049589629526129 253397996058644586)))) (.seq (.seq (.seq (.w4 102535539019817938 34555599844868098 325603002074598766 298861221495251374) (.w4 104367681881181434 169103920041758074 132931026876962702 64672696333176098)) (.seq (.w4 64532388340895670 32440830965881155 71285748998674 84376636136694738) (.w4 148416364034202974 149395092407920222 121248290464138602 332636139755739170))) (.seq (.seq (.w4 314768448850434534 148973451167074398 325603002074601710 116891604599768542) (.w4 212027492478164090 122516233619839302 17522867428825415 14848021932736770)) (.seq (.w4 4856575088993318 88181105415753866 276761016126212446 220612749791397242) (.seq (.w4 296893203097388406 247212341322783006 125190314611376202 64952324473292586) (.w4 328133957649894690 256495689719156418 355579739150427378 214000169735262338)))))) (.seq (.seq (.seq (.seq (.w4 144618543212864162 221031406181487250 159959002774179202 36953673156853890) (.w4 35119095028711442 303364756668613598 224554593377126314 226242352462239978)) (.seq (.w4 263259181027239790 119140999279218042 212166924296329094 217659542196816274) (.w4 88737737660762630 86205231433458102 355469319879198494 90575244687776653))) (.seq (.seq (.w4 89582153720464770 164312819687426366 80864534155831090 12174349072011662) (.w4 169103920105201958 167133315886680466 212166928602566670 23408455516489794)) (.seq (.w4 258184380842050878 80011738330632842 315503364817227678 281404893624205497) (.w4 349697845710101090 36667096002929069 349666582932424930 32580803924402478)))) (.seq (.seq (.seq (.w4 211886759374029502 169243669638355830 6237262214141838 166987506113249626) (.w4 6404503037483482 30047464501347602 315463305920054110 88737552762474998)) (.seq (.w4 298858687387344786 167126761915881682 74386237416610018 217657159593665287) (.w4 350263175397050886 90566079227435917 253680819625207514 315468184813905650))) (.seq (.seq (.w4 86206872259726670 169243669531789086 315501810085336974 350234867216880189) (.w4 74390609691086054 215259944877363910 169243669617378778 300270386362947470)) (.seq (.w4 73819593692355022 85782108391409010 6511727741832506 4864847441231878) (.seq (.w4 45536442928824666 17813327480422886 308149023649108366 85782099866879630) (.w4 88738639350010358 75368470835961746 37235148129112710 287019458))))))))
def a9 : List (Nat × Nat) := [(655,18636063910216212625711278480309355918796836143115),(2415,96270052249893089668224162918498564002826757051764547603054960656),(2211,152666635965098565118810973159983943278346049134239761),(376,37388736345378703117871757290119954496),(1870,12656077798514099424198016844852153430427307145532891688321041),(2484,125233881372819909637897963638009050005512),(2488,22548918897532145892900957590732868477335431864341116375580768),(2525,849334593331894496776369846926928560794790748783169851712505408651281),(609,605736844797114317692989747687104472727582),(2189,5206383206532706080067055710953110121970951859697691971240644124466391978234644574327065526252994716569139623932005084889095)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 144607844778058293 215259944877363910 52715309982485754 169243669638355154) (.w4 232434916975679374 62982270244036950 84514427573044594 52708820167493698)) (.seq (.w4 158119111493592007 14285935327780310 34552511532700298 247352606435255018) (.w4 37231918498652462 169243669638349498 257874465464326030 80999404718589262))) (.seq (.seq (.w4 17072292175874270 13307825410213134 257802734177550842 47781612141872381) (.w4 81002295231578114 161785944118467742 2606355889064282 212030425766102050)) (.seq (.w4 224129550709888902 227897380530754250 91129441629446486 89440187871201330) (.w4 257797502871079418 63264582700967669 96767728508142962 45003111916308882)))) (.seq (.seq (.seq (.w4 346571169893913149 75368470749840638 322223361127551622 224129550810547834) (.w4 256501621090223578 263252102833705670 355577802012034846 36529673214862578)) (.seq (.w4 51863390198505958 49891536325249070 49760110549730682 224125358593738102) (.w4 167554884255422686 155730237941288986 212166924296329094 27520738712587526))) (.seq (.seq (.w4 34552279894925326 213428403238797330 356419070134519066 36950061063806970) (.w4 30619768106746706 251991578884374546 15271110557630554 37938084218471174)) (.seq (.w4 308149144041363682 36944898708150158 30056818128421714 179512047236087810) (.seq (.w4 142362800639909882 211888876703125822 289999165279145294 71487625304030) (.w4 7107340086746106 2463900354159258 167414078047847246 281409699794980882)))))) (.seq (.seq (.seq (.seq (.w4 211886763632428226 3174282688042890 36943665885553306 167693147842872142) (.w4 144753611498656078 122797004192943330 105451981667112846 227928071309433214)) (.seq (.w4 90853661835599406 53272371364170562 71426523804010146 308286973674849650) (.w4 121809797308941678 223849810697322566 167130193636038942 212027492425600846))) (.seq (.seq (.w4 212166924368547078 47929701748673870 246222364132155199 292811300436515198) (.w4 63123536011533234 73677898417245122 48907782635194870 137435249273406838)) (.seq (.w4 313670947142438202 137613906945451001 214985354862600873 212022020726916114) (.seq (.w4 29772814436074690 142391250482168586 229620726361951157 249466134001555834) (.w4 105906886364826078 89722397297542634 49189244727264626 74382393374218526))))) (.seq (.seq (.seq (.w4 131664264873544215 29770177202294490 268746822093707490 289570962226613662) (.w4 119840241422373574 64113960013205522 332778328898479994 90285038015651287)) (.seq (.w4 217513999743781566 138034899714512902 120551548051982869 144756708142031862) (.w4 117307327450516814 355577802022395194 169106939468522738 220293772145137550))) (.seq (.seq (.w4 101409372850559794 49893619386484162 68329551733917050 256498279601477918) (.w4 245946236496682455 73677657943907622 49752207566112750 164317921878410614)) (.seq (.w4 271805999470153538 144049511585751750 276628284415745986 93528425547374366) (.seq (.w4 63123600456616770 73678598495602154 49330012280653806 226237013668595070) (.w4 64112396511419514 223990544113279014 74386486394820834 212166924179148038))))))) (.seq (.seq (.seq (.seq (.seq (.w4 82230274651786470 295480442092718390 216672001321802194 232607515475777582) (.w4 164878986311962621 280287459112984514 268741779617417806 110974346471080782)) (.seq (.w4 49189257625017966 64109506006292706 49612818908645442 256502909633496446) (.w4 212166924179151314 295763549157498327 49331227960484858 29773076431308150))) (.seq (.seq (.w4 256496342552615030 64113959791430034 289577538072416386 52994139186472822) (.w4 137571803408273427 137609659292259014 220362460513765749 217516744157501745)) (.seq (.w4 90708088152070190 45529794116945270 18094278495511178 145035112297071670) (.seq (.w4 155731131288195498 159139827951409038 347138565084611321 2472842476454402) (.w4 144612650670957742 145066079115874622 33143693568451089 143482863985694778))))) (.seq (.seq (.seq (.w4 212171274903692962 224131281379202950 143492523185442799 29916974939964470) (.w4 12173889697255451 18094265782575770 155871198768726730 145034880288887442)) (.seq (.w4 169106350816170410 347943112229984142 224125358881701978 160093984832688798) (.w4 115337913055908506 64112400723414246 137434536226623915 29916605562294094))) (.seq (.seq (.w4 169103919950275922 294603127401944974 271981821447444862 276627601671790178) (.w4 226237022258399842 169351375511035002 224125358700570274 137434368719788558)) (.seq (.w4 216531229471477582 137573195027521718 144759087573569518 148691113050179986) (.seq (.w4 89728986031662970 95773787217267486 355435294993746818 144790165966226914) (.w4 29206067636011829 312093070567083378 305338422779118002 27373503765088866)))))) (.seq (.seq (.seq (.seq (.w4 37930263083025794 168117834208844002 155730237941289546 100143560057363578) (.w4 212166924183340410 24287603202556754 80431476893222150 234933924078361762)) (.seq (.w4 239222125896342158 346996629161451041 35262040420195950 117031092242285062) (.w4 90426690529205942 48626311953188226 155308832929945886 117311167151279938))) (.seq (.seq (.w4 51863630688755750 118011220870630174 116041806586644546 89722105264414462) (.w4 212166924183340410 30583090980914002 32300359817429010 211880754957583354)) (.seq (.w4 232118603066054874 244400576389645458 47649005014549422 264656861912958230) (.seq (.w4 49470741219974838 239190459046631710 313220791541760090 212027492519453170) (.w4 100143559919733138 212166924183340410 223990543897396050 47048604025297122))))) (.seq (.seq (.seq (.w4 340515781194483006 80436141218792158 14535813268310238 35255172514514098) (.w4 152915874582568010 211323792097087814 116041806748129746 119699971968147198)) (.seq (.w4 29909548963005466 280287265868549382 82691102256335954 212166924183340410) (.w4 43143338644309790 3176066238579762 224133961436430394 167271261795064030))) (.seq (.seq (.w4 168112057509548622 64112396341938766 280287265868549382 82691102256335954) (.w4 212166924183340410 214977675474148515 212027857644495478 164909987560101766)) (.seq (.w4 163327304811879565 34839398242254858 297455242471346682 45252134258934802) (.seq (.w4 2040790505947138 224125358883152538 167693826447448286 167553071715521090) (.w4 116046612837506210 279160103390611946 240224610 0))))))))
def a10 : List (Nat × Nat) := [(2289,2297254459094676502372072386005135059783303198),(1831,611181362667849333108403741406012764110878),(319,1563326559598556389494006272105287900194024868032657014814),(2525,23021159899500201050335930704965286593022715756561),(2189,277691681631593883972218799474512060719121),(1011,19915257063080516352211130414879337928884549197835),(645,57902698636879704024379558498791049039116207136756321117433690987639553392670),(980,2509114261404408801618325047437141823086723102),(977,191583867641910332242975165959961464732585681228464145),(1565,745941488698207351625874578155592184201280),(644,165025975354799536701784198),(2093,919037302400955658588637437762810186778532072262374895073690835511389513678110784),(1028,23021159899500201050335935842900019955196708257809),(1194,7013023622932544714791949595977599411223201293789015874573645069190496273),(1699,1434568488592829951863241164019180857376619649254092275723),(1171,175118223727484266070198846405470347191913663101501451),(1832,155777892125949145469634771137232515415733151819640318456324251688755361648486233926938393588763969915166294592856068)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 211888116366122145 64113959762466698 289577538072416386 49331876327262710) (.w4 169097709645138450 281799507795580814 168113474663030198 137862254921977038)) (.seq (.w4 92818239793339514 49331326603690834 121814770992220690 74803858471686827) (.w4 271980021895207302 120690172626149774 93527798664470198 166986518185977482))) (.seq (.seq (.w4 49478738594697874 122796978423792998 323914233917407306 256498266707792322) (.w4 61159275645308218 118011577387386926 92958023825696082 117313383272091014)) (.seq (.w4 169098860411291074 281796376709896078 226238057353780662 305478017897533874) (.w4 305753028824989786 212027492572275354 117313383172474654 169098860411291074)))) (.seq (.seq (.seq (.w4 223990543890847630 151196570201299170 47922272563177154 313071635126387538) (.w4 71521956987902 3176066284984286 2604195728130826 323910849324978510)) (.seq (.w4 223990552737419090 92821504053418202 256497790134846290 263252102833575814) (.w4 332784642589525790 284645987682421330 49330072473246882 169097709645138450))) (.seq (.seq (.w4 229058329477224334 309419810160708978 280142997917605158 311673744366043226) (.w4 29768278850340222 160375481350166754 256498825037288078 89728985781438866)) (.seq (.w4 49330609328162862 155767690057943570 229059198033529609 93528073531235890) (.seq (.w4 49479803560075034 226237812594383498 64108556741317254 167688814336184783) (.w4 160093636902986394 29772818720165702 292806172124418503 347940084381981038)))))) (.seq (.seq (.seq (.seq (.w4 224130925159317594 134619490123088718 250026773331775314 346574614451914406) (.w4 160091193067379338 257906577894609358 100136649322336274 90706816714606638)) (.seq (.w4 256502106594943014 52998515798250182 148691113114929554 289008132734360891) (.w4 167267898895438398 121674325501214730 52707750940574686 167130180620195806))) (.seq (.seq (.w4 210057549904814514 306035762555984098 220049782632948562 169102562824490298) (.w4 18481050007705486 242991358921867802 314485732465640494 121814766562779130)) (.seq (.w4 212166928602962806 355469173680178202 49049190369403869 333621207860315902) (.seq (.w4 74383394050345278 333654961802773978 330951455932088673 45951015632175122) (.w4 288030147254886958 166995211306599102 64112392130071778 247349853147958582))))) (.seq (.seq (.seq (.w4 167127229888663098 167026689126504674 35680632268594841 45813743984517506) (.w4 256073228341543982 295763493391377130 47930673390231394 212027492391525498)) (.seq (.w4 247352705050414390 64108196076127706 224553511153764754 51163177321169946) (.w4 212166928602566202 71293590554579595 350375200748542282 303643401127664762))) (.seq (.seq (.w4 115337002434366142 284081375525906151 350372619482636494 115337324780004362) (.w4 128143044523659922 68476654526205966 169102661569021402 303221188632057742)) (.seq (.w4 148690773562301754 249990061053519738 246790279223908378 119138478047692242) (.seq (.w4 128565295743146855 2189120263130958 124908414593467286 117165559048511610) (.w4 62531557573859214 274129807594559494 83253699849029585 350403431633717142))))))) (.seq (.seq (.seq (.seq (.seq (.w4 324058759366647929 274087858739944270 224125354424861722 51863690848312166) (.w4 90706816697567278 121817549834100774 355579739150425210 263251428406527458)) (.seq (.w4 303264258622294082 92677197577396609 224129542008933606 256500641837680090) (.w4 51195531339174598 169100286577154917 294636703429400462 52434303046323430))) (.seq (.seq (.w4 246790025862782574 63123686349153918 89722397335161794 51166913996850554) (.w4 169103919906103722 86203329003984782 263254009661302002 47930514362638763)) (.seq (.w4 104216121020318994 355160309734507486 220049782632941482 169102562824490298) (.w4 169243669638355830 20900321301075854 265226331900806454 47087133080100218)))) (.seq (.seq (.seq (.w4 70388096238550 307864623766504730 122662786402165298 224553511193745286) (.w4 307899206803587998 248197546801826569 95634170701619406 48767053775178254)) (.seq (.w4 62841219197633906 85225373492250366 307868360453327550 128143778887441566) (.w4 224129550614204866 119141832455423450 64108556810916550 75231717757265234))) (.seq (.seq (.w4 128676781108039226 324057578250643106 52428560848195094 256498279703317762) (.w4 49330416021080466 318143567247903250 37929957045672162 122796978543332938)) (.seq (.w4 126884734944870478 126040009456422366 29634065420191834 49330738142714726) (.seq (.w4 336154108988951058 169106247947980166 64107543332198286 85823937276874882) (.w4 63550069410568525 49612719935523358 295065144534305582 128143783210715722)))))) (.seq (.seq (.seq (.seq (.w4 169238438421271174 169099728187627494 85184194196474258 314200357724168374) (.w4 64108556868584914 63123995583515126 95782441574271362 169104929238615418)) (.seq (.w4 75367220793739651 246790025862777218 90706816699664130 303221536530440230) (.w4 212166924408790138 148691112854366074 121254165142150458 51166394377110202))) (.seq (.seq (.w4 32302966783282066 355158982804310038 220049782632941482 169102562824490298) (.w4 52713737902954470 224129550688655594 73929133750948554 250022018737964426)) (.seq (.w4 256503296172039634 268634289563962682 50180931380119377 255829171026207642) (.seq (.w4 234406372194324877 255794080996727918 314479066866452498 47931790079230650) (.w4 169102562738113950 215261705793374610 223704018053831542 169243669638355182))))) (.seq (.seq (.seq (.w4 120543215772047246 113796835952988815 114776522183216334 73818842112002254) (.w4 55663534288997454 48767036557428106 63263436130551306 300271770358193490)) (.seq (.w4 227790254398445938 52712758780435922 75225744658078878 169243669631667770) (.w4 212166924398962002 336189306035963514 281132150357690125 336158133306067634))) (.seq (.seq (.w4 336193150129472986 75231280918765105 128150745455199698 212166924209819458) (.w4 117031580901935506 48769433187193422 128712986573610786 314204171837184286)) (.seq (.w4 117165559009840638 137860734562141210 89722328635869586 29628627957515978) (.seq (.w4 63129098120143698 289570150443452462 303229177388536518 148691113050187642) (.w4 137889171510207730 305762271622801025 3928941200438 0))))))))
def a11 : List (Nat × Nat) := [(425,5352742397786830567713845135287864146826887198),(1104,2609464885559156594990268624963142807059709969),(1870,2810200183044458136027334368715178911596019729),(2370,1575594006722522782250300511802160977276179021838916083742),(1947,37818652114950027934492003972040303635336240611332),(2489,5486565924126252164414563113414886398572462188),(2187,6957600682126250019844642793695615676933805822371541095749825626965671943),(658,168383807729048919766971890077232263118449326841528324),(2154,2810200183044458136027335918322756342187098176),(2388,849330889992508797325877634087935705099414776140384290097828779507728),(1940,21595767963451669868450399181247379583744051815746149219368976),(979,23021159899500201334297098840953559454718863409216),(914,2119556333578742121769594141802904524554033704736694329714869243086780929339020380831837029761028)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 115335207080496713 126884735204789666 74383609031626310 318141299458771034) (.w4 223849810878333770 49330738142715474 121818554970606098 212166924408790138)) (.seq (.w4 148691112854366074 271950271760112954 346567892844485462 226239058249326334) (.w4 274087858739940926 64108556724280442 100136971463761958 49330609293690346))) (.seq (.seq (.w4 137892714705652242 137854669869092413 63129098120143698 289570150443452462) (.w4 263258725788748362 212166924408790138 148691112854366074 119282887850630459)) (.seq (.w4 144611864814490050 169103640821569762 303256059471533966 169381675406403185) (.w4 224132213468368246 89722075337918186 216387970840727198 90715200453154826)))) (.seq (.seq (.seq (.w4 256497789849641386 64108556810916550 263082804798229722 220049782584190830) (.w4 67627977580910703 17808117748016126 105486426274996314 50315724507127554)) (.seq (.w4 49048502992045894 229620305458694182 217095206011607418 117308332472869262) (.w4 220047944344082406 169101257165836934 12178084702951310 158118703533989078))) (.seq (.seq (.w4 291406446501625862 224553511205018486 229507734494974666 291823474999104029) (.w4 259881030057010898 121114017069335574 350931961720672914 49613046377291034)) (.seq (.w4 62841219184133482 228916515148865098 256501088568809502 215261521247541126) (.seq (.w4 224412748016458614 119701646927403246 257768473225138750 220048000168167518) (.w4 303224083568464518 212166924179146202 62138356389548535 217370856888279246)))))) (.seq (.seq (.seq (.seq (.w4 119981283806484522 257763422277281426 52713029279877214 86208186438324938) (.w4 263258725583488798 332784642589525474 292811858821812727 303507298030526234)) (.seq (.w4 303542052831038778 250029590661635733 117171473258848150 280144810334424478) (.w4 137997262838635022 216387970997751618 254392272500889646 63122883197085330))) (.seq (.seq (.w4 73679517625943530 137572400323561974 303223855996144146 212166924209822842) (.w4 332776421933000570 263253004693341982 278282453540606082 354878018901058522)) (.seq (.w4 303361518105070970 352898181038494 120964010827917034 18095146346028390) (.w4 223427589763563594 298861221520808162 169103920037305206 86203329003984782)))) (.seq (.seq (.seq (.w4 117308229214479602 148698410033417498 14602427210865978 216249758722107229) (.w4 14569098452993402 169103919950267218 115758540579215246 303222498655280442)) (.seq (.w4 75372791469474207 169101257165836934 239012532416612754 90709509621484022) (.w4 303221506392920710 52998515798250182 115758540839782802 140781927446682938))) (.seq (.seq (.w4 32440216584127666 169244378394337710 96760486101096334 49619274093628830) (.w4 232430206207985010 217095206011345282 302272576543859086 25830154583347741)) (.seq (.w4 48062885256306026 47367572992501182 216210832950382 121108008485592270) (.seq (.w4 294923475245665634 90567621137206462 49048502944467766 300271757258721034) (.w4 227790610880731506 212027492519453070 52713737994571142 37087036367640810))))))) (.seq (.seq (.seq (.seq (.seq (.w4 159948239307083130 164318209689328702 257768743766926994 169098723045738586) (.w4 169243669617386738 64115179502245774 63512206104137858 96343828120930822)) (.seq (.w4 144614411654465170 355579739150419418 64116081476306402 314205703911215234) (.w4 256504674909619666 73678813465348498 69455876845799074 212166924183340410))) (.seq (.seq (.w4 75233776342180275 273107935916532146 89722397300694078 144616606264788346) (.w4 169106247947980166 64107543332198286 303223456539675866 75367220793741327)) (.seq (.w4 254391344795034034 49331227778811650 144610597790747154 212166924408790138) (.w4 115758540579219322 144652207302712634 128143779047610921 86206872178464994)))) (.seq (.seq (.seq (.w4 29635129506629406 273103392106155582 73678001529625226 289570150443452918) (.w4 303223331819425338 86203668220415194 212166924408790138 263286273534404474)) (.seq (.w4 92826941450297301 29769558755836954 280289317969690714 286757178855073454) (.w4 110974346690370798 93528502854813050 169102996464928130 132934385487126582))) (.seq (.seq (.w4 148836733961437274 149253100822140814 121248388371419062 121809423686903410) (.w4 99747791536327942 142360472972759161 217235432323879234 256502093595485938)) (.seq (.w4 71433129711701306 226237005078005806 311663264649121474 90706816680661058) (.seq (.w4 117309238680818378 148380519221367494 85922871819440078 99717056792829230) (.w4 149262687295440694 146446867977282802 276622456174218014 226237022258399842)))))) (.seq (.seq (.seq (.seq (.w4 141515601376780342 49330072473246542 224129615061518866 52998515845828742) (.w4 211240692979598 37084880374661230 345970974916804670 74382346234175178)) (.seq (.w4 92819983583219810 290137163503445738 48907774086154222 226236996487809546) (.w4 3168214865874626 49330115450053274 148836733828794898 115763058992942342))) (.seq (.seq (.w4 121114051352758867 148416419827878246 349532154722198502 146446868135093490) (.w4 110974483926288886 93528502854813050 169102996464928130 148836733828800566)) (.seq (.w4 132934385378858894 115760323272449338 348969246705291394 92961657351775950) (.seq (.w4 29766075652971758 148699312136457478 226239981734929234 90706816679349954) (.w4 52992206502433482 263253790755852998 33148236784445306 210624258067991758))))) (.seq (.seq (.seq (.w4 300686737226141818 36241056478208706 639879260209518 311954128401137670) (.w4 36951409707393674 211890444308120478 318143928076146570 311667486554522378)) (.seq (.w4 148971535574962242 100142675213362062 290135492732192122 148695631319339722) (.w4 263254014135439042 149365479628154746 35821090293619918 229051368287575386))) (.seq (.seq (.w4 310827043057637342 37084781545202338 88878307456655130 27380277134038922) (.w4 49470741219974838 256499233088411934 224133961412972226 148408585697695630)) (.seq (.w4 313465584382453394 84658102553477542 232014432117268426 347415019292658070) (.seq (.w4 29633060400860378 64671171857551498 141511611355958758 212027492590492794) (.w4 318143928076144770 27377498292428854 131834522 0))))))))
def a12 : List (Nat × Nat) := [(1563,328071251962842379024144493105969519222918),(300,14616566430286700594539258595834873803174175703052),(2147,7068240966168911510446836038945804952922957966161044123380283360733675654),(1870,37388675488234886942610639829756084288),(708,18635417172267249124618347144006763813113394479115),(1005,4255802102911289186794268134162584994132416470731453625725207191245473950643318545009664570998788)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 73678813332049845 114493333423459102 224129614988510586 52998515845828742) (.w4 148376816959558342 155449587580085958 53131921718975422 117304758824150762)) (.seq (.w4 290134801448248146 49331683026339886 226237005078006290 212166924307600074) (.w4 148830798139821762 634252105712666 274509456765821458 122796978454865538))) (.seq (.seq (.w4 310403091243669382 212025495259776026 323629550538628731 641618748709230) (.w4 35821266380462582 148416230643276430 37788477588055674 147563327696607198)) (.seq (.w4 350510535192420186 332777426933580826 318143928076146570 71428744544060170) (.w4 100136971437148662 90426604420663222 93528502815622506 169102996464928130)))) (.seq (.seq (.seq (.w4 148836733828800566 132934385378858894 149256644165568290 294327970458052474) (.w4 261284178799166482 271422878696149142 148418485462827098 323917905923345762)) (.seq (.w4 148972931487310734 332781618933081834 290134801448248146 100136305717217782) (.w4 90706816729679522 226236996487809546 52992206502433482 263253528762847942))) (.seq (.seq (.w4 141513505303766906 354033747345379458 278319084455796294 90427368957872786) (.w4 93528502902130466 100136546224113026 49329982215751370 169245683906844958)) (.seq (.w4 263253528703867106 256504923900937698 290668950332052166 227084784463322206) (.seq (.w4 141126588823569966 335870769995911773 36953076385257422 2463462255824810) (.w4 212027492558643198 247352705050417462 212166928602962154 34832539142652754)))))) (.seq (.seq (.seq (.seq (.w4 35431717107991534 32307691079140609 145461593794872346 212027492416294954) (.w4 46977611559410550 292983872281576429 160938233792503829 221592607789359238)) (.seq (.w4 211883924476595586 86205317454174090 29913568944917754 47500124280653738) (.w4 218873713328138 247349840476308442 46977611559409898 119277291549429745))) (.seq (.seq (.w4 237502279160890678 73678598540558342 303361161581364186 261845801581349462) (.w4 256502853855683074 227086554070062982 224413473788069662 115338119263752906)) (.seq (.w4 49894533104504034 62139305577225942 120965677364879546 121677992291568926) (.w4 307872045546151958 125049199156593690 230602074816840978 252982883168223242)))) (.seq (.seq (.seq (.w4 100135786020276270 121388933699798394 63411019832171794 169238438421534958) (.w4 119142111671163766 228493782910441358 228212767510305082 34728931689565470)) (.seq (.w4 73113681461190109 310118631357097758 269590911789893598 73818734913985358) (.w4 71145529863374434 82544025172772210 83255422111385906 228490948145514562))) (.seq (.seq (.w4 138559637221349718 131801652131991262 227084097201311098 26816927831590887) (.w4 134756911768740902 138275495102711782 138565461119012066 133915467651812558)) (.seq (.w4 312971919788803098 350369553135242997 57498769700363758 71425858094566274) (.seq (.w4 100980653326402930 312938281570208562 133921124035399458 256498094893502302) (.w4 86208676118600030 115338119175409030 119981146299998911 141092925037676086))))))) (.seq (.seq (.seq (.seq (.seq (.w4 117593101662228898 216809822499934627 18236260513323030 168678924239573410) (.w4 259878702375441094 308426207886770234 168821869647270307 187116175444607678)) (.seq (.w4 222863613340095710 191901241349838122 193590048262001810 195278863763969134) (.w4 196545462505772110 198515744394515498 199782351726515206 201893371104138210))) (.seq (.seq (.w4 203582182310876090 176279229830992798 211182822724015610 288729835960866670) (.w4 158823383274029854 216812086060849470 212027647088203654 29912658574251398)) (.seq (.w4 256497334654671186 212171274902639578 39759201609915610 89267600220946434) (.w4 143345523572279534 144186684486263046 158826703183220774 227082207626856350)))) (.seq (.seq (.seq (.w4 89721632783139666 62277831144048190 205550707448284930 208368197517252334) (.w4 209354038542276398 49752224800250838 208653559458109754 308426207920325738)) (.seq (.w4 173605011366286214 171212392457376566 51869270204547130 117311600749905274) (.w4 169664228544025338 256502948190166234 169523465406582138 158866792469960882))) (.seq (.seq (.w4 37084880322239029 227086412281614814 143940479571528966 181903755688484197) (.w4 184019864684794942 186693954275185790 222722867261674714 192605104885142822)) (.seq (.w4 195701432711058810 198938489435264462 200908281698653214 202315626519401478) (.seq (.w4 204426645896500194 206256194592379834 197952657011446686 211042085241689666) (.w4 288726103634417922 143905209508365086 174308720283685282 171634626397934406)))))) (.seq (.seq (.seq (.seq (.w4 2041554759127810 178816391666532354 211886905298721110 118155592044582530) (.w4 194714032645281158 103662512677389138 49189257614531406 169945716406160646)) (.seq (.w4 207946427398689494 230182542573508386 49894740537841470 227368346873431430) (.w4 290837711452710202 299985661036270278 28047205054879530 493433786934810))) (.seq (.seq (.w4 27972956685271042 151365705170489577 288023966741241790 142497834390979354) (.w4 210196208565555542 49332065305826082 49191448203567086 302378198253374130)) (.seq (.w4 312938960351729950 256497819993967842 118156051601625798 355574323098880402) (.seq (.w4 92227790206215410 309984254737192882 302519343919858178 212027492393617382) (.w4 308144805943774470 133920965216240978 36950520745755550 95782441569912807))))) (.seq (.seq (.seq (.w4 277748519249185566 270853520553084902 256503622656926558 86208676118600018) (.w4 332784642483357470 83114207923446463 45256124351319578 308437082735447598)) (.seq (.w4 126175099063438930 49330089620868578 49191448203567086 302378198253374130) (.w4 256503227521243422 118156051601625798 116041578934372754 54539262162143207))) (.seq (.seq (.w4 123920958587083278 228072072960874502 172370869640698166 312935064611790881) (.w4 355583420018787290 80433903460451291 74382328906975722 309843602138172730)) (.seq (.w4 312934708097909450 313216415238263302 116039452894364570 145316595812208034) (.seq (.w4 252978656828522514 66499526285008182 303362394260179742 121388190433871234) (.w4 288590434 0 0 0))))))))
def a13 : List (Nat × Nat) := [(2526,4564047300809922519814770258411584),(1002,49328490427432082547855498183739456847124625686552),(450,2698696459544127864151527282447222952002732109),(758,18447879117171534479561),(1022,386140061986079885708829680284392600442672189861363718),(198,518624224692165441964265480611228704407562),(1224,557133773322088188628351696912),(246,188589341896696119098078200148060616258833542990594112),(2223,22499768827755054193005241832271413716016499397567507086180390),(2201,92578637342728528698795814838915058471250482670534648590935099130974407832170245514558193759706695621197518832615579370643570722)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 218081519555775069 224548597838978322 169238438420879594 211888116497324918) (.w4 227227149770364810 227368342569687378 309870721424234838 297455933977329909)) (.seq (.w4 211886763405148362 285772423582417822 295627819666049338 9219686625120850) (.w4 311663170187362450 219065831569425786 302378198253372790 32589883547916574))) (.seq (.seq (.w4 156012649221914694 116042493859532630 212166924207066318 306845081226123574) (.w4 922673040785618 80996870782914326 138416627892031322 328805837471026506)) (.seq (.w4 138277054313333242 295763944244584378 46091727392804642 211821372572142) (.w4 9359045123571734 8514899374833946 119981077623668874 284362803449897854)))) (.seq (.seq (.seq (.w4 295199637130774134 138415395029582750 302941466050367330 228493778484404258) (.w4 64108556825860406 287598657449396199 289433549052382438 71148059830460490)) (.seq (.w4 169103919869141606 118159972920661902 34728931919202706 67491723888494133) (.w4 227227647911070038 309871034986076506 89300373830698549 117593105885897318))) (.seq (.seq (.w4 35261828669081666 18089394223546886 37935842175158246 142923719196999750) (.w4 29632081231811270 55910139543227654 309836305845389562 117623625892698426)) (.seq (.w4 117590756666708157 28083990406568394 223990187538186310 9395354890994506) (.seq (.w4 142785958084284349 86209539470852362 49331227824554826 67907592677426550) (.w4 49048730576553322 169241990361187694 9395354974230754 285911869274793289)))))) (.seq (.seq (.seq (.seq (.w4 151794170982375970 28083990406571714 120964775540621382 349068483781007190) (.w4 141797385484436534 214978684603138314 40181946651181290 72269293880290)) (.seq (.w4 67907553971339274 82685200753428066 30329845825210870 49329977920389986) (.w4 121111294132166638 96336311915578734 226244740381478254 211888116576231498))) (.seq (.seq (.w4 118156051561518986 223990543922694546 29631716170732234 71181526043659682) (.w4 101123585543577101 121387198509164146 256498313930809830 224129619394763062)) (.seq (.w4 28226040820504462 121254776144199682 277748519249190414 310403091243271218) (.w4 2040790226633754 71147969552515850 212027501109382350 223990543922698550)))) (.seq (.seq (.seq (.w4 267860796919584994 308999817940501282 36953063443858482 27373503765086474) (.w4 270854465445893974 256496243903111586 86212563064002442 223990543922701554)) (.seq (.w4 29631716170732234 285771306651321306 295627819593829874 124767638428388858) (.w4 45675875651751434 82683289441469410 49329419557209554 121111294132166638))) (.seq (.seq (.w4 121389775320581494 299990832190005650 169102562824494202 86205317454174094) (.w4 126350621478946590 234681426238703353 228072072808044958 216390496233786654)) (.seq (.w4 346848113447049631 39480569893162302 305761584625556842 37929747398722586) (.seq (.w4 230742906876792266 126317064987804426 211883924523125966 224129615112640730) (.w4 126347984375060366 346288294703735501 313211346941190642 27377236203343306))))))) (.seq (.seq (.seq (.seq (.seq (.w4 169384608947443542 126320728681291282 211888116324435942 86212563064002442) (.w4 223990543922701554 212162822613832394 121529387503355879 42863642659328238)) (.seq (.w4 295621188230382270 156720348117272642 37225832336892115 156570531232551122) (.w4 211603600629239766 34974659773405046 361131816714734 52426894156562446))) (.seq (.seq (.w4 287598562868527966 96336311983088146 226244740381478254 211888116576231498) (.w4 118156051561518986 223990543922694546 122799933461959370 287635783134153958)) (.seq (.w4 214985354862600873 210198274507609994 82234719838470922 118854314379643182) (.w4 155454123022290682 289711824222887638 142365527948857126 2187845628661190)))) (.seq (.seq (.seq (.w4 131946564455438750 216531238139793258 256497618130509806 86208641744836486) (.w4 224129615112640730 57354509281105806 119978930043951714 9641448077599250)) (.seq (.w4 90283113896281718 29766075698846974 138700585084848222 212027492410003114) (.w4 216249982215985502 169378402802538502 304739817244530914 131386526482763070))) (.seq (.seq (.w4 255088001386356778 38633374735868434 213148062160323462 310396541305683970) (.w4 214977576499872726 212027492519450798 216531461483597086 29766814354053134)) (.seq (.w4 224129619200901210 346709823274456974 228212797455927970 123084492307210503) (.seq (.w4 121392644544335310 297450187119206102 121251760777272574 302945709507156382) (.w4 71151577398846302 223849810878337738 256496703254758362 211886763692068154)))))) (.seq (.seq (.seq (.seq (.w4 227368342569817994 122234057385682810 48769244232886014 59041311520923634) (.w4 166714329035245982 136870813252525178 52709936782445958 2472026700582178)) (.seq (.w4 212166928548954962 100103093963395374 218080458497264670 116462923815394578) (.w4 169238438503845154 227227149851762990 166566994468345874 227084346247545682))) (.seq (.seq (.w4 300547232352996591 68892901387208990 116328938109471134 154744474310611586) (.w4 122797176039345970 157952944768620622 242991049794848638 286472323704102886)) (.seq (.w4 104224783871578746 337421871476837574 119143511833909330 216953454908479838) (.seq (.w4 118156090271275326 116603532485397922 49189257672853250 48768857676908426) (.w4 108159094210233702 288589124078863754 166563945139479194 212280908383058))))) (.seq (.seq (.seq (.w4 169104967921509010 154747339053799310 227084114596400506 110411442647439238) (.w4 98454920606058134 28080799012293922 94793542446285602 49338001069113346)) (.seq (.w4 96336312112325182 290840923959266670 29906791545905486 154747343267372154) (.w4 36947999507550002 116499203556577918 93809324996101665 63411633948140310))) (.seq (.seq (.w4 216813035147041914 144471208796556574 52426666630120474 212166928605318710) (.w4 314481622453224519 164180345445360406 228072927493556638 144471754223327550)) (.seq (.w4 128002697876931610 38533362258090294 252978485131152157 86907334186047542) (.seq (.w4 227228502563426946 52426666602469394 54220293347675702 49330162825501638) (.w4 52425889296614774 122797012794672922 228493787165566194 108501330))))))))
def a14 : List (Nat × Nat) := [(2333,34713830968140742582777274085603868869437029449739),(2201,174443974025187233128933559198010946731115343821064095681928544296),(1650,911162559004888583533458956305),(835,12369358498483904640896874728917381077597476258779768717421499494756253736),(1007,4305799101479601088844509061572808790925195284455723955238548730191653766482196680682883441205265),(1639,68009493813731468338421905),(2058,296760454152117913215434631927942009200651),(2113,91057310632115062042423556538774028384),(246,2810200183044316159160110356629788711428096064),(827,866191964769371592075317761401900910920409127022401645781951133057088)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 227080996298231021 109144770965120890 118298988118745350 256503193048261306) (.w4 38533504046012302 68898252713953565 219062910900963742 270011681356448542)) (.seq (.w4 82686330286572322 49338000873688986 259881184779110166 120966811443201398) (.w4 299990832190000506 256494985210430534 228212797560263366 144468026209145134))) (.seq (.seq (.w4 63444352961020954 218081815721609821 329860104941542522 329828025897784009) (.w4 116462206616012570 34695967932884210 44793261159422262 316027423853445834)) (.seq (.w4 105906023247708170 93383027979002286 227228502730678258 63438417372583954) (.w4 234681709670893109 68471431899187490 56511034638930490 25122395515193090)))) (.seq (.seq (.seq (.w4 49331245160140114 101122984244741370 36663041540685834 59189109948222842) (.w4 308005928261061298 169238438420748522 169102562824494202 154744474283349902)) (.seq (.w4 122798541714165554 115198721715540602 76211855039240502 59322953831090454) (.w4 328377556260424094 285772402930679870 9219686575182270 72892136095890))) (.seq (.seq (.w4 259881184714891930 226239217053140342 166705361270022218 256497609540440698) (.w4 136871929939694278 227085020689662878 49331545752898783 218082803549406966)) (.seq (.w4 216813035274968338 236229332588594835 35818165403321594 118995636061282866) (.seq (.w4 105211123166415754 49331721727974162 40887880549728394 101120368600745234) (.w4 2472043880457170 277745448301953026 30329846014873498 63828155412579170)))))) (.seq (.seq (.seq (.seq (.w4 294784034646591258 169243652511834422 119142111579545902 212027492478166258) (.w4 136871929954769234 227085012120306590 161610959733335930 159812239183520898)) (.seq (.w4 119277313022299518 9218823257923202 72892136104134 49331244892365466) (.w4 50041825996382782 118291811138340214 299428728413821214 166284879452507502))) (.seq (.seq (.w4 144472114920885486 169106247853215538 34702642325952398 73115523997797615) (.w4 86908579747405774 151085333842560926 289296561017523602 256494147715668214)) (.seq (.w4 122800294140513594 36944585005796742 250162540454580534 286480806240133082) (.w4 228494560306075730 227086558365817146 96343965615069502 73677748282662986)))) (.seq (.seq (.seq (.w4 114491873178487582 108159854370817402 169102996465190282 142221706854994634) (.w4 284221365698861135 68612177812589622 151085333874281706 349100544850464146)) (.seq (.w4 2463763101589534 36950271574483738 214980853671592862 71242802594934) (.w4 114493041401724942 30470583273065714 49760067355739530 121389775320581494))) (.seq (.seq (.w4 256503227521243422 169102562824490298 227368342569818426 224129615112640730) (.w4 29628958707357582 134476660912724047 135322816754550946 45107733010389826)) (.seq (.w4 100842501648752690 275642456247837378 37789121577557718 634179871640954) (.seq (.w4 244391505375205342 307732004014726262 36944585003696190 137152760596206286) (.w4 29631922321823758 211886763621027206 224131285854787466 25122141165292962))))))) (.seq (.seq (.seq (.seq (.seq (.w4 155026954073080866 214982962553229258 274799594673996770 30472898455339022) (.w4 49196709620286842 290840923959266670 212027492519453006 282994834837803718)) (.seq (.w4 49332151205169441 86627010127398138 136031258905353334 289712464251913234) (.w4 216531556003283790 27374435973011470 212168603588821054 212027857561395910))) (.seq (.seq (.w4 256392597610502022 121249050918197213 48768621647175382 53833757941499250) (.w4 123639835631618146 27377631517416566 133634258998070474 282959371222847290)) (.seq (.w4 211888116411209806 228072072916703114 169243665396206878 82091822176213218) (.w4 307443687085903186 153656567555625230 155165733151116445 151083787689074682)))) (.seq (.seq (.seq (.w4 28083994435715586 155026601885762586 121111294046572490 34974659582034154) (.w4 270011681084736302 100138216921169930 30470592088836398 118291811084731770)) (.seq (.w4 96344532483514898 290840923959266670 212027492519453006 228212767510303430) (.w4 224129615112640730 355574323243063182 155061081908520178 297459262349318565))) (.seq (.seq (.w4 101121390862600866 310825303708344022 169378694690046014 217936186288311962) (.w4 212169591301148982 224131285854787466 355574323147642958 57354491977770226)) (.seq (.w4 90290350942389878 15414004140679402 312515034034542442 121527957222523326) (.seq (.w4 35123475895353362 212024662097331166 216390487776106846 2182425478893366) (.w4 62705600298454682 100137645967091326 29766075544934651 27378606391892186)))))) (.seq (.seq (.seq (.seq (.w4 130012729740169934 295204310055323169 121390050223917154 224970380616212182) (.w4 282959371222847290 224129615107920182 34695345173502174 355579739302861946)) (.seq (.w4 157558085802820571 119275577590750398 309978701394812926 310015977295518582) (.w4 140809658861030957 118152791723541914 308293131737468154 304170437724936070))) (.seq (.seq (.w4 214415103374067342 127019528170707234 96760719352335842 254386036098927990) (.w4 89722672213066630 230599437720551434 50878189313395294 224556010870343194)) (.seq (.w4 49613669118843114 247351300531757102 256502905390964902 227227648026417038) (.seq (.w4 228212767499819346 50915319082846610 58061977146427901 288164102909923062) (.w4 245947532351999710 89580908200658366 922199482539070 4574086486628194))))) (.seq (.seq (.seq (.w4 34833582782742530 39617609451608819 265508116022895242 265540173646075870) (.w4 133921476439382769 14848308806127350 49049533972415158 352370054071910)) (.seq (.w4 37084880332194782 212024730827427574 133918289382279570 58059382967566406) (.w4 4404591165116066 18094158420443142 117168071599784990 269731159678590446))) (.seq (.seq (.w4 49049752826742370 100841492091569514 169384110876986170 2463818839688818) (.w4 172340096342232930 50885847080308446 228493778615737466 86208676118600018)) (.seq (.w4 140914964028000030 12181693482862842 291404896112935418 291432229371318986) (.seq (.w4 291371069968163269 165016245040125850 121248299165098438 31744066869858774) (.w4 89722672213065858 34834033873977354 303360646226844058 160694958189905434))))))))
def a15 : List (Nat × Nat) := [(273,105324947685054382310574722996667561444461168670995058318588911628),(2343,42540407589476339816635675200921419872),(450,849337472613339849495365101753988671456665832368355482746859188142109),(420,42540407589476339816635674651165605984),(246,343042014531700121708233480854745641451584),(2202,184309216536816493591213214758227343684377209238304042079736143889),(358,258927852432505253133453938686952238624783406467399709),(1608,344404805960413205623483868635448749457546),(1724,265658250349666894512759815348837181477617100084314123),(1886,32337998574838863375773350358305197457154496503819),(361,1551053870981287408263356202207904471266696918547846242368),(2161,133595638178369848692957323),(1141,93081969491489112490687344612540481165057194457718393912990159940828732559556622044153118475444823671535598672951024058986897415)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 145318305261359573 169245675278634362 282539482466556790 212169591569981474) (.w4 216813061017508190 64108556825860406 27660084644383962 214977847259241442)) (.seq (.w4 71328701555262 270290042213695750 48767053781601058 121394654412082118) (.w4 217935533526292366 99012227046613159 101121390862601154 135600718480613078))) (.seq (.seq (.w4 269586320482832162 58203629697704830 121254354996103682 270853524805320774) (.w4 131804873479885602 115758137066070434 228495140003055390 50918750913501522)) (.seq (.w4 163045168424354373 248616426124153402 106897920167320950 112802795629905802) (.w4 93098503575504234 497402440911454 18235149102422070 288163698964499774)))) (.seq (.seq (.seq (.w4 298584518160881878 116887649071341998 227227149851763090 136871929944152082) (.w4 166424989933572106 227083444457376978 119978857007717787 74246668067344882)) (.seq (.w4 3702982400741386 3768307685720090 70439329895748153 102810829109272414) (.w4 265474710765374774 159808549768207090 245938874864705374 71425858039775494))) (.seq (.seq (.w4 49197164646957058 311672043723492718 63833245045560010 114917246879206690) (.w4 212166924296330362 117308401080930606 227084346247545682 164172082137701787)) (.seq (.w4 41025602885190366 81280875490251386 265365621794212074 21465493016611518) (.seq (.w4 57493336386113434 157980354065401390 49901083982364686 119275577625347434) (.w4 223568327371326434 93382164731864102 169238936711274790 319553626531630330)))))) (.seq (.seq (.seq (.seq (.w4 228072034302106746 136871929954637842 266630876309950474 49331544742135206) (.w4 226238409532447142 62707345165459530 256502209621200162 136871929939694278)) (.seq (.w4 266669286038376458 21748230739792409 118150197376647798 106619411704025482) (.w4 161637432880336082 96761844379624578 119277308560220950 54262090982038918))) (.seq (.seq (.w4 63124081490331130 48767062332082974 93661324647269754 351845955340886) (.w4 120964934277994550 169246465788942550 228493787246960942 227368029047560506)) (.seq (.w4 136871929954769238 227083843782903578 290836916923310979 266631078021505922) (.w4 212166924337745274 227081490226548530 63973982701788571 49331545785437474)))) (.seq (.seq (.seq (.w4 299985042453107402 256502209601806322 144471208796559246 169209783475963302) (.w4 278176427074330934 319864655172805462 93241646447140833 105767458802566530)) (.seq (.w4 100102385294842194 287740881124001146 62701396737203926 136875344395969410) (.w4 227086897694705062 37093812590582102 3175907247722242 27380272827924538))) (.seq (.seq (.w4 169383981969507146 223990183283333346 2182563082837403 214984650392931762) (.w4 223849445710436642 27379856176388318 29631716170732238 123075794957147547)) (.seq (.w4 121114038652960770 100142954361851138 37789130213361010 277752217264261942) (.seq (.w4 228071570275638682 228212776099321878 121252388099135710 210194069585862162) (.w4 256497605407740622 266668830933193418 354456343136110901 216528158566190714))))))) (.seq (.seq (.seq (.seq (.seq (.w4 102112304243969643 57352285339585066 15411251264949866 122380654364003634) (.w4 32440212546200242 228212767510700714 27380045198725834 306878572256494378)) (.seq (.w4 223844046824080230 121667655321851782 29344674942229586 34832539141344570) (.w4 224129619394762718 121392919344387982 131382141487186383 97182296154906114))) (.seq (.seq (.w4 90284587032316418 280850636740561862 16259206558976094 29766075658472834) (.w4 64114191723340194 230746020693740762 352713479099082 210195143468188638)) (.seq (.w4 212027501079237326 82975565448452318 295206290035248566 124345326981030570) (.w4 121392644530572742 223990544060454790 230748357277328222 86203668227493238)))) (.seq (.seq (.seq (.w4 289431813821372246 224129615142915290 284333482578220942 115758540766514274) (.w4 308990596671905683 27379856046497502 138841649024142790 99012398731042706)) (.seq (.w4 100137955178912830 100980653326666230 280850134338046778 169381267545726362) (.w4 289435889934736914 256496703254760666 227086558365816714 169243665400273214))) (.seq (.seq (.w4 355574323086563554 19881127859135730 152070517632074354 68611791401715666) (.w4 211746000264694634 151082825798422727 142219490659471538 115481669793419570)) (.seq (.w4 40181169547447714 245946906521568226 100134737997275930 63967136291685826) (.seq (.w4 302375999145837398 96337707780481554 290840923959266670 212027492519453006) (.w4 223990544074478278 64112400817787594 355574323086558026 96765288116757746)))))) (.seq (.seq (.seq (.seq (.w4 82509301470661826 86631541424589954 33145218362576666 216528231587586534) (.w4 27380092443760646 31742778496062158 30619768925913098 133636805788631058)) (.seq (.w4 211887120073037706 119282526902067995 119985943761716670 117164227606414706) (.w4 269304793947507890 104219453818604702 122655373350996670 306880187162108698))) (.seq (.seq (.w4 9499920078933742 637027600368670 34833600251756554 212027492393621470) (.w4 29630406205577434 27377455134084822 316208426834268878 117171748205823493)) (.seq (.w4 121253032089030074 227086897668627982 224129619224498890 114948926360721294) (.seq (.w4 136025426111437749 33673530571167754 15271007509873878 99716614404643834) (.w4 62702324194024438 34132347877132058 633325173801790 49338009753291054))))) (.seq (.seq (.seq (.w4 222297948826436622 2182266735107798 302378571925361358 212027501109379914) (.w4 223846581065947158 34693343719004382 302411634771044218 121389775493079189)) (.seq (.w4 256503227521243422 228212767499819346 137293120224665411 293549867153431942) (.w4 119979454253174509 118291811033488206 7248970766950550 30617660350340878))) (.seq (.seq (.w4 102108107974837126 635494146705962 35115500186959882 214979741229450206) (.w4 121389251503917922 133637175320582022 135989774720499774 270153866013247770)) (.seq (.w4 99013012902448218 216531590336546582 269837486983682062 121114051342043550) (.seq (.w4 123644933736693850 15137816305272566 105912731967360750 101121390846348062) (.w4 27375617144723630 133634258998070486 64115153945300790 59740874))))))))
def a16 : List (Nat × Nat) := [(26,673473536477314699791423381516),(2272,2821373700992860708723105479979334134735306829),(662,10080984043823663033881451358732384),(361,23112503751833548899901892655380300701173939806272),(115,7013026993337254309250550222742530493566144042246919225484050382507450385),(2020,82421222884637726029450405813509546143),(1073,320295759526027526708709348979739256425379961254420505),(453,631425892895574718406259368083),(485,8965451500508813210941939329269818),(2000,23112503751833549244702855917089871134087080312896),(455,31459367987459827655673999276882481140311818386058666714529615016344930128648057758203908)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 223849810878334749 332781618826380710 216953313120425866 320917717936576830) (.w4 89264305953770202 119983517108477246 308014711398276170 161075182881670482)) (.seq (.w4 211881201703391710 45675789792122762 34832539109622898 65905138442379694) (.w4 75935006828726102 127307845293641090 353893135519522838 36944576432908030))) (.seq (.seq (.w4 157559558966677018 121248299050665382 34840386228125706 82685200763520582) (.w4 49612720149301294 121388190444619130 230601224468105834 218081519552497002)) (.seq (.w4 288309693733215822 58342515982801134 290560093272212954 169102562824490298) (.w4 228072034317309838 118156060205455378 77870874229278482 261708719106624642)))) (.seq (.seq (.seq (.w4 269023847267108670 45114141169747070 84512872537326706 134757130827663426) (.w4 308014711598553054 212027492489700526 29907843829143566 77870376061699410)) (.seq (.w4 261703724059659394 269023847267108670 136312033550345678 118152662958542682) (.w4 138416782435620866 77198649562335586 121671280291028958 45107733021533998))) (.seq (.seq (.w4 102108430200544482 28078436801251494 89583107284469106 77484506703798742) (.w4 118016211633113442 216531225132205842 29907843907393550 302941672124781346)) (.seq (.w4 60413932541251422 49050676264240838 210762620132328222 18092848343750498) (.seq (.w4 45248547834892022 70375202423586 2049925932065426 209915133085030322) (.w4 211886763495201478 63687314920904586 133918328178674066 47926374000296986)))))) (.seq (.seq (.seq (.seq (.w4 257483459328544610 227087765349139418 302524041590187898 60420800027105454) (.w4 118010963373787866 330391847608682651 121254578322476790 89722015048599274)) (.seq (.w4 342211679148115322 138557184742589778 302941667909899042 257485834364983302) (.w4 211886763621027206 227368342569817994 34693734462334842 55915826275486098))) (.seq (.seq (.w4 117729144687494990 4019833949585914 4580786840341818 168255389246455923) (.w4 24562439121476154 212303457100438294 308004072757198962 31737289476088742)) (.seq (.w4 96758575917498602 356982948433270 34840558026819302 73678001547576902) (.w4 49330012318540206 121388190444620818 230601224468236906 218081519552497002)))) (.seq (.seq (.seq (.w4 288309693733215822 169238438266869994 290556111910281518 169102562824494202) (.w4 228072034317309838 228212776099321874 63687314920905050 259033907075320210)) (.seq (.w4 45247104685901114 352762734412505018 107034147793476830 106047194317260162) (.w4 121395783988612026 216953454908479370 138422288594442558 135604115654905566))) (.seq (.seq (.w4 322788869599762742 101121390867975042 42858261123243734 134764831798527674) (.w4 239051143361923418 121248097201882570 116187805583477254 230743327798003806)) (.seq (.w4 215264596528795486 256501930438760450 63687315142023478 257524574848615386) (.seq (.w4 48767320249016461 244259203295420482 332781618874358934 355579880924451526) (.w4 257515478086913310 161641826546031745 232851645827325002 196405193171342842))))))) (.seq (.seq (.seq (.seq (.seq (.w4 195138624493000218 193449834760836682 191761032143771254 190494459171641010) (.w4 189931569377253094 187679799596619542 185850233720870702 184442876015875906)) (.seq (.w4 183316980402821522 182048951437165774 221315234765281018 51305993711982754) (.w4 29916360855197086 326302046494984494 15693181332824990 242562454934585474))) (.seq (.seq (.w4 272960369403169374 120964934278518838 121388190681997742 228068735808509738) (.w4 211886905298721110 118155592044582530 136871929918592390 196823157777960186)) (.seq (.w4 224552884142676202 36950529410536138 100105323051422334 101122825548662138) (.w4 307268062689304562 308013023463548746 65942902940960954 119277312859114174)))) (.seq (.seq (.seq (.w4 72833546510206990 169102562824490298 154744474283480974 49330416029997270) (.w4 48768857676909150 93521575050021462 216813035148744758 166563953517465394)) (.seq (.w4 295911367950571830 86912707099169410 37227095122839966 166284510286127894) (.w4 118015322660738314 179656903759432954 176982809874076638 174308720283685782))) (.seq (.seq (.w4 171493893204546374 298861247149314810 222440773791848798 306461045799981846) (.w4 4575362152731610 34832539134918890 242570851702481326 52709795068452430)) (.seq (.w4 49331721690752242 48768857676909150 93662321167108694 121395719578261558) (.seq (.w4 212166924369463986 136873824034292698 256504923973950614 51301410869383899) (.w4 95217876920509206 61153494717766190 242561200812794782 218081068295981662)))))) (.seq (.seq (.seq (.seq (.w4 315753813039842270 52707969742736762 154745045572981450 169106247947984022) (.w4 227086554070062990 63687314920908666 36953062409733082 2040790502149998)) (.seq (.w4 29626076878411654 224129619394762718 136909227435562894 136871002313919945) (.w4 212168603588826966 267903685476519731 72217753881970 121247710885388186))) (.seq (.seq (.w4 63127891083595010 49331227767145922 37789130426092346 256494976745672058) (.w4 216246752298080566 27379856220297226 230748357155951310 224129615174640078)) (.seq (.w4 233590989968052934 121108841528238937 27380272905658998 34832539131912654) (.seq (.w4 224129619200901966 304630456491284366 295170995093703910 304769782087092742) (.w4 216526569591086846 270823409578481678 270888180857119550 304627902208875057))))) (.seq (.seq (.seq (.w4 119275990166604130 118011989612895590 28929338517422082 634253138796050) (.w4 86208177899373542 29344674733164306 38636076246309174 210197999453667338)) (.seq (.w4 169101257227702990 223990183283333346 263816589397822842 52712715717642562) (.w4 27378606458348150 352713453281742 634253138789342 29772445068887014))) (.seq (.seq (.w4 224129619201949754 318985615879018382 318985684748570362 235952925465186150) (.w4 255095994149836714 119135192281318198 230739947741192250 38633409095999950)) (.seq (.w4 306886359055794186 214977585057694566 212026195396201850 86208177899378910) (.seq (.w4 169102932151967810 123471259249481614 124201819388322666 270858592912084430) (.w4 252289554 0 0 0))))))))
def a17 : List (Nat × Nat) := [(246,37388675394150537151876563523284303936),(361,4995927747200606126986447380078511840979796107),(1713,6957718650818632024781469567632772793723277416218711737786798037258084359),(550,4995927747200606126986447380078511840979796116),(684,599233709476511654623409578130),(1829,37388675394150535602268986642784649280),(972,2832537678737845451815250717660933939194863688),(1659,20554641724595166590455411595688437010232081227848),(1924,13003082285541367726684790123126454460087978162262029831447994996123592489912860746604383047050538253998174502923)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 634287241240081 214977576499871754 223849445794712954 210198369058756830) (.w4 302940074510058250 169245696990845342 63690188301474018 124064839902207507)) (.seq (.w4 97749626822791018 77484674211579578 105906886376752874 49331227767145922) (.w4 233562127848901434 86210956749644238 118011989920914554 216390496354895634))) (.seq (.seq (.w4 169245696865015638 224125509072791418 54503224304409750 52426370180779182) (.w4 96760796482045674 137298433168574886 118158452320830490 29626076871464970)) (.seq (.w4 306879156363526954 214977585057694566 212168603588826966 211887120073037706) (.w4 263673181286598151 243688530977031698 119275525193042578 54537621661486418)))) (.seq (.seq (.seq (.w4 62840785392174790 118011989669255658 22873503613880051 86625343696080290) (.w4 28083650892991830 123645320381269022 117170386670393178 37938071074184182)) (.seq (.w4 137151588007087934 47499836761114118 23715162315096554 34833599962611730) (.w4 212027492590491614 223844918914259294 216250081058035934 27379856220297226))) (.seq (.seq (.w4 355578429298512590 212168603463389894 17283384365877650 72269380133453) (.w4 28081280039061918 306879405501389454 3174670174454626 223846581051523130)) (.seq (.w4 27379856220297226 29631716170732238 43031601643851130 15130579518033689) (.seq (.w4 137293085725893802 231872174034456302 123639483630820438 227086897653286086) (.w4 223985656300247382 169383981970823178 121386987994683618 120129514828432434)))))) (.seq (.seq (.seq (.seq (.w4 33010102988374242 136026362399497230 83953659288164646 99012394435021170) (.w4 137151588004071094 51864820386956486 101121390820394698 121387236939210454)) (.seq (.w4 119142111498273258 118156085976179954 223990543922302234 210198042572560386) (.w4 169245696865010442 224125509072791418 17278157602887566 352899494794568053))) (.seq (.seq (.w4 62280038801671034 216390496212815134 86916167623609750 237779098287540638) (.w4 91552852277135118 106469406820993322 134477884970437566 267902414162431358)) (.seq (.w4 29766041067134310 63687314920905850 212168603588821770 32303434824879482) (.w4 268320171808231226 122797562559138206 295205267964893710 48768295035668218)))) (.seq (.seq (.seq (.w4 55100391042385290 123639483465800718 30619768923561318 71762487608198) (.w4 35115057759453202 211883993328452574 118156090271143818 290277905381787410)) (.seq (.w4 210198042572560694 290556730282808014 212166924307600074 134483227972509031) (.w4 137297973462766158 137155097093545082 169377663874302798 62245345237080290))) (.seq (.seq (.w4 118187911552371390 123639483465800717 63124150219116350 36663621153655086) (.w4 264806060665539386 216953308906852154 290277905232632126 210198042572560694)) (.seq (.w4 169245696834867918 290312728925640930 100982384411877077 99997045686338946) (.seq (.w4 17244523744533038 224129615174633874 256495131296341142 355579739150427378) (.w4 70442774602744795 68613831391123370 119275577596256270 351773633501532154))))))) (.seq (.seq (.seq (.seq (.seq (.w4 6685123038749894 311672580394778686 212025598345547818 48626290674964790) (.w4 226237013668202478 212166924211921082 83254948823008082 156434067275976982)) (.seq (.w4 83254948648554566 141656858649235582 25690232122084718 187116171036136602) (.w4 189227289198007490 187820979467916542 185990425748509994 184583102403253582))) (.seq (.seq (.w4 183457249739871614 182190655293298094 180924065141429714 179938954261632522) (.w4 178531630916638254 177265040764638822 176139205281388178 251432859607307982)) (.seq (.w4 207385423196133094 206956630618219198 221031844218740674 72839675483592858) (.w4 121815234893253946 119000506580274594 144152527511685186 85930151887831254)))) (.seq (.seq (.seq (.w4 173745757347319126 53133648317453114 27097204352417878 171213376028737854) (.w4 224272061789577226 311381755473238278 143909538889537358 216812086060849470)) (.seq (.w4 212027647088203654 122802811092800902 82685522907695086 65374317887030762) (.w4 66640684692866954 49048730577601930 169945716406158702 222440773875733206))) (.seq (.seq (.w4 51865344543228754 169102996464665978 120967575925233550 18087581690856474) (.w4 2041606393630822 11892521786970923 18091971148873814 173181918403697738)) (.seq (.w4 288582561483259990 225538703479603206 209919376592797754 212027492478165658) (.seq (.w4 29910296372779318 83112518970868762 285772166766203114 337841107474646266) (.w4 142501326227439686 210195912212812118 331226806433026890 227083517344422734)))))) (.seq (.seq (.seq (.seq (.w4 49330072440999330 208790422867871094 107600198825875254 226237030848596994) (.w4 227227149770367162 121394014675867966 107636821991951726 333030191202901953)) (.seq (.w4 333196684654877342 2187923110297638 239756474690017550 1337686899759714) (.w4 333203088342587290 252132140249448498 236794524559671822 245102760759466254))) (.seq (.seq (.w4 331230723307545654 27093411874016566 18648930574467390 1055687937556886) (.w4 70375236770570 2181635150519302 129136157058343570 156293424119616186)) (.seq (.w4 212171919256785058 228072072956680070 259880768089430326 116041578989030766) (.seq (.w4 168719915513881466 125049203663113773 24699788148900371 253543032867986098) (.w4 308426207912600982 212030528822640958 212171274907752326 237645498188537050))))) (.seq (.seq (.seq (.w4 36954467720958654 245104653866336518 333200451159786210 311663397978445726) (.w4 308426208120215438 212551514259774 252172861031391890 316599230106508557)) (.seq (.w4 351777017923043662 308426208120218678 311381699453845822 275890616406316938) (.w4 26109370484459734 325747076693822806 6694984493897998 252135610736644694))) (.seq (.seq (.w4 252421440765103362 31033829549736466 311672580515102722 118995816428676294) (.w4 211886763692068154 228212767510305118 120971802173047770 319548008618724770)) (.seq (.w4 141125644208377210 80618692221537 32580795132478154 127019519868478014) (.seq (.w4 252416510151167458 168675007354182598 100137577229913074 89721821793289666) (.w4 49189261907133826 100240610 0 0))))))))
def a18 : List (Nat × Nat) := [(839,1025091429851118351302052233366),(246,4564047289325016553011350841393216),(1022,1489641554701756628024919786368136144087762065401948074120739226714147),(1226,1262928992309412929970137237337292571612041236756016799755),(1230,708149458509239808484939276299),(2353,1094410027200721724303788581018),(132,23203635722579536336739599968842522546755449667600),(764,7995293784952813769817778628345658756841094152715290098076068439057494306005416626744055230392337829107311770377489886527492)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 226239259997572081 121395079757505402 120970346062095602 355580194498356102) (.w4 339111420362327002 250869088234868898 254809756042989662 149675313437811742)) (.seq (.w4 29907830951448742 65234392161494047 139119374778276827 254809597325156422) (.w4 325325053192769574 247353065783494554 493807696937998 30328939520525154))) (.seq (.seq (.w4 340098606892917266 29910296328344266 147714342886351903 117315075489735710) (.w4 212166928624195894 52286272634135583 338654021489858910 288023146191194178)) (.seq (.w4 129130590805885458 325319143298764258 352421431411986 103372615085654030) (.w4 306881840825175266 54820415009654370 224415054169573358 169245825602225514)))) (.seq (.seq (.seq (.w4 299985042457303926 319970371400441558 212171919256788090 355580194461521798) (.w4 255336272938337242 84380221593978946 81138440417806818 11755383718349026)) (.seq (.w4 125330549465350450 113930722945606250 104219453872088946 11337483267541398) (.w4 319405428535528450 89722397335162038 49329977921175562 93667621264098270))) (.seq (.seq (.w4 303363352056236630 247351300757194666 319553626611718198 227227149851757946) (.w4 227368342569687378 169204504857483606 93669579840495926 332781618894277850)) (.seq (.w4 107630053260334990 8799462535797141 338262834841719378 72892130724450) (.seq (.w4 49330003647332542 32580804006453822 168393905954292050 226240076069278034) (.w4 319553463361801446 227086412282006906 215409382902697326 25126677819631334)))))) (.seq (.seq (.seq (.seq (.w4 45677310094672066 32582027816010050 168538281234202962 249880336279605282) (.w4 306881840825961678 71426523852245918 294776174955274550 277754588086211274)) (.seq (.w4 120970337512262246 93702913041179526 328418361826546257 9219686554345194) (.w4 51864820415266962 2181433268046126 311672580429645186 128850305268516222))) (.seq (.seq (.w4 145316217855087282 116182316471097630 121395835704253658 227086412282010746) (.w4 145461996648369518 49337618672585958 277754588086211274 256503837222968598)) (.seq (.w4 265898065768683406 49338623737138550 169245825643249862 212171515698419766) (.seq (.w4 93702599481300874 287746949943857865 90284783759497102 11902121116241958) (.w4 319547325891024950 145316217976720762 319970212684304538 227230830638730226))))) (.seq (.seq (.seq (.w4 34702642325952530 144188917935016947 143622935672982806 223570294501871546) (.w4 11335842633423054 303360719154643074 10734595485801334 110130909422878918)) (.seq (.w4 100135068924841334 86343954492361006 93386146287387614 169245825838817726) (.w4 300130684907494262 216813035233680506 148516596585666870 172614811096654058))) (.seq (.seq (.w4 308435716966121474 259878247047827618 172649789114879342 5848845774291197) (.w4 320002184133152118 9078562288374281 70442774459777274 119136377757177994)) (.seq (.w4 159529604724988043 160934312534278394 251578025155172490 266064348530150718) (.seq (.w4 11195968325353582 6685062913130758 311663170110554198 212027492567818898) (.w4 73678255091947830 51869269963901230 49189257659490026 49470741219974266))))))) (.seq (.seq (.seq (.seq (.seq (.w4 169099796942756126 320001939337713550 172587852466429681 278451644215796614) (.w4 49470741219974266 49189257659488454 121389775505398046 228072064366875334)) (.seq (.w4 144194286474797959 36954343459193346 141656725309030486 259878702468113286) (.w4 100141532894791982 93528567407253846 49894534191973762 49189257672852870))) (.seq (.seq (.w4 121389775505398046 256500689122300614 117165579630248786 121670249547990503) (.w4 349101962007091606 47931424994955542 142501480949941274 29916481020170586)) (.seq (.w4 82685522934304058 228208893445218026 93528567255341394 49894534191973762) (.w4 256500689031333254 49189257615836646 121389775505398046 212166924310349614)))) (.seq (.seq (.seq (.w4 119978990151443335 6692063705890878 18657129918179218 129271207839204254) (.w4 278740360416136706 101404214625114310 49612488031800502 49752211860555146)) (.seq (.w4 294782600228046198 256497777039445358 216813061003481798 64953961008535862) (.w4 43143935507138350 144187027955720726 286055454394753838 288164390663556978))) (.seq (.seq (.w4 212172142511985338 30469681265711314 5137843890750738 30047455940247734) (.w4 168715530448216594 85922334809852189 6825916480556578 125049061905867566)) (.seq (.w4 6404502917549546 351845878924238 278455930409911126 82686330365092370) (.seq (.w4 49618960662468842 247355256305157498 299985042457693550 256497433598173170) (.w4 227086897653159822 64670858136852822 6976638677780266 235387149527879714)))))) (.seq (.seq (.seq (.seq (.w4 49331545636411814 169245825839336030 300130684907494262 227227145515506810) (.w4 295169689525098514 119985741041207390 6695353658970706 311663170118942806)) (.seq (.w4 49331013203862078 121395079726171510 32580803913781958 168396337005006882) (.w4 278455930664718490 49612719960033890 49189261907789178 261845788884015390))) (.seq (.seq (.w4 212166924337745274 261884245958138194 236229242196008177 42581819886863038) (.w4 316875031620288650 139401476720106258 211884611743060122 322756569409984394)) (.seq (.w4 165303621184201762 35787655217877682 42576721686102458 105206321580281218) (.seq (.w4 119139319961164562 116889452875028818 4859743748070262 83112927912595974) (.w4 325457948235730258 168675969375471522 6833694745499538 212166928605315142))))) (.seq (.seq (.seq (.w4 258749568412062395 47783961732779382 316871771680870446 139129510800990854) (.w4 331371563986522146 321381448556684686 64670858136852790 294783789832144682)) (.seq (.w4 15833111529461970 11330297673483266 352889554273554 31032811608146782) (.w4 306879010334377098 211886763539765482 322790159182895847 125052699743158466))) (.seq (.seq (.w4 34276972320722410 223140213353152834 103656014465277674 224408448569117634) (.w4 120969035985520002 287746949759437630 256497433583361750 227086897653159822)) (.seq (.w4 64670858136852822 125335527457852475 261883756277996406 259735417882877929) (.seq (.w4 259767132080776250 104219453872082077 336714653611402462 325881320283246050) (.w4 114490292526193938 34834033754310638 241932494 0))))))))
def a19 : List (Nat × Nat) := [(1782,8681455676398806951428370057207852),(1033,990412787071971285392667271184),(1814,1109271353555767076247311851680),(1885,335270672361264147078128130659750381855653077519056960),(665,12857055420665731963928938398931205395393438624628558807687197),(2125,348489357620554461318320139872275838795853),(764,20554641713700979786250710950011051575630633697344),(1980,46590739803844082389839528152440660030367053660306),(377,120295719821861886777966726),(2159,169259060564491847817617570),(782,12656016497195613002382727693142061880950361467694398369800264),(1860,2297254452115478998583368938986496754274533406),(1845,4564365155127458833533998771431387106099373776078265355395082895156476363617204116856550558187527)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 303362506068925653 218080286769225914 212027501109387602 121393013838125370) (.w4 18092174172003543 147704069481104414 141656755367907494 223175385037477774)) (.seq (.w4 99717378869367265 6685372370714922 311391204191436886 259878242813679502) (.w4 47218141607199570 25966571281777122 37084880107667650 211603587739357462))) (.seq (.seq (.w4 242314845963360130 145738052222920485 259878582144405458 7529458093693127) (.w4 2182562816131494 127019481210757786 126174983095389654 287467136953817286)) (.seq (.w4 245947258742315430 82684857197464162 49470732589139950 294782600228046198) (.w4 121394010181274250 169102562738117754 315576560912111502 120129795153921954)))) (.seq (.seq (.seq (.w4 255649976172095030 30332628855226690 93529426447636902 223427611166444318) (.w4 261843602517334226 94931003096371914 299985042457693550 256501999148408818)) (.seq (.w4 259773149258913678 104219453872082077 6970171585144030 149538016234775906) (.w4 105908453953838818 223421825814429706 294783927249213650 300129349199925962))) (.seq (.seq (.w4 216813035233548174 10459704693954870 3026060034769214 311391204344922118) (.w4 128855987621399926 231025150673359186 93529336253324706 49612719943781150)) (.seq (.w4 49189261907789178 94936431946701086 211883993431739758 227086412282009482) (.seq (.w4 261703569420231727 147989968062449902 316874962604720634 321376354851556270) (.w4 125331056404270970 228353504998660446 31032811811578158 224415290386743298)))))) (.seq (.seq (.seq (.seq (.w4 141693932672586442 161357959281974541 316871251752981010 140283757403378270) (.w4 140219355375936265 120129077929117790 331374218150356534 34269773864439738)) (.seq (.w4 121245356955599170 266915696882942806 67908692423024362 89722672213068738) (.w4 49616787408885994 298861221266654570 101264314484460794 287746949759437618))) (.seq (.seq (.w4 110135011303694038 118291841150289706 212171919384710130 34702642325952390) (.w4 67344879137491955 68049846338919018 138282792185039102 134759785362034530)) (.seq (.w4 122794921071287690 288723092745290854 217950473230606 6694421911643918) (.w4 288160082727206998 212169591301407058 216813073888253830 217938969515202582)))) (.seq (.seq (.seq (.w4 32581856096620254 68088690044374878 227082912027319821 45530021917857842) (.w4 244532341888844674 213429245091709878 323351626421213066 95493433219032702)) (.seq (.w4 82404318475781490 9218574034477430 2189336244060162 11762393015582910) (.w4 270710064291324798 138566367481760138 228493787122437326 133915781264644438))) (.seq (.seq (.w4 227083959827104670 4859580564475258 277044454104828062 34553688662409218) (.w4 332076664465984886 223568314427189078 117729204793972618 131800870644416846)) (.seq (.w4 138557519963396307 212166932813518898 251146071622327491 240313421156516122) (.seq (.w4 119980802921794386 237784441446270922 91693598336031750 49611487262344646) (.w4 237357474314914474 215264948526189314 11755284815872926 297450187078837118))))))) (.seq (.seq (.seq (.seq (.seq (.w4 131807622347036722 354137949707245878 326019862930196710 119980802714439062) (.w4 277044454031165386 73819559495408646 51723820941903386 100417694783833482)) (.seq (.w4 104223353682594594 2182275271821718 169096305068020430 215264927171549070) (.w4 75228411656602650 66361430232206786 49330253050347854 217942156257337606))) (.seq (.seq (.w4 133071317689375070 34702642325949426 89582849536329567 119981330983231862) (.w4 9227352844078882 169377569389346878 11753605596783166 297450187078837118)) (.seq (.w4 68050357408565914 228493787317996922 34695851974138198 131804881975447262) (.w4 68092611438250994 95780122518297621 277748519249185566 34702642353342350)))) (.seq (.seq (.seq (.w4 252379578783832114 54826999380515594 49048520126040566 123929114568754794) (.w4 227227647840158030 217938570083244370 115763514224742086 52010007670327963)) (.seq (.w4 255377940511950834 66359239819201314 351780196267396854 288165176403493054) (.w4 212027500985910098 131804718939314150 121388998053269214 301672273149731051))) (.seq (.seq (.w4 136307923442402522 354450076777252826 118996129923008414 48772972232903150) (.w4 97322939107706226 96899944774698438 216956607450514818 65656334179440614)) (.seq (.w4 115763548759197050 6691990903003186 121390170697831118 131801648032320154) (.seq (.w4 227084165980554166 10484966515574603 117171159592666002 54968806128029474) (.w4 100276957295479082 244538277353556762 213429391106573238 216531586041976714)))))) (.seq (.seq (.seq (.seq (.w4 296465814989772850 138566870023733438 68049489868164830 133071317674435826) (.w4 34702642325949426 88879389660710731 48769201283860974 54960954885867002)) (.seq (.w4 49613664849825138 228497081495653118 228212767510305082 96936525067786290) (.w4 88875889332784917 117164751556116790 252414328317221642 82544214188959578))) (.seq (.seq (.w4 49048528714270142 96900812400298790 70375195214142 2183434959004306) (.w4 57777908260733118 319407958263670614 228493782910441358 215264952941353274)) (.seq (.w4 131804718939314186 95493918671179486 296465814989770106 355574323139381134) (.seq (.w4 100560436963157234 122660836548217638 259871985158228779 80997702688806794) (.w4 266490048666346778 9640533000913362 119979840783319462 253265010993860342))))) (.seq (.seq (.seq (.w4 89864384848010330 86346192277801266 303113432219323282 252419941968583433) (.w4 54959576278567774 52041390929156406 113930692756709797 108019520861309694)) (.seq (.w4 52004015977204514 100560635550700238 122655356161166378 121395131125139274) (.w4 227227648026680442 228353539357743442 227084024245456582 107595886553271514))) (.seq (.seq (.w4 95535726002504666 24418407636074965 136305170455921154 347833834196635074) (.w4 86346561772260722 319411523267398398 54819775055989534 277748519249185270)) (.seq (.w4 256496149252082330 228212797574292722 216671971330687962 107597896631785522) (.seq (.w4 98975716707473718 49612883168929406 317858845217195378 297450187119206102) (.w4 116185761139203194 3025858467236507 296503872594316738 0))))))))
def a20 : List (Nat × Nat) := [(2242,73444978759022400738950582356111614010),(764,2509111537317014124157263679510246765785317440),(1923,11115389404350676895719203670294675),(1840,1557169630449375889824784895125718501581776162009777389574),(471,91389556741736170936914506844250177674),(688,7285538274682271500671289998686264462696856696601817413510421333470512500809465544716),(714,42540468506039465632671876961611006112),(49,2312457166517216641619383734738951),(369,50241940167839318157763532253391866355451740446865),(483,20554641713700979786250701278567601170449816944704),(678,2810221964605529752396925857153974177830764640),(2106,1747199077516957998007878777377145122178234058295553867780)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 2752131526500585 134763577547623730 255371872847858514 320115532697111594) (.w4 91552852267309670 105767458802566530 121389251503917922 215264952941352846)) (.seq (.w4 11755125897893938 227083959822123202 105912143617624619 91558212387276154) (.w4 319688119257992994 90144047114815094 75368470792833542 332781618857447254))) (.seq (.seq (.w4 227086897667447134 217933059758823766 84098583234055154 107315669996083818) (.w4 228212458262170106 53130623525951834 107313848915658222 104224320021006590)) (.seq (.w4 3733655983688086 99713719662088026 225674025059025022 288722964012275986) (.w4 6693837813917454 288161134994194518 119142111584125778 212166924296329094)))) (.seq (.seq (.seq (.w4 2466992831535078 227084161592004034 3036345652317562 9221932744900610) (.w4 121245614898610374 231020795464190358 285074363442601474 53131320374922018)) (.seq (.w4 53552111160722818 105767445970749498 303925773937740294 121394890665560158) (.w4 212166924408786234 34695851974137830 130254527710432990 64672657620272938))) (.seq (.seq (.w4 131804881975445390 288628255691049970 135886264886823913 269019874392346358) (.w4 224696211395772930 3870394970341682 4433572358325358 3026060297175046)) (.seq (.w4 29915510255456974 86349632551718742 95782441729464742 49613020605254594) (.seq (.w4 277748519297549690 256498296658272266 217938466989090034 118293945656348358) (.w4 2464875410032438 131802734521683394 288628255691049970 135603024664927109)))))) (.seq (.seq (.seq (.seq (.w4 70650072858762 121105165215931870 138564306098914018 3025931286288262) (.w4 212166932695027138 18267619167768226 109567602961878121 18229247886429074)) (.seq (.w4 112945332986122018 78041464972184354 84656736781141378 351780196267396854) (.w4 215264458918661498 64532113463646218 6685123066531226 133915330358481614))) (.seq (.seq (.w4 131807132568194498 136271455944642246 18088880010101254 133915781172635430) (.w4 18267619172879810 11189457329395953 214555415828299782 270293972213629446)) (.seq (.w4 29910433572001670 288165176406900822 133071317592248030 104641296950298670) (.w4 53131479243622562 277748519249184234 169103022389140602 5848406518110094)))) (.seq (.seq (.seq (.w4 9218646941040894 308848420343447674 3025931358905898 76921770366566590) (.w4 70864780750425198 255653274765559830 216950474204712310 78463161114660250)) (.seq (.w4 70864720620883106 122656356857088034 4857898048325487 9218419312238046) (.w4 118863299373760634 169103894158182254 133918289534326670 64532113463643426))) (.seq (.seq (.w4 123919450866516038 133071317483063086 134758728592329110 79876733636024630) (.w4 25684727042867306 32449485418856454 84661585975515050 226097818152667202)) (.seq (.w4 216953308875004134 3026768682490174 133920514273378494 71428336354659778) (.seq (.w4 100138165449722358 100839898673646774 245941859803924330 215259614134076866) (.w4 136308000733729478 82689886591329950 256502548739720570 64532113475830278))))))) (.seq (.seq (.seq (.seq (.seq (.w4 68050185600304942 288588827989705690 224303655899961654 11189457329395953) (.w4 214554767289286662 86353064244615398 101121390846345734 3026060083273430)) (.seq (.w4 332781619062444750 216531195184486286 133912779003467790 64532113463643426) (.w4 68048549272682566 355580194359676578 9218573117399050 309138141657238898))) (.seq (.seq (.w4 24418046661954338 48767053697450722 106049857277072078 285072555464395706) (.w4 119137988561144710 133915781259007886 138558357363556422 81983745665767734)) (.seq (.w4 309103409532180490 169377848558813186 6826560926719026 270571216638648230) (.w4 254672239855210230 100137697328307714 103802373874189690 211886763621027682)))) (.seq (.seq (.seq (.w4 2466992831535154 74100476116405922 103838357100103990 4855445504327937) (.w4 84372216737113642 97883135856153294 134764539636551030 121389212857863210)) (.seq (.w4 100982581827542742 118854305757593794 72834877990178594 86349632535602846) (.w4 245940382347759006 74100819550864882 75374200080238582 288585958910005078))) (.seq (.seq (.w4 64531920250929222 68050185600304942 216669424337358558 256497356230563850) (.w4 212166924408786234 107630053260335414 83108173587089273 119279473381024966)) (.seq (.w4 36951006201057342 146863883428765690 122799907620458578 290697110210315082) (.seq (.w4 125897768876050746 124491098135266358 124518397030764046 46377793487315465) (.w4 37929545801475090 324934516184253370 157134533200651593 18481711654965622)))))) (.seq (.seq (.seq (.seq (.w4 37938479372246378 154323369851814938 117167590759146514 252414328299264778) (.w4 11751827354224730 228072072870166866 212168603588696374 25966385510449994)) (.seq (.w4 24699696684041146 3311130021397406 126568102415630406 329722665894223866) (.w4 11329696383041789 230182545605755150 41307717895132978 199361328968664215))) (.seq (.seq (.w4 201331082574894686 120128996312520283 5981603110257350 197812602414104750) (.w4 194294062124045778 191338480376812930 189368095438083374 185427321176790246)) (.seq (.w4 183034706562454658 154324340540118082 211600907847275546 65802817227954042) (.seq (.w4 285910743848257570 150099153472654402 181731889375940802 32581753091462686) (.w4 150951064610345254 179234682704303126 176842063795393494 173886499228423054))))) (.seq (.seq (.seq (.w4 172758906957796158 266064340081644306 3315644045005590 73678813481074758) (.w4 76492326058133806 226237030848595814 169243244439868158 224129627947209450)) (.seq (.w4 212168552049349318 125437723017413450 88315460656236410 285918315876785514) (.w4 126597212658271286 53138462980902410 51864287991110478 65374064478062058))) (.seq (.seq (.w4 226236996487808906 212168603588694726 178139380090738550 212592061453894753) (.w4 29485081518875490 8763604843431030 154460387777904834 119003654692213110)) (.seq (.w4 53835660788043010 178106871438973958 227368342478717158 211886905298721110) (.seq (.w4 54824186147575258 1198023197001154 122794358403301510 131807617866864030) (.w4 48767534790673526 49189257643230566 183343390 0))))))))
def a21 : List (Nat × Nat) := [(762,50424661330431452589932915927213026919785589743680),(2025,1094414560192907405900879872058),(764,306288029457643325701610303807309293879360),(936,30214938792418402536069421284745833647693500494765731277145980435202005093536317735783233115065180190),(884,5801160374083101545473876678623246),(2308,214036552244239070739862706044357127815924076916219921),(2342,19084142663011494328528300803157667040508594472319853302898717),(41,47865940593809571744075854624567256502399488065545),(293,107029117135319691239513),(1430,11431491017045164124),(1072,1489715612199255800792549865300853939834026057899206315338114999320611),(627,3224550226121821599795072430686873909380832312389200379918),(1398,1934374582278117591693544101333106782672494918003053221674292133147524841713307365551353810817014183857839679267953472029709986837918499119325213)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 256499233114103881 212168603588698446 196863534918474074 18514682853399305) (.w4 8131230048259546 142075286956082473 8103059379004614 33567048692735338)) (.seq (.w4 142923285392065562 228488216558245338 290843174621747222 51864287803284602) (.w4 67907833189565818 169102996464141674 18935667055727306 152457907685885046))) (.seq (.seq (.w4 285910743789150138 266064339990809918 11892392931042322 156855566571078478) (.w4 142642226924556362 25967374440104459 243556331947884738 146719392387111942)) (.seq (.w4 156856713350943074 318562850495860386 203723697187914714 205835515429197498) (.w4 208508943595804406 216953025394448778 71951516632598 278733651816285014)))) (.seq (.seq (.seq (.w4 114491465094466370 49612818696832378 332780407823992190 23714612550369414) (.w4 353293281199378 30188197699978078 34979826615916418 120973236445970446)) (.seq (.w4 223850802964537418 355582419165583238 212027501079237322 146261609893402846) (.w4 32589518336894150 147004621165757778 28640995855896662 352094985323794))) (.seq (.seq (.w4 493648708830046 223846667039343458 223990183198791558 236229109148983291) (.w4 19741000170277206 151926881040794750 289288473623332670 331230388415825234)) (.seq (.w4 212449726361044894 318707719745765890 3315644133343342 73678255058518086) (.seq (.w4 76492326058133806 169102996465190282 20202304450925258 37929657399580534) (.w4 226800517743286171 83113572231612874 36945053395920070 37935240777633274)))))) (.seq (.seq (.seq (.seq (.w4 65374064478062894 226236996487808906 212168603588694726 212620064733599606) (.w4 331225796972712153 126598084504518750 118292382562981786 49189257615836646)) (.seq (.w4 169102932151965982 46488617591576462 331230014637933762 33567048791560130) (.w4 143063464436106578 29634031256408030 30047455988358266 40181452725485602))) (.seq (.seq (.w4 47499192272748866 34979826447089674 120973236445970446 212024730813929690) (.w4 49330072593045726 169241990361187702 259986116286290146 154047946606709050)) (.seq (.w4 304345379364213090 303931395886747722 5703478258894638 11330761538344926) (.w4 278730739586761698 93520076044836586 106893440362548226 30331452127120566)))) (.seq (.seq (.seq (.w4 49892953682019170 50041542332450154 49189236137723262 290840923959266670) (.w4 211890444408004942 227227647986571146 227368342569818130 34702642327132502)) (.seq (.w4 224129615112640730 312616641236503538 210613653793735598 121386940844409634) (.w4 32590287038383442 133348836823998962 212027492402400978 27379856227375322))) (.seq (.seq (.w4 29631716170732238 138988833346069175 212168603588826966 346435925541423939) (.w4 210198089906719554 312689989625385678 132788343634069793 15129746048093878)) (.seq (.w4 313071636009782578 37788017804648150 214977374604299642 36953076154704546) (.seq (.w4 130819564909822878 223849445794716794 210198051162495198 212168603588821770) (.w4 49330251970478922 118293842821842526 22448310154762850 312517121391920354))))))) (.seq (.seq (.seq (.seq (.seq (.w4 213147271867860198 310818753770756350 214977576499880938 227086910538192774) (.w4 169243665396210006 210198089817069570 6685097272083210 130575679693591246)) (.seq (.w4 100137646012964345 346287676145206650 130537724892880598 217938930886846062) (.w4 169377672489932630 301364711684249826 131379942253332778 64676578963424786))) (.seq (.seq (.w4 348117933517906450 117023283846644582 310396549895493886 214977585089684458) (.w4 227086408026885498 210198089824147674 224129619202212618 45537967635928974)) (.seq (.w4 2048671808291646 64675926202715510 100137645967091326 222297948826436986) (.w4 132083260531089110 115343925865162350 29634782682876310 216953308865305722)))) (.seq (.seq (.seq (.w4 217938836370430262 212168603588826966 118855349465817783 85930856239533750) (.w4 289712172194137106 123216579443625934 95493141130840374 75368470801490118)) (.seq (.w4 133493573015765054 227086408026885766 216529790741453018 27379856221739022) (.w4 142397628715438798 116181328604635333 138699416927930462 216525959461801770))) (.seq (.seq (.w4 81804999881594894 90287271417940362 138982507019175118 312229852431065918) (.w4 312516958179886002 211881360313877350 216671971287832794 169377672487835698)) (.seq (.w4 269971021896292578 270718426861733686 227082993421322914 313221902951880754) (.seq (.w4 496612159194042 121392644301587674 95773366306021078 212027492519448526) (.w4 210198089824147674 212168603588821770 132795262872227791 3175069670115230)))))) (.seq (.seq (.seq (.seq (.w4 123218752761955150 49049276041987558 95493613601097518 235386621390685086) (.w4 130819560737015902 227085097975487610 169383981972263626 115337006867224802)) (.seq (.w4 64671789001576398 217936233524168798 130395578710134219 49330252806032806) (.w4 8803345184661766 124202154190373578 33285406013727402 255096062930920426))) (.seq (.seq (.w4 15693408948658866 35114014082662670 211883924608975838 228212767510697866) (.w4 216248315764742362 27379856221739014 169377771248615522 134865489796471010)) (.seq (.w4 252001113808774886 245939755220009806 118291832629300678 105908123507825186) (.seq (.w4 101121390835860930 6688821118574294 217937165655277630 3451588304639830) (.w4 124242492717601486 301391425144163981 100980056348368598 74099921968760294))))) (.seq (.seq (.seq (.w4 105766977780778354 235386621390686874 124204864423266398 142358604541265114) (.w4 256497566686454454 227085098174451002 224129614936352634 292631917890046962)) (.seq (.w4 304912224686637570 141412449105153970 212447845031149733 318707719745765890) (.w4 3315644133343342 76493348283023430 53270760738981258 169243733953021306))) (.seq (.seq (.w4 29631716119484642 2745126214994047 211321180730754078 18089398419429246) (.w4 2463007049187438 16646050947599866 141934888732656130 256498386939481562)) (.seq (.w4 4714742395371530 211605262663090670 30469681293891550 211887119977095698) (.seq (.w4 4756725869907322 146718932548521425 156856284004815130 354451064737431686) (.w4 231021654445203434 266951336752651682 0 0))))))))
def a22 : List (Nat × Nat) := [(680,91057270067295854222560359383341170835),(813,343042014531776874897363539142761268183104),(1896,48942549286949388062084604300458495967209430027873834764942174129767798197882537552596999845475210908239692719143239865752472552984801771552)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 303922621136051617 82684857197464162 90284028668610542 118291832546067842) (.w4 49189261907796498 121389775319278430 256503227521243422 227085098061993862)) (.seq (.w4 224129615112640730 54503490502596494 64670518801009838 117168011472217946) (.w4 305330992671431942 27380092443624502 34832539134919490 35114022700524050))) (.seq (.seq (.w4 169383981882349534 223990183283333346 66331860590074074 255370915003565510) (.w4 261669520032467858 132649122275330286 4855540232816002 8940590816235106)) (.seq (.w4 109567744664864554 7257298706172310 132513710532004198 37084618096182118) (.w4 310818753770756010 121392644301456358 228072072956680070 210196603765463258)))) (.seq (.seq (.seq (.w4 130815562025861898 213188585358168782 251994516937182909 123217292408195858) (.w4 270289956366650738 227085098097253902 121814710862813402 169381559409771338)) (.seq (.w4 100136971577792738 252028850630101714 121108369033857789 28648301621346394) (.w4 306879023219671090 132786286300562654 36247593470863006 311947166326128658))) (.seq (.seq (.w4 101121038616036730 2187936056154286 212027492519448198 228212776089885010) (.w4 115761749079038170 27379856220559370 34695284923896526 212168603741005690)) (.seq (.w4 57321848034624330 270712546774550122 216390487776106846 57352040534675075) (.seq (.w4 109567899344242118 320536881891708546 43981150179098922 312227107940797846) (.w4 228487379206349490 216390487677671766 9500126321907762 7671256120100070)))))) (.seq (.seq (.seq (.seq (.w4 35114022700524050 114211518295414662 121115425697106214 2330219500211862) (.w4 228068443633943582 22489421679761750 79026124887492809 18087204708880014)) (.seq (.w4 266064339969576586 123078882794209338 118291832560222514 310822778234929790) (.w4 4574902812737754 225109958370722602 323485127722732930 214985827131786214))) (.seq (.seq (.w4 227086408026885498 216389053253097690 29626076865697806 224127347319046242) (.w4 499239766562702 64672571747017662 33292531588211218 115763415515073910)) (.seq (.w4 212168603588826966 121114484184810314 270716352305237646 78998741244119542) (.w4 131241704432797518 5422059058175370 10766737948872286 321940614593054506)))) (.seq (.seq (.seq (.w4 30188541577855194 211121268917026 346285481331458050 79454552098284110) (.w4 36522883698330398 222297948885812274 213147031625080534 212027492519445322)) (.seq (.w4 223849913960306710 210198051162364126 114492843890246410 224134605987185626) (.w4 140779277413586830 121249007915310342 320110443304521118 228212767510302010))) (.seq (.seq (.w4 130815562201241822 75371399886213838 38633336147611338 24426726823725827) (.w4 118291832508324686 30619768923687682 7107253899952398 132786883300361602)) (.seq (.w4 278178462809656262 223849445794712954 216528158602893534 130815562122336086) (.seq (.w4 7148902405968590 270146938266783421 270571216638640558 132508419314748798) (.w4 105912731949931574 101121390862600914 52143456590174382 90285287149734198))))))) (.seq (.seq (.seq (.seq (.seq (.w4 256498064823755198 223990651439224714 210198051162492122 130857154670301902) (.w4 347413004814846445 75231388165678938 16263669023444842 216528158656766786)) (.seq (.w4 352812261513266 30619768923685854 121392644301717522 212168603588826966) (.w4 211887120073037706 243548978868945359 134899178528907710 43988443258490290))) (.seq (.seq (.w4 16258923071085650 115760323098905914 38633336055726178 7671256120100070) (.w4 217941529217138750 30619768924472074 121392644301717522 212168603588826966)) (.seq (.w4 211887120073037706 90285629703425670 123500932375585214 15410933230934554) (.w4 8936983002685978 122374856105204398 312508583173754162 115761748981383230)))) (.seq (.seq (.seq (.w4 3448904038815754 352322614001934 7671208880047070 35114022700524050) (.w4 212027440854013918 169384033517377758 5316832555112674 109570635363323533)) (.seq (.w4 119143980077229034 217935533486446902 38632489948873482 7671208907571210) (.w4 35114022700524050 212027440854013918 169384033517377758 278169945886890210))) (.seq (.seq (.w4 255087606268862179 118291832616062378 82975566382964450 5281682628217350) (.w4 38633374994727130 351863058793282 121392644301456358 227086408026885434)) (.seq (.w4 216528158653880538 130815600678475606 5319315057349326 252422127878606277) (.seq (.w4 121112041296301862 86350242648103458 169243759975144470 210198089817331722) (.w4 320149076508218062 306879109159394273 1899979743757202 32193805896457322)))))) (.seq (.seq (.seq (.seq (.w4 136734224580681205 269871887451918186 29769747736496522 121105590170625706) (.w4 115761749067767298 2182266636408882 43881386866709198 32440014716871185)) (.seq (.w4 136452805388468278 43842362909071906 169243661090095166 27380092443760650) (.w4 212168603588821090 270290042530071775 131942303937924782 320109390842498474))) (.seq (.seq (.w4 51864820418939842 49612702737959214 222297948885550458 130815600657899222) (.w4 217937169907128326 224127944269564554 332781618894280926 227368033327585166)) (.seq (.w4 147390619288676218 125328724125621322 74387066235455454 125296049271804006) (.seq (.w4 147954110587146278 351211778865038462 319408306224440006 147706263997848606) (.w4 89721821833012398 45670536935442414 218072749008292446 120964856968847698))))) (.seq (.seq (.seq (.w4 224412778044921822 227227145515244666 64253627925600594 227084509488418886) (.w4 74388448420531578 60308442821233130 120120234516222070 42864956921024622)) (.seq (.w4 278456368606678390 93521441888214966 61152962031979294 215682659584502) (.w4 116039564581208066 308435708460207310 318560806029436218 290840923958872718))) (.seq (.seq (.w4 256497777263973066 212166924296329094 36948063961550106 147673382934745250) (.w4 125336528162596290 169238335184373450 101123576996234890 149823532740190542)) (.seq (.w4 64253593561537658 158964983966109859 84514427338958286 36944911633025090) (.seq (.w4 257343653723181538 70897422637142730 44826266615874253 162662396759573694) (.w4 221173925839837589 113216894 0 0))))))))
def a23 : List (Nat × Nat) := [(778,23295503709131692963871507082136226601041103315082),(228,19914498715238790480103215740988022418661324193803),(764,37388675470903726281934851538911035456),(1064,103678087145026461715519305261721290123147941810185149171748044830),(503,6496503207515805056578855852371278232180658802982460075428310338961701807602444525585),(863,6708982605841921452816451088777066473166920677767463531555051902090186953118269669404)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 84514427386141741 40462797888261402 42716372525712642 160938225083024410) (.w4 257026746292702590 51301436637781842 161079104226003298 169246787694957018)) (.seq (.w4 257164739251345294 127299375470936806 83388755265521954 42717725548415370) (.w4 128989848997665938 169243295886544474 121395079579768718 52286272819333087))) (.seq (.seq (.w4 30614151184320478 40040590682948934 82693021847586066 351863114761750) (.w4 121105671766869370 218082017765952094 216813061017510226 121388044571580726)) (.seq (.w4 25974491494777971 141237961716959199 338122183010225494 288730295532458406) (.w4 168815744906632266 227080167308071618 11198042745144426 311381699472720642)))) (.seq (.seq (.seq (.w4 3025918474000266 29913191180739226 26116465843540671 240460317525216598) (.w4 260154439117219211 188101371977204978 190635729235023102 192464414642214202)) (.seq (.w4 186839334647169822 185146103896806786 183879509449971122 182753661081687510) (.w4 181346333441594894 15416890504320566 68615703898297962 159532155721288034))) (.seq (.seq (.w4 197947829465580510 236091949416781790 209917740189161730 165441957879284762) (.w4 180219866586747482 177545781302989810 175012433495790502 172479072803427162)) (.seq (.w4 3026768840299934 227368372543488058 202738968555624790 178813909065734166) (.seq (.w4 39759201891591482 11198042745144490 311381699472720642 170930913222530954) (.w4 259876949989462762 222440773791190394 42855987914053518 129271323805811426)))))) (.seq (.seq (.seq (.seq (.w4 212166924148342842 259882005282232630 212030528822641986 262229188726164858) (.w4 158966607373600990 14848554786816466 168960270513275930 7539233186054874)) (.seq (.w4 89300365317018307 41839221088649958 317299541874246738 268880322527175071) (.w4 320395332740776734 161358101089944878 259882005117607866 28218383971451242))) (.seq (.seq (.w4 308426207920325802 311381699472720190 165160491516368778 238485009467540506) (.w4 12319896902374258 176314268311294878 266490048478515585 228490973886480850)) (.seq (.w4 88073413416655194 89302903565654313 216809766590288434 268848789803309366) (.w4 316449597640613094 88033143807345966 177686484429117290 180360578314867662)))) (.seq (.seq (.seq (.w4 182753184338351122 185145794657326170 188945809924887714 191056953888019730) (.w4 194434748070171978 197390325522568622 200768124030359050 204427406104794726)) (.seq (.w4 225538699374433786 192464457649299470 205407225593403294 103096526162826982) (.w4 165161127122764826 117028377829642846 241859016798702850 205547164129232986))) (.seq (.seq (.w4 208368197517252334 209070832693482326 209352264740442930 250729069035591766) (.w4 170934396503005790 67909138866178658 100136348706473518 89721821773236526)) (.seq (.w4 49892936464274154 27093411810837866 16960080714203454 49474413341770114) (.seq (.w4 49189236137723246 169668553417490438 311385440453204254 294782600329634366) (.w4 40043507050029946 169523465366083370 227227648026679474 228353539357743442))))))) (.seq (.seq (.seq (.seq (.seq (.w4 202738818251036102 64250264961751062 121815226281828870 355574323139383458) (.w4 178847620196541682 139967072228678149 25684959070065070 317159839231312762)) (.seq (.w4 326304735247139038 80157259490760586 44688041765834122 353885163965187418) (.w4 127016710709912374 121255304220053038 279163651092716278 11330761533752198))) (.seq (.seq (.w4 73678598540561426 49329977875040758 93382164757414878 169238936703279534) (.w4 319551371673805250 86345969110420370 169102562866041818 227086554070062990)) (.seq (.w4 149817017219488086 332784642483358706 86065643999038842 12041630448026222) (.w4 68613788445771238 60451370537523858 152357812396688058 45247822230389390)))) (.seq (.seq (.seq (.w4 70375191412918 25967490623145282 285635230353261762 100136348672002658) (.w4 54819117946308910 225255124114278902 49892953807984902 122796978423793018)) (.seq (.w4 49752212126900850 120966772789413238 156297856579208218 211605365911788406) (.w4 121391540658050946 212166924296199290 64250264976038198 355574323139383458))) (.seq (.seq (.w4 83389467056776434 120120238881310626 161078966752846862 25975976314903414) (.w4 129271323721934242 36528231078893450 30328939522236602 212166928602833426)) (.seq (.w4 161081823006496646 219339386339394886 237495437193186678 82686330563797922) (.seq (.w4 224412777853945546 122796978361671866 120966772649428618 287746949943855930) (.w4 256498644686806742 212027492478166258 64247722474805558 318287529165032434)))))) (.seq (.seq (.seq (.seq (.w4 318315314350858550 162349413862155173 319123051714644078 82268095159010370) (.w4 165017327251818118 45670090248887442 354023493796162 121111461382522234)) (.seq (.w4 69040734129818206 300129349252747978 216813035233676602 121390647266054482) (.w4 168255187211455906 64256376714235106 25967489373805690 237499547561690306))) (.seq (.seq (.w4 49331013055094710 226235519019451714 294782600329634450 168535249099623054) (.w4 212027492394929358 168397165985993414 64256376714236058 48310250746223738)) (.seq (.w4 353885735213532294 321097615566504634 45670794847527722 49328500489521454) (.seq (.w4 121108351874171870 319271988425591390 319553626531635650 216813035149133738) (.w4 227084501020905810 149576593387365206 82095670283281997 165017327238187330))))) (.seq (.seq (.seq (.w4 237504310771787342 100144088432714658 168538276995860782 49337485686544622) (.w4 58902386343087330 101123576996238026 277754214609264950 149819817482326170)) (.seq (.w4 227086408026888078 107595770796639194 149858068614162298 119279481779063273) (.w4 120120234549514290 22589060764998394 146860726626878658 147145530305094158))) (.seq (.seq (.w4 29631698977888130 80011691145072727 84515226220039434 86098784933709890) (.w4 119277029352736637 37092052906610874 243128690580852950 156997467921646306)) (.seq (.w4 46483347666701686 46550081807123170 228489766979438457 21603802683251034) (.seq (.w4 157278801151722622 153482007199158462 84515488247776950 118015000452340370) (.w4 126565491265963810 89123265542 0 0))))))))
def a24 : List (Nat × Nat) := [(503,19184821491549286720343399589858717379624895708340763567964166),(2151,85041828543753429432774267359064507914444028139166633745537262032551749632006),(1252,88456822193308933552007324254941296489740406011216103103394750497643559789382464180164075782391578630),(2261,2698718238612531808483445161517465166402027597),(2451,3780319337047021036561679580860251010626854946),(1064,2810200183044316159156179798108464286110646336),(1045,6800022977632384319510759314791399506598809587979853228705395449199712929148991422492),(611,335271037736631279805977607521578795293301813107900480),(1115,2055212201033999246891584896679211627602835961947537735236615511413375867706341175143970181126603898832052255),(330,63475788847720098519469561448315183135),(1117,1049833908957696568983561773096),(1700,2055212201033999265224909503256725456757654634967664543595195214795920896616012468538332661542784624977469475),(20,4460494799991684634262914470554299701200707597)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 16396430750974033 157140709481972410 228492103415301418 121247307083356178) (.w4 211353427425302390 67455861948357373 243128673382107358 264945737229864254)) (.seq (.w4 154323361153614874 29629731883913510 64250264976955742 86065596724907382) (.w4 46795917247972026 146723532492047074 147145822372565354 20202390338738046))) (.seq (.seq (.w4 40181276635104582 278456368484516834 492591946735542 100136421687626338) (.w4 89721821773236526 49610894533919574 115337912953668970 48626312193576354)) (.seq (.w4 120966772789413238 299990832190000506 223849810878337738 169102562824491170) (.w4 318278888826935182 332784642551252770 121395834652433530 95212443766169910)))) (.seq (.seq (.seq (.w4 355580194498356054 318316297849996250 33425392150453441 25970153460401046) (.w4 246933605280616290 311381699472726838 42855357656800474 138560144144668550)) (.seq (.w4 77196967161529539 45673427668635406 123919369540674818 244537946804519902) (.w4 138419406660638602 216526470635915658 216245111588195610 169377801552562571))) (.seq (.seq (.w4 212168277093587182 121108150059077474 83390563382265526 122796978355638050) (.w4 118050167635119966 119705443709027485 260298122986195182 41627332188248066)) (.seq (.w4 333339097034070733 325740698643408006 41594802193110862 308426207907087530) (.seq (.w4 106752986489627962 65374936410039166 256496802035992162 216953811376481522) (.w4 133918332473645398 136306802348330842 138419067263845570 34695851831009742)))))) (.seq (.seq (.seq (.seq (.w4 107603523247348022 100849197475595971 136306115090909478 256497819993965762) (.w4 133073907543778546 318287122206229466 355580194359674658 97329841111205571)) (.seq (.w4 82544025172249366 136312733919283494 47922620210940730 228072034233557878) (.w4 217938613022038358 64255955724865222 49611593556269366 279163324463908326))) (.seq (.seq (.w4 119980978993956766 169106892179967734 227084161762137998 263812733328464619) (.w4 301534181246304954 213012667699364730 224555473954084686 31455883099314142)) (.seq (.w4 70383777940122 212027500912641302 227084024325674982 32305767007061018) (.seq (.w4 242385185531166942 224549744516996754 123922092439045490 353888527181487870) (.w4 216953308906848298 36947677478590782 213431036264779614 49611594634788907))))) (.seq (.seq (.seq (.w4 279154902033049154 227082207632361826 13307566477121510 258081022216707550) (.w4 108440972921080857 121956990327134726 330385035674454106 71762474370186)) (.seq (.w4 214977576499347466 133918190735661862 34590457697600538 29907268466180565) (.w4 45529016930762818 17952162299052518 80998563000025466 277048899173944650))) (.seq (.seq (.w4 1726605914081686 121253397458519162 100417840992685314 90003137825670682) (.w4 123921654235335162 27654987342619202 224553549861556942 212165876149715926)) (.seq (.w4 228353539358398814 36947677557626854 7811916497488278 64255955724862670) (.seq (.w4 84484191988420442 49050096589545106 86349070058064370 1479214852775679) (.w4 227089229751979718 318279687533567742 355574323139381026 256504228175352518))))))) (.seq (.seq (.seq (.seq (.seq (.w4 138282525972398123 68154597343955194 234400342081342410 317259539553261918) (.w4 133914187932178690 138276053410844506 118438806343715070 16537155493629246)) (.seq (.w4 16959814426238426 70439624966530 259882005294944974 212027492303437866) (.w4 138416447351101782 279156920664400334 107595770556908882 332780266036855770))) (.seq (.seq (.w4 355580194555894906 82405284881268779 222298644905139906 212028853994333358) (.w4 83391048713705482 82553323989405407 267471722324003638 915706357687222)) (.seq (.w4 119283231326539082 346574206443522530 49048773564375934 133916889165400362) (.w4 134756190324328770 60870426230464254 332781618918002526 216953811376739014)))) (.seq (.seq (.seq (.w4 34698755380812086 318287122279110666 60907431919421218 133353011500098401) (.w4 310396601560507235 301539794789147122 29632072655769394 34832539132691210)) (.seq (.w4 224129619394762718 136909227435562894 136589428345873241 37084399294284574) (.w4 133352891241005274 29627202234947558 212168603588821770 49049533815226587))) (.seq (.seq (.w4 252423309017810126 2326212384457650 32308726377417982 115342890781967386) (.w4 28500275833147186 351863048699950 214977576499872738 29630410487694090)) (.seq (.w4 60875795067771106 212027492590492794 216525684741706438 318287122280290318) (.seq (.w4 60907431919421218 53130856492770565 301532428957718958 134760283412957250) (.w4 45254548149175546 136305050205618178 42580338304552306 249887964131036122)))))) (.seq (.seq (.seq (.seq (.w4 115337913036776422 227367887258717602 216671971330693122 36527934609233970) (.w4 100137246326720202 110974702925974226 106892495469479290 90285136835839338)) (.seq (.w4 133070999907928902 227081898397470558 260716792257743011 44684846234933878) (.w4 40885621221426426 70388087718914 31878001067491342 211881128392333862))) (.seq (.seq (.w4 119839085991630730 27550112831309002 323626947578757589 224411094201598018) (.w4 35958958729929234 45810054607602518 121392549977326854 284648627945833486)) (.seq (.w4 113374855225477566 138277891682535654 44826253738184074 24567240876033286) (.seq (.w4 169099749463753130 121392734663808910 121247981309461518 284648628029198070) (.w4 134760304853720770 99016234284027250 332777852180177782 228072034302104262))))) (.seq (.seq (.seq (.w4 228353539357743414 304492207014085594 89723432388862806 100136305728882378) (.w4 108722795734435766 90285136835839338 60872668381645638 138946185510332282)) (.seq (.w4 214842426855466666 139019928994910926 323634867573031437 39899956516291682) (.w4 36239909694538262 43136506218226342 36525082750949254 37788846727174362))) (.seq (.seq (.w4 312127039671964366 312089433053925165 237504989285125998 122796978616868638) (.w4 216531555875363962 64255955798923278 169378471526337914 29172087013185762)) (.seq (.w4 2323051473077518 133352891241005486 27239535342327782 133390429460697806) (.seq (.w4 28791440271675061 36241004911198222 217933317139923962 226524045246303610) (.w4 132506890056834754 277010615031238334 123395357579479362 0))))))))
def a25 : List (Nat × Nat) := [(1727,7748509380522754468925050095853599),(2261,37388675470903725912999970064720003136),(2192,1918019274610485706614783419790335118873337867),(1983,191585237989244856676437332639211996122057385184378944),(586,90060105555262367456878820455116677274),(432,306288029457643313007852349411447418716224),(721,306288029457643313007852304365555540361280),(987,13970752399364122151349874861995291357694983949939012051741634487701315648),(947,23020947998857693292235284570538071721724166660173),(254,83929370684016591928361131782565700389316754648607679321169420299),(943,184317202174959433190287622653861630185650317960528580863078940683),(876,4995715415987643928719289073663689789679173648)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 3458619351829937 121249415732989630 99016234284027250 37793184745988982) (.seq (.w4 223849814992159494 100137697333021510 89722015066817986 36529854440342906) (.w4 256495930213996506 227227149770368242 34698755380549970 318287122280290278))) (.seq (.w4 60907431919421218 49613664852974325 277755133551649602 227230422423898938) (.seq (.w4 64253627935168850 80996435962989798 113930722780842990 263116759833447722) (.w4 231163156707476966 107738028500393686 49048502944205622 234401514622094278)))) (.seq (.seq (.w4 86349632535600158 53552652577213854 303925361408804922 227224310709685478) (.seq (.w4 228212776099322194 89587864977770274 83389480964392306 138845317017836806) (.w4 348123735936934718 38633374994727858 351863048700738 214977576499872738))) (.seq (.seq (.w4 216531096400235834 304489788949993486 210198274507605794 212168603588821770) (.w4 1308658492968790 15270247268947878 121108772701021866 42580338304558758)) (.seq (.w4 317443272933835706 216671971330690254 64255955725129778 3448904031607002) (.w4 138140319692690126 210230327764130102 263823045561221169 2357423837085910))))) (.seq (.seq (.seq (.w4 83395416758753709 121249462946434854 210201186513133310 51864820418939986) (.seq (.w4 49331227767146798 223987417385470778 224129619224494178 138138077635090650) (.w4 217941292936661086 107595770796644326 212166924408790138 228212767510305082))) (.seq (.w4 252809870014490490 121671465211993030 219200800672645206 27093412012559734) (.seq (.w4 54820307678855486 335308571682865158 109706373506081426 299990832190000494) (.w4 256494280857691082 212166924296329094 227085024994201610 97470578621064139)))) (.seq (.seq (.w4 218075587963325214 97502825189808442 283658909670121169 118996684109580622) (.seq (.w4 82689895302765690 82016272476081286 252877012367642165 117305059485755173) (.w4 81984464135330834 54820307831298142 226237614963492218 109854605712367950))) (.seq (.seq (.w4 322364227248000366 119142111625808534 144476221076869830 227085024964448558) (.w4 128002418783849111 93389672541783418 300129349127185726 228072034302106746)) (.seq (.w4 122518913687164946 209910056447680851 212171274906960210 15833437740106067) (.w4 30476145187553330 294781135719308326 15874626717295258 219521995667741277)))))) (.seq (.seq (.seq (.seq (.w4 140531358122319633 239887407643296486 15839850334984882 243549855260937474) (.seq (.w4 11896224274258014 57494526122069226 82684857197464818 11190135755703830) (.w4 49189236093419710 311663174469487682 259881275142641950 164179439296913594))) (.seq (.w4 256496982482036098 169102562824490298 216813061018687374 301114825133201430) (.seq (.w4 122798181041114502 166534602966110850 166430036514643178 157984322554766466) (.w4 45670562968306786 119277308467414134 492591946736406 30057742583401726)))) (.seq (.seq (.w4 128008461596296030 224416273957331474 101123577065309562 37655754520994126) (.seq (.w4 256501041225073678 228071570445375374 144470749371373886 227085024964448558) (.w4 117734586267110791 64810526071004554 144467098478906934 24136627437733683))) (.seq (.seq (.w4 238763805499884207 65234173102327942 84943546111036518 59470202409521650) (.w4 144470667598168802 120967219278582402 112803757717653486 49189257621867142)) (.seq (.w4 49752224773375846 166565955052968222 41695575864969118 65236646986318454) (.w4 248620442107973002 74522594033600846 109709951210687338 49331932151353982))))) (.seq (.seq (.seq (.w4 342734412218041718 1302568040595878 8796146818417094 212731192607710958) (.seq (.w4 236799635311627582 212027492508312082 9218372256862922 37093740602524778) (.w4 24848625783309419 120120243346936346 225398425562584930 164172382590015754))) (.seq (.seq (.w4 112805973886698166 64811578466048634 9219587545439190 108158475641487482) (.w4 70375263635258 335308571439072626 49752194921996946 6688378736543094)) (.seq (.w4 299990832189997118 256504885265375898 212166924296329094 227368033332042042) (.w4 166708277407981934 227403526894980386 74952837967450505 94511809813351742)))) (.seq (.seq (.w4 128005755787217970 117867854854556294 169247367495493030 287746949759438190) (.seq (.w4 227365116881346262 256499155728929402 301114816543528846 166707302459969546) (.w4 98448868954413366 307582400441322886 188379767496970778 188805458819875102))) (.seq (.seq (.w4 222723176500237910 191057190081205782 193027454789817830 194434786725402038) (.w4 195701381172237710 197530912687592806 199078986406761778 201049289770473654)) (.seq (.w4 202456600231089390 204286131746706610 206537888612684938 192464105419248742) (.w4 282292830995683066 0 0 0)))))))
def a26 : List (Nat × Nat) := [(2258,2832524073592126062391693836416281714770550880),(535,181107915249391086361733302756076643166784618914119744),(2364,4564047298694302335489169202675776),(692,5152358510135716793515165575528594),(582,2372492437175072968917701357244610714289483696808538374202),(1796,8113461551391357315030320119545872),(84,117663821071673734888043427909537435992270288662975435432465145862),(112,46140604289000571630889892328379241758425609137891834788018455364343278190604),(1559,17709887741087341346971),(865,866192787521637990468323112608025786250887297886663256153413191794752),(460,171146134553251085996345174126448086622536056359740044106998571014),(171,5760590582562942777365514170867724),(173,47135167409065703557240194801748950156257328726027),(282,1015310500622998284953787892838670676152371597115158231180802817135635031583186950),(699,866192787521637990468323112608025453903298767000513973867795175768128),(2005,17445564886746432458649537312766665786590256934972430592148385152467273772270762685464388772259556388425469322742829457352829414839643914731077754895)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 61).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 31 then (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x22f445d48b5115a229644fc8979123222c442087e90f021c8436886690c3217442807f58fc51f303ca873f8a8b14fa29cc5390a6b14d0296c5288a4d119c1f143de87380e321c4c35f06950ce8150029e047808700e641c5032505ac0ad815a82590438082c104812d024a042008080900056006800b0014 else (if page < 2 then 0x283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d24fa09f3938226fe4dcc99f92cb257249f090c9188 else 0x28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e)) else (if page < 5 then (if page < 4 then 0x293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e else 0x29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e) else (if page < 6 then 0x2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de else 0x2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e else 0x2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e) else (if page < 10 then 0x2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de else 0x2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e)) else (if page < 13 then (if page < 12 then 0x2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e else 0x2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e) else (if page < 14 then 0x2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de else 0x2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e else 0x2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e) else (if page < 18 then 0x303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de else 0x30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e)) else (if page < 21 then (if page < 20 then 0x313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e else 0x31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e) else (if page < 22 then 0x323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de else 0x32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e else 0x33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e) else (if page < 26 then 0x343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de else 0x34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e)) else (if page < 29 then (if page < 28 then 0x353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e else 0x35be6b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad435a66b48d689ad0359e6b38d669acc35966b28d649ac7358c6b14d621ac335826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e) else (if page < 30 then 0x363e6c78d8e9b1c36366c68d8c9b18362e6c58d8a9b1436266c48d889b10361e6c38d869b0c36166c28d849b08360e6c18d829b0436066c08d809b0035fe6bf8d7e9afc35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb8d769aec35d66ba8d749ae835ce6b98d729ae435c66b88d709ae0 else 0x36be6d78dae9b5c36b66d68dac9b5836ae6d58daa9b5436a66d48da89b50369e6d38da69b4c36966d28da49b48368e6d18da29b4436866d08da09b40367e6cf8d9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d929b2436466c88d909b20))))) else (if page < 47 then (if page < 39 then (if page < 35 then (if page < 33 then (if page < 32 then 0x373e6e78dce9b9c37366e68dcc9b98372e6e58dca9b9437266e48dc89b90371e6e38dc69b8c37166e28dc49b88370e6e18dc29b8437066e08dc09b8036fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b60 else 0x37be6f78dee9bdc37b66f68dec9bd837ae6f58dea9bd437a66f48de89bd0379e6f38de69bcc37966f28de49bc8378e6f18de29bc437866f08de09bc0377e6ef8dde9bbc37766ee8ddc9bb8376e6ed8dda9bb437666ec8dd89bb0375e6eb8dd69bac37566ea8dd49ba8374e6e98dd29ba437466e88dd09ba0) else (if page < 34 then 0x38407078e0e9c1c38367068e0c9c18382e7058e0a9c1438267048e089c10381e7038e069c0c38167028e049c08380e7018e029c0438067008e009c0037fe6ff8dfe9bfc37f66fe8dfc9bf837ee6fd8dfa9bf437e66fc8df89bf037de6fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df09be0 else 0x38c0717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c5538a8714ce291c5138a0713ce271c4d3898712ce251c493890711ce231c453888710ce211c41388070fce1f1c3d387870ece1d1c39387070dce1b1c35386870cce191c31386070bce171c2d385870ace151c293850709ce131c253848708ce111c21)) else (if page < 37 then (if page < 36 then 0x3940727ce4f1c9d3938726ce4d1c993930725ce4b1c953928724ce491c913920723ce471c8d3918722ce451c893910721ce431c853908720ce411c81390071fce3f1c7d38f871ece3d1c7938f071dce3b1c7538e871cce391c7138e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce311c61 else 0x39c8738ce711ce139c0737ce6f1cdd39b8736ce6d1cd939b07358e6a9cd439a67344e681ccf399c7330e659cca39927320e639cc6398a7310e619cc239827300e5f9cbe397a72f0e5d9cba397272e0e5b9cb6396a72d0e599cb2396272c0e579cae395872ace551ca93950729ce531ca53948728ce511ca1) else (if page < 38 then 0x3a5274a0e939d263a4a7490e919d223a427480e8f9d1e3a3a7470e8d9d1a3a327460e8b9d163a2a7450e899d123a227440e869d0c3a167428e839d063a0a7410e819d023a027400e7f9cfe39fa73f0e7d9cfa39f273dce7b1cf539e873cce791cf139e073bce771ced39d873ace751ce939d0739ce731ce5 else 0x3ad675a8eb41d673acc7594eb21d633ac47584eb01d5f3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f3a9c7534ea61d4b3a927520ea39d463a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a3a7274e0e9b9d363a6a74d0e999d323a6274c0e979d2e3a5a74b0e959d2a))) else (if page < 43 then (if page < 41 then (if page < 40 then 0x3b5e76b8ed69dac3b5476a4ed41da73b4c7694ed21da33b447684ed01d9f3b3c7674ece1d9b3b347664ecc1d973b2c7654eca1d933b247644ec81d8f3b1c7634ec61d8b3b147624ec41d873b0c7614ec21d833b047604ec01d7f3afc75f4ebe1d7b3af275e0ebb9d763aea75d0eb99d713ade75b8eb69d6c else 0x3be077bcef71ded3bd877acef51de93bd0779cef31de53bc8778cef11de13bc0777ceef1ddd3bb8776ceed1dd93bb0775ceeb1dd53ba8774cee91dd13ba0773cee71dcd3b98772cee51dc93b90771cee31dc53b88770cee11dc13b8076fcedf1dbd3b7876ecedc9db83b6e76d8eda9db43b6676c8ed89db0) else (if page < 42 then 0x3c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f119e223c427880f0f9e1e3c3a7870f0d9e1a3c327860f0b9e163c2a7850f099e123c227840f079e0c3c147824f041e073c0c7814f021e033c047804f001dff3bfc77f4efd9dfa3bf277e0efb1df53be877ccef91df1 else 0x3cea79d0f399e723ce279c0f379e6e3cda79b0f359e6a3cd279a0f339e663cca7990f319e623cc27980f2f9e5e3cba7970f2d9e5a3cb27960f2b9e563caa7950f299e523ca27940f279e4e3c9a7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e36)) else (if page < 45 then (if page < 44 then 0x3d6c7ad4f5a1eb33d647ac0f579eae3d5a7ab0f559eaa3d527aa0f539ea63d4a7a90f519ea23d427a80f4f9e9e3d3a7a70f4d9e9a3d327a60f4b9e963d2a7a50f499e923d227a40f479e8e3d1a7a30f459e8a3d127a20f439e863d0a7a10f419e823d027a00f3f9e7e3cfa79f0f3d9e7a3cf279e0f3b9e76 else 0x3dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf3dbc7b74f6e1edb3db47b64f6c1ed73dac7b54f6a1ed33da47b44f681ecf3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb7) else (if page < 46 then 0x3e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f273e4c7c94f921f233e447c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f173e2c7c54f8a1f133e247c44f881f0f3e1c7c34f861f0b3e147c24f841f073e0c7c14f821f033e047c04f801eff3dfc7bf4f7e1efb3df47be4f7c1ef7 else 0x3ef07ddcfbb1f753ee87dccfb91f703ede7db8fb69f6c3ed47da4fb41f673ecc7d94fb21f633ec47d84fb01f5f3ebc7d74fae1f5b3eb47d64fac1f573eac7d54faa1f533ea47d44fa81f4f3e9c7d34fa61f4b3e947d24fa41f473e8c7d14fa21f433e847d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9c1f37)))) else (if page < 55 then (if page < 51 then (if page < 49 then (if page < 48 then 0x3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa03f3e7e78fce1f9b3f347e64fcc1f973f2c7e54fca1f933f247e44fc81f8e3f187e2cfc51f893f107e1cfc31f853f087e0cfc11f813f007dfcfbf1f7d3ef87decfbd1f79 else 0x3ffc7ff4ffe1ffb3ff47fe4ffc1ff73fec7fd4ffa1ff33fe47fc4ff81fef3fdc7fb4ff61feb3fd47fa4ff41fe73fca7f90ff19fe13fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbc) else (if page < 50 then 0x40848105020203f407c80f501e203b407480e501c2037406c80d501a2033406480c5018202f405a80b1015a02a405280a1013a026404a8091011a0224042808100fa01e4038806d00d20194030805900aa01440268049008a010401e8039006a00c40168029004a008400e8019002a004400680090009fff else 0x410c8211041a0824102820103fa07e40fa81e903ca07840ee81d903a207340e481c5038206f40dc81b5036206b40d481a5034206740cc8195032206340c48185030205f40bc817502e205b40b4816502c205740ac815502a205340a48145028204f409c8135026204b409481250242047408c81150222043)) else (if page < 53 then (if page < 52 then 0x41928321063a0c6418a8311061a0c24182830105fa0be417a82f105da0ba417282e105ba0b6416a82d1059a0b2416282bd05720ad415882ad05520a94150829d05320a541468289050a0a0413e827904ea09c4136826904ca098412e825904aa09441268249048a08f411c8235046208b411482250442087 else 0x42128421083a106420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee41da83b1075a0ea41d283a1073a0e641ca8391071a0e241c2838106fa0de41ba837106da0da41b2836106ba0d641aa8351069a0d241a28341067a0ce419a8331065a0ca) else (if page < 54 then 0x429685290a4a148428c85150a221434284850109fa13e427a84f109da13a427284e109ba136426a84d1099a132426284c1097a12e425a84b1095a12a425284a1093a126424a8491091a1224242848108fa11e423a847108da11a4232846108ba116422a8451089a11242228441087a10e421a8431085a10a else 0x432486450c8218f431c86350c5a18a431286210c3a186430a86110c1a182430286010bfa17e42fa85ed0bd217942f085dd0bb217542e885cd0b9217142e085bd0b7216d42d885ad0b5216842ce85950b2216342c4857d0af215d42b8856d0ad215942b0855d0ab215542a8854d0a8a150429e85390a6a14c))) else (if page < 59 then (if page < 57 then (if page < 56 then 0x43ac87550ea21d343a487450e821cf439c87350e621cb439487250e421c7438c87150e221c2438287010dfa1be437886ed0dd21b9437086dd0db21b5436886cd0d921b0435e86b90d6a1ac435686a90d4a1a7434c86950d221a3434486850d0219f433c86750ce219b433486650cc2197432c86550ca2193 else 0x443c887510e221b4434886510c2217442c885510a221344228841107a20e441688291042207440c88151022203440488010ffa1fe43fa87f10fda1f743ec87d50fa21f343e487c50f821ef43dc87b50f621eb43d487a50f421e743cc87950f221e343c487850f021df43bc87750ee21db43b487650ec21d7) else (if page < 58 then 0x44d489a5134226744cc8995132226344c48985130225e44ba896d12d225944b0895912aa25444a68949128a24f449c8935126224b4490891d12322454488890d1212241448088fd11f223d447688e511ba236446a88d1119a231446088bd117222d445888ad115222944508899112a22444468889110a220 else 0x456e8ad915aa2b445668ac9158a2b0455c8ab515622a945508a9d15322a545488a8d150a2a0453e8a7914ea29c45368a6914ca297452a8a51149a29245208a3d147228d45188a2d145228945108a1d143228445068a05140227f44fc89f513e227b44f489dd13b227544e889cd139227144e089b9136226b)) else (if page < 61 then (if page < 60 then 0x46048c0117fa2fe45fa8bf117da2fa45f28be117ba2f645ea8bd1179a2f045de8bb9176a2eb45d48b9d17322e545c68b89170a2e045be8b7916ea2dc45b68b6916c22d745ac8b5516a22d345a48b3d16722cd45988b2d16522c945908b1d16322c445868b09160a2c0457e8af915ea2bc45768ae915ca2b8 else 0x5a5eb079675260a5996aecd34f2d4759eeb35121cad48548ab3312ec2ab94c309f6561ca68d4a20911164224385a869d8d574ac3158689cd163da75c5780931d58328175704ab4d4fca46348caa62556b2a53529c98e55422a2859deb3f16b0256646248c41187a30d46188c251842307460c8c151822303) else (if page < 62 then 0x587aafa927a2b375790985156c2a914f08a9c5656284948e29b09313a5a149c8ad2d2b025404f58ad7d308ac5b472aafb156caa375386938528fa53d594492315de2b8553c49af94f6ac9858549105338ad594c7eaf79253a996580cb4d158b2cbd4a48a03950f2ba84bfea6613002c084974aa896362d33 else 0x15a82636492a90a121325474db8a6491f5a3cf54fe9705317acb74b24b13539725c55674b02d51d27d8498a9779687285f57c495c922fa6854c4697b93d5a91149408e91377ab644cea988527623ac4c8a98ad2a92afe))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9083 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet) (r-5054)) else get4 s27 (r-9083)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 46, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4014) : wantedMask i=outRhs i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1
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
